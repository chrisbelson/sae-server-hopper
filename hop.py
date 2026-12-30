#!/usr/bin/env python3
"""Roblox server hopper for macOS: nearest data center, emptiest server.

Start it once for a place and leave it running:

  python3 hop.py <place id or roblox.com game URL>

Keys while it runs (single press):
  Enter or Space   hop now
  r                refresh the server list now
  s                show status
  q                quit

  python3 hop.py --hop     tell the running hopper to hop (bind to a hotkey)

How it picks a server
  1. Roblox's server list, signed in, includes YOUR estimated ping to every
     server. The script reads the list sorted by best ping and the list
     sorted by fewest players.
  2. "Near" is every server within --band ms (default 10) of your best
     ping. That is your nearest data center; no city is named anywhere.
  3. Servers with a friend in them are dropped.
  4. Among near servers it takes the one with the fewest players. If none
     qualifies it steps out to the next ping group and says so.
  5. Before you are sent anywhere, the top few candidates are confirmed
     with Roblox's join service, so refused servers don't reach your screen.
  6. After each hop it reads Roblox's own log to confirm where the client
     landed, and tries the next server if the join was refused.

Options
  --band MS           how far above your best ping still counts as near (10)
  --max-players N     never pick a server with more than N players
  --allow-friends     don't skip servers that have a friend in them
  --no-check          skip the join-service confirmation
  --checks-per-min N  ceiling on confirmations per minute (20)
  --restart           quit Roblox before every hop (slower)

What it touches
  * Your Roblox login cookie is read from the Roblox app's own cookie file
    at start, kept in memory, never written or printed, and passed to
    curl on stdin.
  * Network: games.roblox.com (server list) and gamejoin.roblox.com
    (confirmation). Nothing else.
  * It reads Roblox's log files and never touches the Roblox process.
  * Joining uses Roblox's roblox:// link, so the app joins by itself.
  * It goes quiet after 3 idle minutes and wakes on the next key press.
"""

import argparse
import json
import os
import pathlib
import re
import select
import signal
import struct
import subprocess
import sys
import termios
import threading
import time
import tty

LIST_URL = ("https://games.roblox.com/v2/games/{place}/servers/Public"
            "?cursor={cursor}&sortOrder={direction}&excludeFullGames=true"
            "&orderBy={order}{limit}")
GAMEJOIN_URL = "https://gamejoin.roblox.com/v1/join-game-instance"
PLACE_RE = re.compile(r"(?i)(?:roblox\.com/(?:[a-z-]+/)?games/|^)(\d{1,20})(?:\D|$)")
UUID_RE = re.compile(r"^[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}$", re.I)
CURSOR_RE = re.compile(r"^[A-Za-z0-9_\-=%.]{1,400}$")
CSRF_OK = re.compile(r"^[A-Za-z0-9+/=_\-]{4,200}$")
COOKIE_OK = re.compile(r"^[\x21\x23-\x2b\x2d-\x3a\x3c-\x5b\x5d-\x7e]{50,6000}$")
PIDFILE = pathlib.Path.home() / "Library/Application Support/server-hop/hop.pid"
APP_COOKIES = (pathlib.Path.home() /
               "Library/HTTPStorages/com.roblox.RobloxPlayer.binarycookies")
LOG_DIR = pathlib.Path.home() / "Library/Logs/Roblox"
JOIN_RE = re.compile(rb"! Joining game '([0-9a-fA-F-]{36})' place (\d+)")

RATE_LIMIT = 60        # list requests Roblox allows a minute (it also tells us)
PAGE_SIZES = [100, 50, 25, 10]   # tried in order; Roblox accepts only these
NEAR_PAGES = 2         # pages of the best-ping list to read per refresh
EMPTY_PAGES = 2        # pages of the fewest-players list to read per refresh
REFRESH_SECS = 10      # seconds between list refreshes while you're active
ROW_TTL = 60           # seconds a listed server is trusted
MIN_FPS = 40           # skip servers lagging on the server side
MIN_GAP = 2            # seconds between two refreshes, even on demand
DEBOUNCE_SECS = 0.4    # ignore accidental double triggers
NOJOIN_SECS = 7        # no join in Roblox's log after this long = failed hop
MAX_TRIES = 5          # servers to try in a row before giving up
READY_TARGET = 3       # servers to keep confirmed joinable
READY_TTL = 45         # seconds a confirmation is trusted
BAD_TTL = 180          # seconds a refused server is left alone
CHECK_GAP = 1.0        # seconds between confirmations
CHECKS_PER_MIN = 20    # ceiling on confirmations per minute
IDLE_SECS = 180        # go quiet after this long without a key press
STEP_MS = 25           # width of each further ping group beyond "near"

COOKIE = None
HOP_SEQ = [0]          # counts hops, so a retry never overrides a newer hop


def parse_place(text):
    m = PLACE_RE.search(text.strip())
    if not m:
        sys.exit("Not a place ID or roblox.com game URL: " + text)
    return m.group(1)


class Limiter:
    """Tracks Roblox's request allowance for the server list.

    Roblox allows only a few list requests per minute per internet
    connection (3 when last measured) and reports the allowance in
    x-ratelimit-* response headers. This keeps a local count and follows
    the headers when they are present, so requests are only sent when
    Roblox will accept them.
    """

    def __init__(self):
        self.limit = RATE_LIMIT
        self.window = 60.0
        self.stamps = []          # times of our recent requests
        self.remaining = None     # what Roblox last said is left
        self.reset_at = 0.0       # when Roblox's window resets
        self.lock = threading.Lock()

    def _prune(self, now):
        self.stamps = [t for t in self.stamps if now - t < self.window]

    def available(self):
        with self.lock:
            now = time.monotonic()
            self._prune(now)
            local = self.limit - len(self.stamps)
            if self.remaining is not None and now < self.reset_at:
                return max(0, min(local, self.remaining))
            return max(0, local)

    def wait_time(self):
        """Seconds until at least one request is allowed again."""
        with self.lock:
            now = time.monotonic()
            self._prune(now)
            waits = [0.0]
            if len(self.stamps) >= self.limit:
                waits.append(self.stamps[0] + self.window - now)
            if self.remaining == 0 and now < self.reset_at:
                waits.append(self.reset_at - now)
            return max(waits)

    def sent(self):
        with self.lock:
            self.stamps.append(time.monotonic())

    def heard(self, headers, limited):
        """Take in the x-ratelimit headers from a response."""
        def first_int(name):
            m = re.search(r"(?im)^x-ratelimit-%s:\s*(\d+)" % name, headers)
            return int(m.group(1)) if m else None
        limit, remaining, reset = (first_int("limit"), first_int("remaining"),
                                   first_int("reset"))
        with self.lock:
            now = time.monotonic()
            if limit and 1 <= limit <= 600:
                self.limit = limit
            if limited:
                self.remaining = 0
                self.reset_at = now + (reset if reset and reset <= 300 else 20)
            elif remaining is not None:
                self.remaining = remaining
                self.reset_at = now + (reset if reset and reset <= 300 else 60)


LIMITER = Limiter()


def app_cookie(path=None):
    """Read .ROBLOSECURITY from the Roblox app's own cookie file.

    The file is Apple's standard binarycookies format. It is only read,
    never changed, and the value is kept in memory. Returns None if the
    file or the cookie isn't there.
    """
    try:
        raw = pathlib.Path(path or APP_COOKIES).read_bytes()
    except OSError:
        return None
    found = []  # (expiry, value)

    def cstr(buf, start):
        end = buf.find(b"\x00", start)
        return buf[start:end].decode("utf-8", "ignore") if end > 0 else ""

    try:
        if raw[:4] == b"cook":
            pages = struct.unpack(">I", raw[4:8])[0]
            sizes = struct.unpack(">%dI" % pages, raw[8:8 + 4 * pages])
            pos = 8 + 4 * pages
            for size in sizes:
                page = raw[pos:pos + size]
                pos += size
                count = struct.unpack("<I", page[4:8])[0]
                offsets = struct.unpack("<%dI" % count, page[8:8 + 4 * count])
                for off in offsets:
                    clen = struct.unpack("<I", page[off:off + 4])[0]
                    c = page[off:off + clen]
                    dom, name, _path, val = struct.unpack("<4I", c[16:32])
                    expiry = struct.unpack("<d", c[40:48])[0]
                    if cstr(c, name) == ".ROBLOSECURITY" and \
                            cstr(c, dom).lstrip(".").endswith("roblox.com"):
                        found.append((expiry, cstr(c, val)))
    except (struct.error, IndexError, ValueError):
        found = []
    if not found:
        # Layout not as expected: look for the value right after the name.
        m = re.search(rb"\.ROBLOSECURITY\x00[^\x00]{0,64}\x00([\x21-\x7e]{50,6000})\x00",
                      raw)
        if m:
            found.append((0, m.group(1).decode()))
    for _, value in sorted(found, reverse=True):
        if COOKIE_OK.match(value):
            return value
    return None


def api(url, config_lines=(), timeout=10, count=True):
    """One HTTPS request to Roblox with your cookie. Returns (code, body, headers).

    The cookie goes to curl on stdin, never on the command line.
    """
    config = [f'header = "Cookie: .ROBLOSECURITY={COOKIE}"'] + list(config_lines)
    if count:
        LIMITER.sent()
    out = subprocess.run(
        ["/usr/bin/curl", "-sS", "--proto", "=https", "--max-time", str(timeout),
         "-D", "/dev/stderr", "-w", "\n%{http_code}", "-K", "-", url],
        capture_output=True, text=True, input="\n".join(config) + "\n")
    if out.returncode != 0:
        errs = [l for l in out.stderr.splitlines() if l.startswith("curl:")]
        raise RuntimeError("network error: " + (errs[-1] if errs else "unknown"))
    body, _, code = out.stdout.rpartition("\n")
    return code, body, out.stderr or ""


def fetch_list(place, order, pages):
    """Read pages of the signed-in server list in one ordering.

    order is "BestLatency" (nearest to you first) or "OccupancyAsc" (fewest
    players first). Returns a list of server dicts. Raises RuntimeError.
    """
    direction = "Asc" if order == "OccupancyAsc" else "Desc"
    rows, cursor = [], ""
    for _ in range(pages):
        while True:
            size = PAGE_SIZES[0]
            url = LIST_URL.format(place=place, cursor=cursor, direction=direction,
                                  order=order, limit=f"&limit={size}")
            code, body, headers = api(url)
            LIMITER.heard(headers, code == "429")
            if code == "400" and len(PAGE_SIZES) > 1 and not cursor:
                PAGE_SIZES.pop(0)          # this page size isn't accepted
                continue
            break
        if code == "429":
            raise RuntimeError("rate limited by Roblox")
        if code in ("401", "403"):
            raise RuntimeError(f"HTTP {code}: Roblox didn't accept the login. "
                               "Open the Roblox app, make sure you're signed "
                               "in, and restart this script")
        if code != "200":
            raise RuntimeError(f"HTTP {code} (is the place ID right?)")
        doc = json.loads(body)
        for s in doc.get("data") or []:
            if not (isinstance(s, dict) and isinstance(s.get("id"), str)
                    and UUID_RE.match(s["id"])):
                continue

            def num(key, default=None):
                v = s.get(key)
                return v if isinstance(v, (int, float)) else default
            rows.append({"id": s["id"].lower(), "playing": num("playing", 0),
                         "max": num("maxPlayers", 0), "ping": num("ping"),
                         "fps": num("fps", 60), "friends": num("friendCount", 0)})
        cursor = doc.get("nextPageCursor")
        if not (isinstance(cursor, str) and CURSOR_RE.match(cursor)):
            break
    return rows


def join_check(place, server_id, csrf=None):
    """Ask Roblox's join service whether a server will take you.

    The same question the game client asks before connecting, sent only to
    gamejoin.roblox.com, without connecting to the game server.
    Returns (http code, status or None). Status 2 means it will take you.
    """
    body = json.dumps({"placeId": int(place), "isTeleport": False,
                       "gameId": server_id, "gameJoinAttemptId": server_id})
    config = ['header = "Content-Type: application/json"',
              'user-agent = "Roblox/WinInet"',
              'data = "%s"' % body.replace('"', '\\"')]
    if csrf:
        config.append(f'header = "x-csrf-token: {csrf}"')
    try:
        code, text, headers = api(GAMEJOIN_URL, config, timeout=6, count=False)
    except RuntimeError:
        return "0", None
    if code == "403" and csrf is None:
        m = re.search(r"(?im)^x-csrf-token:\s*(\S+)", headers)
        if m and CSRF_OK.match(m.group(1)):
            return join_check(place, server_id, m.group(1))
    try:
        status = json.loads(text).get("status")
    except (ValueError, AttributeError):
        status = None
    return code, status if isinstance(status, int) else None


class Pool:
    """The servers worth hopping to, kept current in the background."""

    def __init__(self, place, band=10, max_players=None, allow_friends=False,
                 check=True):
        self.place = place
        self.band = band
        self.max_players = max_players
        self.allow_friends = allow_friends
        self.check = check
        self.lock = threading.Lock()
        self.rows = {}         # id -> server dict (+ "seen")
        self.best = None       # your lowest ping on offer
        self.visited = {}      # id -> None, in the order visited
        self.confirmed = {}    # id -> time the join service said yes
        self.bad = {}          # id -> (reason, when)
        self.refusals = {}     # reason -> count
        self.tiers = {}        # player count -> [accepted, refused]
        self.checks_total = 0
        self.check_times = []
        self.fetched_at = 0.0
        self.last_try = -1e9
        self.active_at = time.monotonic()
        self.wake = threading.Event()
        self.ready = threading.Event()
        self.fresh = threading.Event()
        self.announce = False
        self.last_note = -1e9
        self.no_ping_warned = False

    # ------------------------------------------------------------ ranking

    def group(self, row):
        """0 = your nearest ping group, 1 = next step out, and so on."""
        if row["ping"] is None or self.best is None:
            return 9
        over = row["ping"] - self.best - self.band
        return 0 if over <= 0 else 1 + int(over // STEP_MS)

    def eligible(self, row):
        if row["id"] in self.visited or row["id"] in self.bad:
            return False
        if row["playing"] >= row["max"] > 0 or row["fps"] < MIN_FPS:
            return False
        if row["friends"] and not self.allow_friends:
            return False
        if self.max_players is not None and row["playing"] > self.max_players:
            return False
        return True

    def rank(self, row):
        """Nearest group first, then fewest players, then lowest ping."""
        return (self.group(row), row["playing"],
                row["ping"] if row["ping"] is not None else 9999, row["id"])

    def tier_bad(self, playing):
        """True when servers with this many players almost always refuse."""
        ok, no = self.tiers.get(playing, (0, 0))
        return no >= 6 and ok < 0.2 * (ok + no)

    def candidates(self):
        """Eligible servers, best first. Call with the lock held."""
        rows = [r for r in self.rows.values() if self.eligible(r)]
        return sorted(rows, key=self.rank)

    # ------------------------------------------------------------ refresh

    def refresh_once(self):
        near = fetch_list(self.place, "BestLatency", NEAR_PAGES)
        empty = fetch_list(self.place, "OccupancyAsc", EMPTY_PAGES)
        now = time.monotonic()
        pings = [r["ping"] for r in near + empty if r["ping"] is not None]
        with self.lock:
            for r in near + empty:
                r["seen"] = now
                self.rows[r["id"]] = r
            self.rows = {k: v for k, v in self.rows.items()
                         if now - v["seen"] < ROW_TTL}
            live = [v["ping"] for v in self.rows.values() if v["ping"] is not None]
            self.best = min(live) if live else None
            self.fetched_at = now
        if not pings and not self.no_ping_warned:
            self.no_ping_warned = True
            print("  (Roblox sent no ping figures. Open the game's Servers tab "
                  "on roblox.com once so your connection gets measured.)")
        return len(near) + len(empty)

    def refresh_forever(self):
        next_idle = 0.0
        pending = True
        backoff = 0
        while True:
            if self.wake.is_set():
                self.wake.clear()
                pending = True
            now = time.monotonic()
            idle = now - self.active_at > IDLE_SECS
            due = pending or (now >= next_idle and not idle)
            if not due or now - self.last_try < MIN_GAP \
                    or LIMITER.available() < NEAR_PAGES + EMPTY_PAGES:
                self.wake.wait(0.25)
                continue
            pending = False
            self.last_try = now
            try:
                count = self.refresh_once()
                backoff = 0
                next_idle = time.monotonic() + REFRESH_SECS
                if self.announce:
                    self.announce = False
                    print(f"  refreshed: {count} servers read")
                self.fresh.set()
            except Exception as e:  # never let the refresher die
                backoff = min(backoff + 1, 6)
                next_idle = time.monotonic() + 5 * backoff
                if self.announce or time.monotonic() - self.last_note > 60:
                    self.announce = False
                    self.last_note = time.monotonic()
                    print(f"  (server list refresh failed: {e}; retry in "
                          f"{5 * backoff}s)")
            self.ready.set()

    # ------------------------------------------------------- confirmation

    def check_forever(self):
        """Keep the best few candidates confirmed with the join service."""
        while self.check:
            time.sleep(CHECK_GAP)
            now = time.monotonic()
            if now - self.active_at > IDLE_SECS:
                continue
            self.check_times = [t for t in self.check_times if now - t < 60]
            if len(self.check_times) >= CHECKS_PER_MIN:
                continue
            with self.lock:
                self.bad = {k: v for k, v in self.bad.items()
                            if now - v[1] < BAD_TTL}
                self.confirmed = {
                    k: t for k, t in self.confirmed.items()
                    if now - t < READY_TTL and k in self.rows
                    and self.eligible(self.rows[k])}
                if len(self.confirmed) >= READY_TARGET:
                    continue
                todo = [r for r in self.candidates()
                        if r["id"] not in self.confirmed]
                promising = [r for r in todo if not self.tier_bad(r["playing"])]
                if not todo:
                    continue
                cand = (promising or todo)[0]
                long_shot = not promising
            if long_shot:
                time.sleep(15)      # only unlikely ones left; barely poll
            self.check_times.append(time.monotonic())
            self.checks_total += 1
            code, status = join_check(self.place, cand["id"])
            if code == "429":
                time.sleep(30)
                continue
            if code in ("401", "403"):
                print(f"  (confirmation turned off: Roblox answered HTTP {code}; "
                      "hops carry on with automatic retry)")
                self.check = False
                return
            if code != "200":
                time.sleep(3)
                continue
            with self.lock:
                tally = self.tiers.setdefault(cand["playing"], [0, 0])
                tally[0 if status == 2 else 1] += 1
                if sum(tally) > 40:            # let old results fade
                    tally[0] //= 2
                    tally[1] //= 2
                if status == 2:
                    self.confirmed[cand["id"]] = time.monotonic()
                else:
                    reason = f"status {status}"
                    self.bad[cand["id"]] = (reason, time.monotonic())
                    self.refusals[reason] = self.refusals.get(reason, 0) + 1

    # --------------------------------------------------------------- pick

    def take(self):
        """Choose the next server. Returns (row, note) or (None, reason)."""
        with self.lock:
            now = time.monotonic()
            ok = [self.rows[k] for k, t in self.confirmed.items()
                  if now - t < READY_TTL and k in self.rows
                  and self.eligible(self.rows[k])]
            if ok:
                row = min(ok, key=self.rank)
                self.confirmed.pop(row["id"], None)
                note = "confirmed"
            else:
                todo = self.candidates()
                todo = [r for r in todo if not self.tier_bad(r["playing"])] or todo
                if not todo:
                    return None, ("nothing to hop to right now (list empty, or "
                                  "your limits exclude everything listed)")
                row = todo[0]
                note = "not confirmed yet" if self.check else ""
            self.visited[row["id"]] = None
            return row, note


def log_mark():
    """Current size of every Roblox client log (there can be several)."""
    marks = {}
    try:
        for f in LOG_DIR.glob("*.log"):
            if "CrashHandler" not in f.name:
                marks[f] = f.stat().st_size
    except OSError:
        pass
    return marks


REFUSE_RE = re.compile(
    rb'"jobId":"JoinGame=\d+;([0-9a-fA-F-]{36})","status":(\d+)')


def new_refusals(marks):
    """{server id: status} for join requests Roblox's join service turned
    down since marks. (A successful join doesn't log this line.)"""
    refused = {}
    for f, size in log_mark().items():
        start = marks.get(f, 0)
        if size <= start:
            continue
        try:
            with open(f, "rb") as fh:
                fh.seek(start)
                chunk = fh.read()
        except OSError:
            continue
        for m in REFUSE_RE.finditer(chunk):
            refused[m.group(1).decode().lower()] = int(m.group(2))
    return refused


def new_joins(marks):
    """Server IDs from 'Joining game' lines written since marks, in order."""
    found = []
    for f, size in log_mark().items():
        start = marks.get(f, 0)
        if size <= start:
            continue
        try:
            with open(f, "rb") as fh:
                fh.seek(start)
                chunk = fh.read()
        except OSError:
            continue
        for m in JOIN_RE.finditer(chunk):
            found.append((chunk.rfind(b"\n", 0, m.start()), f.name,
                          m.group(1).decode().lower()))
    # One client writes its joins in time order; that's the case that matters.
    return [sid for _, _, sid in sorted(found, key=lambda t: (t[1], t[0]))]


def check_landing(wanted, marks, timeout=25, settle=4):
    """Find out which server Roblox actually ended up in, from its own logs.

    Read-only: Roblox writes a 'Joining game <id>' line for every join.
    Keeps watching a few seconds after the first join, because the client
    can be sent somewhere else right after.
    Returns (result, message); result is "ok", "bounced", "other",
    "refused" (the join service said no) or "nojoin".
    """
    wanted = wanted.lower()
    deadline = time.monotonic() + timeout
    first_seen = None
    joins = []
    while time.monotonic() < deadline:
        time.sleep(0.25)
        joins = new_joins(marks)
        if not joins:
            status = new_refusals(marks).get(wanted)
            if status is not None:
                return "refused", (f"Roblox's join service refused {wanted[:8]} "
                                   f"(status {status})")
        if joins and first_seen is None:
            first_seen = time.monotonic()
            deadline = max(deadline, first_seen + settle + 1)
        if first_seen is not None and time.monotonic() - first_seen >= settle:
            break
    if not joins:
        return "nojoin", ""
    if joins[-1] == wanted:
        return "ok", f"landed in the server asked for ({wanted[:8]})"
    if wanted in joins:
        return "bounced", (f"!! joined {wanted[:8]} as asked, then something "
                           f"inside the client teleported it to "
                           f"{joins[-1][:8]} right after")
    return "other", (f"!! Roblox joined {joins[-1][:8]} instead of the one "
                     f"asked for ({wanted[:8]})")


def quit_roblox():
    subprocess.run(["/usr/bin/pkill", "-x", "RobloxPlayer"], capture_output=True)
    for _ in range(50):
        if subprocess.run(["/usr/bin/pgrep", "-x", "RobloxPlayer"],
                          capture_output=True).returncode != 0:
            return
        time.sleep(0.1)


def send_hop():
    """Signal the running hopper. Used by the hotkey."""
    try:
        pid = int(PIDFILE.read_text())
        cmd = subprocess.run(["/bin/ps", "-p", str(pid), "-o", "command="],
                             capture_output=True, text=True).stdout
        if "hop.py" not in cmd:
            raise ValueError
        os.kill(pid, signal.SIGUSR1)
    except (OSError, ValueError):
        sys.exit("No running hopper. Start one with: python3 hop.py <place>")


def roblox_count():
    out = subprocess.run(["/usr/bin/pgrep", "-x", "RobloxPlayer"],
                         capture_output=True, text=True)
    return len(out.stdout.split())


def follow_up(pool, restart, wanted, marks, seq, attempt, cold):
    """After a hop: confirm it landed, and try another server if it didn't."""
    result, message = check_landing(wanted, marks,
                                    timeout=45 if cold else NOJOIN_SECS)
    if seq != HOP_SEQ[0]:
        return                      # you already hopped again yourself
    if message:
        print("     " + message)
    count = roblox_count()
    if count > 1:
        print(f"     !! {count} Roblox instances are running; a link can land "
              "in the wrong one. Close the extras.")
    if result == "refused":
        with pool.lock:
            pool.bad[wanted] = ("refused on join", time.monotonic())
    if result not in ("nojoin", "refused"):
        return
    if attempt >= MAX_TRIES:
        print(f"     Roblox didn't join after {attempt} servers in a row. "
              "Check the Roblox window for an error.")
        return
    if result == "nojoin":
        print(f"     no join after {45 if cold else NOJOIN_SECS}s (Roblox "
              "dropped the link?)")
    print(f"     trying another server, attempt {attempt + 1} of {MAX_TRIES}")
    hop(pool, restart, attempt + 1)


def hop(pool, restart, attempt=1):
    t0 = time.perf_counter()
    row, note = pool.take()
    if row is None:
        print("  " + note)
        pool.wake.set()
        return
    if restart:
        quit_roblox()
    HOP_SEQ[0] += 1
    seq = HOP_SEQ[0]
    marks = log_mark()
    link = (f"roblox://experiences/start?placeId={pool.place}"
            f"&gameInstanceId={row['id']}")
    subprocess.Popen(["/usr/bin/open", "-b", "com.roblox.RobloxPlayer", link])    # by name: an iOS Roblox (PlayCover) can own roblox:// links
    ms = (time.perf_counter() - t0) * 1000
    cold = restart or roblox_count() == 0
    threading.Thread(target=follow_up,
                     args=(pool, restart, row["id"], marks, seq, attempt, cold),
                     daemon=True).start()
    ping = "ping n/a" if row["ping"] is None else f"your ping {row['ping']:.0f} ms"
    group = pool.group(row)
    where = ("nearest group" if group == 0 else
             f"{group} step{'s' if group > 1 else ''} out: nothing emptier "
             "was available nearer")
    extra = f"  [{note}]" if note else ""
    age = time.monotonic() - pool.fetched_at
    print(f"  hop -> {row['id']}  {row['playing']:.0f} of {row['max']:.0f} "
          f"players  {ping}  ({where}){extra}  "
          f"(list {age:.0f}s old, sent in {ms:.0f} ms)")
    pool.wake.set()  # pull a fresh list for the next hop


def show_status(pool):
    with pool.lock:
        rows = list(pool.rows.values())
        best = pool.best
        print(f"  your best ping on offer: "
              f"{'n/a' if best is None else '%.0f ms' % best}; near means up to "
              f"{'n/a' if best is None else '%.0f ms' % (best + pool.band)}")
        by_group = {}
        for r in rows:
            by_group.setdefault(pool.group(r), []).append(r)
        for g in sorted(by_group)[:4]:
            members = by_group[g]
            pings = sorted({r["ping"] for r in members if r["ping"] is not None})
            counts = {}
            for r in members:
                counts[r["playing"]] = counts.get(r["playing"], 0) + 1
            spread = ", ".join(f"{c} with {n:.0f}" for n, c in sorted(counts.items()))
            label = "nearest group" if g == 0 else f"{g} out" if g < 9 else "no ping"
            span = (f"{pings[0]:.0f}-{pings[-1]:.0f} ms" if pings else "")
            usable = sum(1 for r in members if pool.eligible(r))
            print(f"    {label} {span}: {len(members)} servers ({usable} usable); "
                  f"by players: {spread}")
        friends = sum(1 for r in rows if r["friends"])
        if friends:
            print(f"    servers with a friend in them: {friends} "
                  + ("(allowed)" if pool.allow_friends else "(skipped)"))
        if pool.check:
            said_no = ", ".join(f"{n}x {why}" for why, n in
                                sorted(pool.refusals.items())) or "none"
            print(f"    confirmed and waiting: {len(pool.confirmed)}; "
                  f"turned down: {said_no}; checks this session: "
                  f"{pool.checks_total}")
            for n in sorted(pool.tiers):
                ok, no = pool.tiers[n]
                skip = "  <- skipping these" if pool.tier_bad(n) else ""
                print(f"    servers with {n:.0f} players: {ok} accepted, "
                      f"{no} refused{skip}")
        else:
            print("    confirmation is off")


def main():
    global COOKIE, CHECKS_PER_MIN
    ap = argparse.ArgumentParser(
        description="Hop to the emptiest Roblox server in your nearest ping group.")
    ap.add_argument("place", nargs="?", help="place ID or roblox.com game URL")
    ap.add_argument("--hop", action="store_true",
                    help="tell the running hopper to hop now")
    ap.add_argument("--band", type=float, default=10, metavar="MS",
                    help="ms above your best ping that still counts as near (10)")
    ap.add_argument("--max-players", type=int, default=None, metavar="N",
                    help="never pick a server with more than N players")
    ap.add_argument("--allow-friends", action="store_true",
                    help="don't skip servers with a friend in them")
    ap.add_argument("--no-check", action="store_true",
                    help="skip the join-service confirmation")
    ap.add_argument("--checks-per-min", type=int, default=CHECKS_PER_MIN,
                    metavar="N", help="ceiling on confirmations a minute (20)")
    ap.add_argument("--restart", action="store_true",
                    help="quit Roblox before each hop (slower)")
    ap.add_argument("--login", action="store_true", help=argparse.SUPPRESS)
    ap.add_argument("--max-ping", type=float, help=argparse.SUPPRESS)
    args = ap.parse_args()

    if args.hop:
        return send_hop()
    if not args.place:
        ap.error("give a place ID or URL, or use --hop")
    CHECKS_PER_MIN = max(1, min(60, args.checks_per_min))

    COOKIE = app_cookie()
    if not COOKIE:
        sys.exit("Couldn't read your login from the Roblox app's cookie file.\n"
                 "Open the Roblox app, make sure you're signed in, and try again.")

    pool = Pool(parse_place(args.place), band=max(0.0, args.band),
                max_players=args.max_players,
                allow_friends=args.allow_friends, check=not args.no_check)

    # SIGUSR1 wakes the main loop through a pipe; no work is done in the handler.
    r, w = os.pipe()
    os.set_blocking(w, False)
    signal.signal(signal.SIGUSR1, lambda *_: None)
    signal.set_wakeup_fd(w)

    PIDFILE.parent.mkdir(parents=True, exist_ok=True)
    PIDFILE.write_text(str(os.getpid()))

    threading.Thread(target=pool.refresh_forever, daemon=True).start()
    if pool.check:
        threading.Thread(target=pool.check_forever, daemon=True).start()
    pool.ready.wait(20)
    with pool.lock:
        near = sum(1 for x in pool.rows.values() if pool.group(x) == 0)
        best = pool.best
    print(f"Place {pool.place}: your best ping is "
          f"{'unknown' if best is None else '%.0f ms' % best}, {near} servers "
          "in that group.")
    print("Enter/Space = hop, r = refresh, s = status, q = quit.")

    fd = sys.stdin.fileno()
    saved = None
    if sys.stdin.isatty():
        saved = termios.tcgetattr(fd)
        tty.setcbreak(fd)

    last = 0.0
    try:
        while True:
            readable, _, _ = select.select([fd, r], [], [])
            keys = ""
            if r in readable:
                os.read(r, 64)
                keys += "\n"            # hotkey signal counts as a hop
            if fd in readable:
                data = os.read(fd, 64)
                if not data:            # terminal closed
                    break
                keys += data.decode(errors="ignore").lower()
            if "q" in keys or "\x03" in keys:
                break
            was_idle = time.monotonic() - pool.active_at > IDLE_SECS
            if keys:
                pool.active_at = time.monotonic()
            if was_idle and keys:
                # The list went stale while idle: get a fresh one first.
                print("  waking up, reading a fresh list...")
                pool.fresh.clear()
                pool.wake.set()
                pool.fresh.wait(6)
            if "s" in keys:
                show_status(pool)
            if "r" in keys:
                print("  refreshing...")
                pool.announce = True
                pool.wake.set()
            if any(k in keys for k in "\n\r "):
                now = time.monotonic()
                if now - last >= DEBOUNCE_SECS:
                    last = now
                    hop(pool, args.restart)
    except KeyboardInterrupt:
        pass
    finally:
        if saved is not None:
            termios.tcsetattr(fd, termios.TCSADRAIN, saved)
        PIDFILE.unlink(missing_ok=True)
        print("bye")
    os._exit(0)  # don't wait on a request that is mid-flight


if __name__ == "__main__":
    main()
