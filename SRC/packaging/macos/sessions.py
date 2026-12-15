#!/usr/bin/env python3
"""Runs fixed ex and vi sessions on a build and compares what they leave with the results of the
Linux release, which are recorded in sessions-linux.json next to this file.

    sessions.py BIN_DIR            compare; exit 1 on a difference
    sessions.py BIN_DIR --record   write sessions-linux.json (on Linux, from the release archive)

ex gets its commands on a pipe: compared are the output, the messages, the exit status and the
files.  vi runs on a pseudo-terminal: compared are the exit status, the files and whether the
terminal modes are restored, not the screen (it depends on the system's terminfo entry).
The helpers exrecover and expreserve are not run: the editor looks for them in /opt/lean-vi.
"""
import fcntl, json, os, pty, select, shutil, signal, struct, subprocess, sys, tempfile, termios, time

T = "".join(f"line {i} of the file\n" for i in range(1, 101))
W = "alpha beta gamma\ndelta epsilon\n\nzeta eta theta iota\nkappa\n"
U = "grüße aus köln\nčćžšđ ČĆŽŠĐ\n日本語テキスト\nplain\n"
E = "\x1b"
LOOP = ("link", "loop")
EX = {
    "print": ("1,3p\n$p\n=\n.=\n5,7nu\n2l\nq\n", {"f": T}),
    "substitute": ("%s/line \\([0-9]*\\)/\\1:LINE/\n1,5p\ns/of/&&/g|p\nw\nq\n", {"f": T}),
    "global": ("g/7/d\nv/1/d\n%p\nwq\n", {"f": T}),
    "move": ("1m$\n2,3t0\n4,5j\n%p\nw g\nq\n", {"f": W}),
    "append": ("a\nnew one\nnew two\n.\n1i\ntop\n.\n3c\nchanged\n.\n%p\nx\n", {"f": W}),
    "undo": ("2d\nu\nu\n%p\n$d|$d\nu\n%p\nq!\n", {"f": W}),
    "regex": ("%s/[aeiou]/<&>/g\n%p\nu\n%s/\\<\\([a-z]\\)/\\u\\1/g\n%p\n%s/[^[:alpha:]]/_/g\n%p\nwq\n", {"f": W}),
    "case": ("%s/.*/\\U&/\n%p\n%s/.*/\\L&/\n%p\nwq\n", {"f": U}),
    "utf8": ("%l\n%s/ö/oe/g\n%s/[čć]/c/g\n3s/./X/\n%p\n/日*/\nwq\n", {"f": U}),
    "bad-utf8": ("%l\n%p\ns/./X/g\np\n1s/./X/g\np\nwq\n", {"f": "a\udce9b\udcff\nok\n"}),
    "filter": ("%!sort\n%p\n1!tr a-z A-Z\n%p\nw\nq\n", {"f": W}),
    "shell": ("!echo hello; exit 3\nr !echo read; echo two\n%p\nw !cat\n!!\nq!\n", {"f": W}),
    "big-filter": ("%!cat\n$=\n%!sort -r\n1,2p\nq!\n", {"f": "".join(f"row {i:06d}\n" for i in range(60000))}),
    "no-file": ("e nothere\nr nothere\nso nothere\nw\nq\n", {"f": W}),
    "directory": ("e ../tmp\nr ../tmp\nw! ../tmp\nq!\n", {"f": W}),
    "not-a-directory": ("r f/x\nw f/x\nq\n", {"f": W}),
    "link-loop": ("r loop\nw " + "n" * 300 + "\nr " + "n" * 300 + "\nq\n", {"f": W, "loop": LOOP}),
    "exists": ("w g\nw! g\nw >>g\nq\n", {"f": W, "g": "g\n"}),
    "tags": ("ta foo\n.p\nta nosuch\nq\n", {"f": W, "tags": "foo\tg\t/^line 42 /\n", "g": T}),
    "new-file": ("a\nhello\n.\nw\nq\n", {}),
    "nul-noeol": ("p\nw\nq\n", {"f": "a\0b\nno newline"}),
    "glob": ("e g*\nf\nq\n", {"f": W, "gx": T}),
    "long-line": ("s/$/Z/\n1w! g\n2p\nwq\n", {"f": "x" * 20000 + "\nsecond\n"}),
}
VI = {      # name: (keys, files); None sends a terminal resize, a number a signal
    "insert": (["ihello" + E, "ofoo\x08bar" + E, "Atail" + E, ":wq\r"], {"f": W}),
    "delete": (["dd", "p", "x", "dw", "D", "u", "ZZ"], {"f": W}),
    "change": (["cwNEW" + E, "w.", "ccwhole" + E, "rX", "~~~", "J", ":x\r"], {"f": W}),
    "yank": (["yyp", '"ayw', '"aP', "3yy", "G", "p", "5.", "u", "U", ":wq\r"], {"f": W}),
    "scroll": (["\x06", "\x06x", "\x02x", "\x04x", "Gx", "50Gx", ":wq\r"], {"f": T}),
    "search": (["/50\r", "x", "nx", "?3\r", "x", ":wq\r"], {"f": T}),
    "filter": (["!Gsort\r", ":wq\r"], {"f": W}),
    "utf8": (["iäöü" + E, "jx", "~", "jx", "x", "i日本" + E, "A€" + E, ":wq\r"], {"f": U}),
    "literal": (["i\x16\x1b\x16\x03\x16\x01\x16\x19\x16\x14" + E, ":wq\r"], {"f": W}),
    "control": (["i\x16\x19\x16\x14\x0f\x19" + E, "\x0f", "\x14", "x", ":wq\r"], {"f": W}),
    "interrupt": (["itext\x03", "jx", ":wq\r"], {"f": W}),
    "resize": (["\x06x", None, "\x06x", ":wq\r"], {"f": T}),
    "sigint": (["x", int(signal.SIGINT), "jx", ":wq\r"], {"f": W}),
}


def prepare(base, files):
    shutil.rmtree(base, ignore_errors=True)
    for d in ("home", "tmp", "d"):
        os.makedirs(f"{base}/{d}")
    for n, c in files.items():
        if c == LOOP:
            os.symlink(n, f"{base}/d/{n}")
        else:
            with open(f"{base}/d/{n}", "wb") as f:
                f.write(c.encode("utf-8", "surrogateescape"))
    return {"HOME": base + "/home", "PATH": "/usr/bin:/bin", "SHELL": "/bin/sh", "LANG": UTF8, "LC_ALL": UTF8,
            "TERM": "vt100", "TZ": "UTC", "EXINIT": f"set directory={base}/tmp"}


def modes(fd):
    m = termios.tcgetattr(fd)
    if sys.platform == "darwin":
        m[3] &= ~0x20000000     # PENDIN: the kernel's own note, set by every change to line mode
    return m


def text(b):
    return b.decode("latin-1")


def left(base):
    r = {}
    for n in sorted(os.listdir(base + "/d")):
        if not os.path.islink(f"{base}/d/{n}"):
            with open(f"{base}/d/{n}", "rb") as f:
                b = f.read()
            r[n] = text(b) if len(b) < 25000 else f"{len(b)} bytes"
    return {"files": r, "scratch files": len(os.listdir(base + "/tmp"))}


def run_ex(exe, base, script, files):
    env = prepare(base, files)
    p = subprocess.run([exe, "f"], input=script.encode(), capture_output=True, cwd=base + "/d", env=env, timeout=120)
    return {"exit": p.returncode, "out": text(p.stdout), "err": text(p.stderr), **left(base)}


def run_vi(exe, base, keys, files):
    env = prepare(base, files)
    master, slave = pty.openpty()
    size = lambda r, c: fcntl.ioctl(master, termios.TIOCSWINSZ, struct.pack("HHHH", r, c, 0, 0))
    size(24, 80)
    before = modes(slave)
    # The editor's parent is the session's leader, as a shell would be: it tells the editor's
    # process id and, at the end, its exit status and whether the terminal modes are back (asked
    # there, because macOS takes the terminal away when the leader ends).
    told, tell = os.pipe()
    leader = os.fork()
    if leader == 0:
        try:
            os.setsid()
            fcntl.ioctl(slave, termios.TIOCSCTTY, 0)
            signal.signal(signal.SIGINT, lambda *_: None)
            editor = os.fork()
            if editor == 0:
                for fd in (0, 1, 2):
                    os.dup2(slave, fd)
                os.closerange(3, 64)
                os.chdir(base + "/d")
                os.execve(exe, ["vi", "f"], env)
            os.write(tell, b"%d\n" % editor)
            w = os.waitpid(editor, 0)[1]
            status = f"exit {os.WEXITSTATUS(w)}" if os.WIFEXITED(w) else f"signal {os.WTERMSIG(w)}"
            os.write(tell, json.dumps([status, modes(slave) == before]).encode())
        finally:
            os._exit(127)
    os.close(tell)
    editor = int(os.read(told, 20))

    def settle(first, quiet):       # read until the editor has been quiet for a moment
        end = time.time() + 20
        while time.time() < end and select.select([master], [], [], first)[0]:
            try:
                if not os.read(master, 65536):
                    return      # macOS: every descriptor of the other side is closed
            except OSError:
                return
            first = quiet
    settle(20, 0.5)
    for k in keys:
        if k is None:
            size(12, 60)
        elif isinstance(k, int):
            os.kill(editor, k)
        else:
            os.write(master, k.encode())
        settle(0.5, 0.2)
    end = time.time() + 30
    while not select.select([told], [], [], 0)[0] and time.time() < end:
        settle(0, 0.05)
        time.sleep(0.02)
    if select.select([told], [], [], 0)[0]:
        status, restored = json.loads(os.read(told, 100))
    else:
        os.kill(editor, signal.SIGKILL)
        status, restored = "did not end", False
    os.waitpid(leader, 0)
    os.close(told)
    os.close(slave)
    os.close(master)
    return {"exit": status, "terminal restored": restored, **left(base)}


def main():
    exe = os.path.join(os.path.abspath(sys.argv[1]), "ex")
    recorded = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sessions-linux.json")
    got = {}
    with tempfile.TemporaryDirectory() as t:
        base = os.path.realpath(t) + "/w"
        for n, s in EX.items():
            got["ex " + n] = run_ex(exe, base, *s)
        vi = os.path.join(os.path.dirname(exe), "vi")
        for n, s in VI.items():
            got["vi " + n] = run_vi(vi, base, *s)
    if sys.argv[2:] == ["--record"]:
        with open(recorded, "w", encoding="utf-8") as f:
            json.dump(got, f, indent=1, sort_keys=True)
            f.write("\n")
        return 0
    with open(recorded, encoding="utf-8") as f:
        want = json.load(f)
    bad = [n for n in sorted(set(got) | set(want)) if got.get(n) != want.get(n)]
    for n in bad:
        print(f"FAILED: {n}\n  Linux: {json.dumps(want.get(n))[:600]}\n  here:  {json.dumps(got.get(n))[:600]}")
    print(f"sessions: {len(got) - len(bad)} of {len(got)} as on Linux")
    return 1 if bad else 0


UTF8 = "en_US.UTF-8" if sys.platform == "darwin" else "C.UTF-8"
if __name__ == "__main__":
    if len(sys.argv) < 2 or sys.argv[2:] not in ([], ["--record"]):
        sys.exit(__doc__)
    sys.exit(main())
