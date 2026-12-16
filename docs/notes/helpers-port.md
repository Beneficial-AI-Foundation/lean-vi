# exrecover / expreserve: Lean port — notes for the editor-side port

A working note of the port of the two helpers, kept because code comments cite it (UB-1 to
UB-8).  It was written while the editor itself was still being ported; what it asks of the
editor (§3 and the list at the end of §8) has since been done: see `SRC/LEAN/CODE/Main.lean`,
`main` in `SRC/LEAN/CODE/Vi/Ex.lean`, `preserve` in `SRC/LEAN/CODE/Vi/ExSubr.lean`, `recover`
and `waitfor` in `SRC/LEAN/CODE/Vi/ExUnix.lean`.  Paths that start with `SRC/` are paths of
the app repository.  Paths that start with `oracle/`, `tests/`, `harness/`, `reports/` or
`stage/`, and `docs/BUILDING.md`, are paths of the evidence repository; `oracle/resolved`,
`oracle/stage`, `stage/` and `harness/bin/` are not committed there but made by its scripts
(`docs/BUILDING.md`).  "The report" is `reports/M8-helpers-differential.md` there, with its
parts A to E and U; the `REF-UB-…` and `BUF.…` names are identifiers of its discrepancy
files and requirements.

Scope: the two helper programs of the frozen reference (`oracle/resolved/exrecover.c`,
`expreserve.c`) as ported in `SRC/LEAN/CODE/Vi/Exrecover.lean` and `SRC/LEAN/CODE/Vi/Expreserve.lean`.
The on-disk format and the checkpoint model are described in
[`recovery-format.md`](recovery-format.md); this note covers what that one does not: the
exact process-level protocol, what the Lean executables do to behave like a plain C
program, the undefined behaviour found in the C helpers with the decision taken for each,
and what could and could not be tested.  Evidence: `reports/M8-helpers-differential.md`
(`tests/recovery/run.sh`).

## 1. What exists

| item | where |
| --- | --- |
| `exrecover` port (19 functions of exrecover.c) | `SRC/LEAN/CODE/Vi/Exrecover.lean`, namespace `Vi.Exrecover`, entry `Vi.Exrecover.run` |
| `expreserve` port (5 functions of expreserve.c) | `SRC/LEAN/CODE/Vi/Expreserve.lean`, namespace `Vi.Expreserve`, entry `Vi.Expreserve.run` |
| executables | `lean_exe exrecover` (root `CODE.ExrecoverMain`), `lean_exe expreserve` (root `CODE.ExpreserveMain`) in `SRC/LEAN/lakefile.lean` |
| install | `SRC/scripts/install.sh DESTDIR` → `DESTDIR/opt/lean-vi/{bin/ex (1755) + vi view edit vedit -> ex, bin/wvi (755), libexec/exrecover (755), libexec/expreserve (755)}`; the candidate the evidence is about is the release archive unpacked in `stage/candidate/opt/lean-vi` (`docs/BUILDING.md`) |
| compiled-in paths | `Vi.Config.EXRECOVER`, `EXPRESERVE` (`/opt/lean-vi/libexec/…`), `PRESERVEDIR` (`/var/preserve`, = the reference's, `oracle/stage/opt/lean-vi`), fixed in `SRC/scripts/gen_config.py` (the committed `SRC/LEAN/CODE/Vi/Config.lean`); the helpers also hard-code `/var/tmp` |

Both modules are self-contained (imports: `CODE.Vi.Basic`, `CODE.Vi.Sys`, `CODE.Vi.CStr`, `CODE.Vi.Config`,
`CODE.Vi.Core.TempFile`);
every name lives in its own namespace, so the editor's `getline`, `getblock`, `H`, `dot`,
`error`, … do not clash.  Nothing in them is meant to be called from the editor: the
editor talks to the helpers only through `fork`/`exec`.

`SRC/scripts/install.sh` runs `SRC/scripts/build.sh ex exrecover expreserve` and stages the
result with `SRC/packaging/linux/stage.sh`; when the build fails it installs nothing.

## 2. Protocol between editor and helpers

All of this is reference behaviour, confirmed by running the *reference editor* with the
Lean helpers bound over the reference helper paths (report, part D).

### 2.1 `expreserve` with no argument (`:preserve`, SIGHUP, SIGTERM, tty read failure)

Editor (`ex_subr.c:1061 preserve`): `tflush(); synctmp(); fork();` child:
`close(0); dup(tfile); execl(EXPRESERVE, "expreserve", (char *)0); exitex(1)`; parent:
`waitfor()`; success iff `rpid == pid && status == 0`.

* argv is exactly `["expreserve"]` — **any** argument switches the helper to collector
  mode (§2.2).
* fd 0 must be the temp file opened **read/write** (it is a `dup` of `tfile`, so the file
  offset is shared with the editor; the helper seeks to 0 itself).  The helper *writes*
  through fd 0: for a nameless buffer it stores the header back with `Savedfile = "LOST"`
  (the editor's in-memory header is not changed — the next `synctmp` rewrites the empty
  name).  With a read-only fd 0 the patch silently fails and the copy has an empty name.
* fd 1 is closed by the helper and re-opened as the preserve file (so the preserve file is
  fd 1 of the mail command too: anything `mail` prints on stdout is appended to it).
  fd 2 gets `Buffer format error<TAB>` / `perror` texts (no newline after the TAB form).
* Exit status: 0 = copy made (mail failures do not matter); 1 = anything else.
  `waitfor()` maps a helper **killed by a signal to status 0**, i.e. "File preserved." —
  see the mail race in §7.
* Checks before copying: full 2072-byte header, `Flines >= 0`, `Blocks[0] == 2`,
  `Blocks[1] == 3`, `Uid == getuid()` (this mode only), `lseek(0, 0) == 0` (fd 0 must be
  seekable).  An empty buffer is never synced by the editor, so its temp file is empty and
  the helper answers `Buffer format error` (the editor then prints `Preserve failed!`).
* Result: `PRESERVEDIR/Ex<l1><l2><10-digit pid of the helper>`, mode 0600, byte copy of the
  temp file, `chown(file, H.Uid, 0)` attempted and ignored.
* Mail: `getpwuid(H.Uid)`; if found: `MAILRC=/dev/null` is put into the environment,
  `setuid(getuid())`, then `popen("/bin/mail <login>", "w")`, i.e.
  `execve("/bin/sh", ["sh", "-c", "--", "/bin/mail <login>"])`.  **`/bin/mail` is an
  absolute path; `PATH` is not used.**  The whole message is written with one `write`
  when the stream is closed; the helper then waits for the shell.  Message text:
  `recovery-format.md` §5 (byte-exact in the port; compared through a fake `/bin/mail`).
  Time in the message: `ctime(H.Time)` cut to 16 characters; host: `uname().nodename`.

### 2.2 `expreserve <anything>` (collector, conventionally `-a` at boot)

* `getuid() != 0` → `NOT super user\n` on fd 2, exit 1 (checked before anything else).
* `chdir("/var/tmp")`, `opendir(".")`; for each entry whose name starts with `Ex`, that
  `stat`s (symlinks followed) as a regular file: `close(0); open(name, O_RDWR)`; same
  checks as above minus the uid check; copy; `unlink(name)` (a symlink is removed, its
  target stays); mail with the reason `the system went down`.  All failures are silent.
  Exit 0.
* Names within one run continue the letter sequence: `Exaa…`, `Exab…`, … `Exaz…`,
  `Exba…` (same pid digits).
* Entries are processed in `readdir` order.

### 2.3 `exrecover -r` (`ex -r` / `ex -L` without a file: the editor `execl`s the helper in its place)

Everything is written to **fd 2**; nothing to fd 1; exit 0 always.  For `PRESERVEDIR`,
then `/var/tmp`: `<dir>:\n`, then either `No files saved.\n` or one line per saved file,
sorted by name (`strcmp`), newest first:
`On <Www Mmm dd> at <hh:mm> saved <Flines> lines of file "<Savedfile>"\n`.
A directory that cannot be opened or entered gives `perror(dir)` instead.  Only entries
starting with `E`, readable, with a complete header and `Uid == getuid()` count.  The
helper `chdir`s into each directory.

### 2.4 `exrecover <directory> <file>` (`:recover`, `ex -r file`)

Editor (`ex_unix.c:386 recover`): `pipe`; child: `close(2); dup(1); close(1); dup(pvec[1]);
close(pvec[1]); execl(EXRECOVER, "exrecover", svalue(DIRECTORY), file, (char *)0)`; the
editor then reads the pipe as file text (`rop2`) and waits (`revocer`): exit status ≠ 0 →
`edited = 0`, otherwise `change()`.

* argv: `["exrecover", <value of the directory option>, <file name>]`.  The name is
  compared with `strcmp` against the header's `Savedfile` (the name exactly as the user
  gave it when editing; nothing is canonicalised; at most 255 bytes are used).  A nameless
  buffer is recovered under the name `LOST`.
* fd 1 (the pipe): the recovered lines, each followed by `\n`, nothing else.  First
  `write` 2048 bytes, then 8192-byte chunks.
* fd 2 (the editor's stdout): ` [Dated: Www Mmm dd hh:mm:ss` + `]` or
  `, newest of <n> saved]`, optionally ` [Lost line(s): 5-7 20]`; errors
  ` File not found`, ` Wrong number of arguments to exrecover`, ` Not enough core for lines`,
  ` Tmp file too large`, ` <strerror>` (after a single space written separately), or
  `perror(<path of the image>)`.  **No trailing newline**, except that `error()` adds
  `\n` when fd 2 is a terminal in canonical mode (`tcgetattr(2)` + `ICANON`).
* Exit status 0 after writing the text (also when there were lost lines, and for an image
  with `Flines <= -1`, which yields no text); 1 for every error.
* Side effects: every candidate with matching name and uid is opened **read/write** (a
  read-only image is skipped) and gets `"LOST\0"` written at file offset 4088; the chosen
  image (greatest `Time`; first one in `readdir` order on ties; `Time <= 0` is never
  chosen) is unlinked after the text has been written, if its path starts with `/`
  (i.e. not for a relative directory argument).  The helper `chdir`s to `PRESERVEDIR`.
* Search order: `<directory>` first (plain temp files of dead — or live — editors are
  candidates), then `PRESERVEDIR`.

### 2.5 What the output depends on

* `getuid()` (never the effective uid), `H.Uid`.
* `ctime()`: the `TZ` environment variable / `/etc/localtime` (the helpers never call
  `setlocale`; all messages and `strerror` texts are in the C locale).
* `uname().nodename`, the passwd entry of `H.Uid` (mail only).
* `readdir` order (ties, the 50-entry table, collector naming).
* The inherited SIGPIPE disposition (broken pipe: killed by SIGPIPE, or ` Broken pipe`,
  exit 1, when it is ignored).

## 3. Making a Lean executable behave like the C program

The Lean runtime changes process state before `main` runs; the helpers undo this in
`Vi.Exrecover.run` / `Vi.Expreserve.run`.  **The editor executable needs the same
treatment** where it matters.

| runtime behaviour | consequence | what the helpers do |
| --- | --- | --- |
| sets SIGPIPE to `SIG_IGN` | a broken pipe would give `EPIPE` instead of death by SIGPIPE; children (mail) would inherit "ignored" | the adapter records the inherited dispositions in a constructor (`Sys.initialSigmode`); `run` restores SIGPIPE to default when it was default |
| opens descriptors of its own at start-up (event loop) | if 0–2 are closed at exec, the runtime occupies them; `close(1); open(...)` would hit the runtime's descriptors | an adapter constructor parks closed 0–2 on `/dev/null`; `Sys.restoreClosedStdio` (first thing in `run`) closes them again.  **Note for `ex`: unless its `main` calls `Sys.restoreClosedStdio`, descriptors 0–2 that were closed at start stay open on `/dev/null`.** |
| runs `main` on a secondary thread | `kill(getpid(), sig)` is delivered asynchronously; glibc executes `setuid` once per thread | the SIGSEGV emulation (UB-6) waits for the signal; nothing else is affected.  (`Sys.editorThreadInit` is called first in both helper mains.) |
| installs SIGSEGV/SIGBUS handlers | only relevant for UB-6 | reset to default before raising |

Further deliberate mechanics:

* **Descriptor numbers.**  The C code uses literal descriptors (0, 1, 2) and relies on
  "lowest free descriptor" (`close(1); open(pattern)`).  The port issues the same calls in
  the same order; where the C library holds a descriptor (`opendir` … `closedir`) the port
  holds one too (`opendir` in `Vi.Exrecover`, `tf` in `Vi.Expreserve.main`), so that
  behaviour with closed standard descriptors is identical (report: "stdin, stdout, stderr
  closed").  The directory *names* are read at once (`Sys.readdir`), which equals the C
  library's buffered `readdir` for directories whose entries fit one 32 KiB `getdents`
  buffer; beyond that, concurrent changes to the directory could be seen differently.
* **`errno`.**  Several messages print a *stale* `errno` (a short read sets none):
  `perror(nb)` after a short read of the line table, ` <strerror>` after a short block
  read, `perror(pattern)` after a short write.  Both ports keep an explicit `errno` cell
  that every system-call wrapper updates like the C library does.  Typical stale value:
  `EBADF` from `close(-1)` / the double `close(tfile)` in `searchdir`
  (`…/Exaa…: Bad file descriptor`), `ENOENT` from `mknext`'s last `stat`, `EPERM` from the
  ignored `chown`.  Verified cases are in the report (damaged images, RLIMIT_FSIZE).
* **`exit`** is `_exit` (`Sys.exitNow`): neither program has buffered output at exit (the
  mail stream is flushed by `pclose`).
* **`popen`/`pclose`** are done with `pipe`, `fork`, `dup2`, `execv("/bin/sh", ["sh","-c","--",cmd])`,
  one `write` of the whole message, `close`, `waitpid`.  glibc uses `posix_spawn`
  (`vfork`-like); see the race in §7.
* **`perror`**: glibc first `dup`s fd 2 and tries to make a `"w+"` stream of the copy;
  for a write-only descriptor that fails, the copy is closed again and the text goes to
  fd 2 (for a read/write one, e.g. a terminal, it goes through the copy).  The port
  writes to fd 2 directly — the same open file either way.  Unobservable; one of the
  normalisations of the system-call trace comparison.
* **`qsort`**: glibc 2.39 sorts stably (merge sort); the port uses a stable insertion
  sort, so entries with equal name and time keep `readdir` order on both sides.
* **`sbrk`** of the line table: replaced by `Sys.vmProbe` (an anonymous mapping of the same
  size, unmapped at once) so that ` Not enough core for lines` appears under the same
  kernel policy (verified with `RLIMIT_DATA`); the table itself grows as blocks are read.

## 4. Native primitives added (append-only, `SRC/LEAN/native/lvplat.c` + `SRC/LEAN/CODE/Vi/Sys.lean`)

| Lean | C | purpose |
| --- | --- | --- |
| `Sys.strerror` | `lv_strerror` | `strerror(errno)` text |
| `Sys.ctimeStatic` | `lv_ctime_static` | `ctime(3)` proper (the existing `lv_ctime` uses `ctime_r`, which fails for years > 9999 where `ctime` does not); reports NULL |
| `Sys.chown` | `lv_chown` | `chown(2)` |
| `Sys.setuid` | `lv_setuid` | `setuid(2)` |
| `Sys.unameNodename` | `lv_uname_nodename` | host name for the mail text |
| `Sys.initialSigmode` | `lv_initial_sigmode` + constructor `lv_record_initial_signals` | signal dispositions inherited at exec |
| `Sys.vmProbe` | `lv_vm_probe` | "would the kernel grant n more bytes" (stand-in for `sbrk`) |
| `Sys.restoreClosedStdio` | `lv_restore_closed_stdio` + constructor `lv_park_closed_stdio` | closed standard descriptors (§3) |

The two constructors run in every executable linked with the adapter (also `ex`); they
only record state, except that closed descriptors 0–2 are parked on `/dev/null` until
`restoreClosedStdio` is called.

## 5. Undefined behaviour in the C helpers and the decisions taken

No helper writes uninitialised memory to a file: `expreserve` writes back the header
exactly as read (plus `LOST`), `exrecover` writes only `"LOST\0"`.

| id | source | what the reference does | port | comparison |
| --- | --- | --- | --- | --- |
| UB-1 | `exrecover.c:419, 435-445` (`listfiles`, `enter`) more than `NENTRY` = 50 files of the user in one directory | `fp`/`ecount` keep growing: `qsort` and the print loop run over stack memory beyond `svbuf[50]`.  Observed (varies from run to run): 51–60 files → the listing with garbage lines, then `*** stack smashing detected ***` and SIGABRT, or SIGSEGV right after the directory header; 120 files → SIGSEGV | the replacement rule of `enter` is applied to the 50 slots as written; the 50 real entries are sorted and printed; exit 0 | not compared (report part U); exactly 50 entries are compared |
| UB-2 | `exrecover.c:282` `blocks[b]` with `b >= LBLKS` (image with more than 460 800 pointers) | reads the globals behind `H`; in the frozen binary these are zero-initialised and never written (`nm`: `H` is followed by `tspace`, the termcap pointers, …) → block 0 | reads 0 | compared for one probe (`Flines beyond LBLKS * 512`: identical 2.3 MB of output); layout dependent beyond ~1400 blocks |
| UB-3 | `Savedfile` without NUL (foreign/damaged header): `strcmp`/`%s` (`exrecover.c:636, 444`, `expreserve.c` notify) run on into `Blocks`; `enter` copies it unbounded into `sf_name[257]` | name = bytes up to the first NUL, which lies in `Blocks` (`02 00 …`) for any image that passes expreserve's checks (there the one-byte overrun of `sf_name` hits padding); `exrecover -r` lists any `E*` image of the user without that check, so the name can run on to 2056 bytes (the zero padding behind `H` ends it) and `enter` stores it + NUL over the 528-byte record (`sf_lines` @260 from 260 bytes on, the listed name becomes 264 name bytes + entry name from 264 on, `sf_time` @520 from 520 on, NULL `ctime` -> SIGSEGV) and the following records; past `svbuf` (528·slot + n ≥ 26400, slots 47..49 only) canary abort / SIGSEGV: REF-UB-FIX6-1 (fix6) | the C string is taken from the raw header image, ending at the latest with the image; `svfileRecord` models the record image inside `svbuf` (fix6) | compared (`unterminated name`, `Eunterminated`): identical; FIX6 suite, BUF.S3.SFNAME.* |
| UB-4 | `exrecover.c:817 getline`: `linebuf` is 4096 bytes and never grows, the *editor's* grows (`ex_subr.c:1200`).  An image line of 4096 bytes or more overruns the heap (`genbuf` is the neighbour) | observed with images written by the reference editor: 4095–4104 bytes correct; 4200/6000/20000 → exit 0 with corrupted text (wrong bytes, wrong length); 70000 → SIGSEGV, no output.  stderr is still identical | the line is recovered intact (no emulation of the overrun) | not compared for stdout (report part U); lines up to 4090 bytes are compared.  **Consequence for interop: the reference helper cannot correctly recover any image — its own editor's or the candidate's — that contains a line longer than about 4100 bytes.** |
| UB-5 | `exrecover.c:261-266`: `H.Flines++` overflows for `INT_MAX`; `sbrk(negative)` | the increment wraps; glibc's `sbrk` with a negative amount asks the kernel to shrink the break below its start, the kernel leaves it unchanged and glibc reports success (the helper never grew the break: its allocator uses `mmap`) → no lines, exit 0, **image removed** | same (wrap to `INT_MIN`; negative counts allocate nothing) | compared (`Flines = -1, -2, -1000000, INT_MIN, INT_MAX`): identical |
| UB-6 | `exrecover.c:255-256, 437-438`, `expreserve.c:286-287`: `ctime()` returns NULL for a time stamp whose year overflows `int`; the result is dereferenced | SIGSEGV (in expreserve: after the copy has been made and before any mail) | terminates itself with SIGSEGV at the same point (the editor's `waitfor` distinguishes a signal from an exit status) | compared: identical (`rc=-11`, same files) |
| UB-7 | `exrecover.c:441` `xfprintf(xstderr, &cp[11])`: time text used as format | harmless: `hh:mm` contains no `%` | formatted as a format string without arguments | compared |
| UB-8 | `exrecover.c:826, 828` `tl += INCRMT` signed overflow | wraps; only bits 10–24 are used | `Int32` arithmetic | compared (negative pointers) |

## 6. Reference behaviour that looks wrong but is defined

The port follows the reference here except for the two changes to `scrapbad` below.

* A lost line is replaced by the pointer 4088, which decodes to file offset 7160 (block 3,
  offset 1016), not to the `LOST` text at offset 4088.
* `scrapbad` can report a valid line as lost.  In the tests of the port (report part U), the
  reference editor wrote an image with a 6000-byte or a 20000-byte line followed by one more
  line.  Both helpers gave ` [Lost line(s): 4]`.  The *text* output differed only because of UB-4.
  **Read in the code, since 1.0.3.**  The port differs from the reference in two places in
  `scrapbad`.  The reference starts its search at the file size divided by 1024, keeping only
  15 bits.  The port limits the block number to 32767 so it no longer wraps at 33,554,432 bytes.
  The reference uses `(bno << 10) | cnt`, where `cnt` is the position of the last zero byte in
  the block (0 to 2047).  In an odd-numbered block `|` loses bit 10 of `cnt`.  If `cnt` is 1024
  or more there, the port counts all possible line starts in the block.
  In an even-numbered block a position of 1024 or more can still let some pointers into the
  next block pass the check.  If that block is missing, the read fails (exit 1, see §3 for
  ` Bad file descriptor`).
* An image with `Flines <= -1` is "recovered" as nothing and removed (exit 0).
* `exrecover -r x` is a recovery of file `x` from directory `-r`.
* `-a` is not parsed: any argument selects the collector.
* The collector trusts every `Ex*` file in `/var/tmp` (no uid check, symlinks followed).
* `mknext` loops forever (printing `Can't find a name<TAB>`) when all 676 names of a pid
  exist — reachable with 677 collectable files in one collector run.  Ported, not tested.

## 7. A race inside the reference: missing `/bin/mail`

When `/bin/mail` does not exist the shell exits immediately (`sh: 1: /bin/mail: not
found` on the inherited stderr).  The helper's `write` of the message then races with the
shell's exit: usually the write comes first (status 0); if the shell is gone first, the
helper dies from SIGPIPE — *after* the copy is complete in stdin mode (the editor reports
success, since a signal counts as status 0), in the middle of the run in collector mode
(remaining files stay in `/var/tmp`).  Observed in the reference: 1–2 of 10 runs under
load.  The port has the same structure (it does not suppress SIGPIPE), but `fork` instead
of `posix_spawn` shifts the odds.  The differential suite therefore runs the "no
`/bin/mail`" scenarios with SIGPIPE ignored (both orders then give the same result) and
reports the default case as informational.

## 8. Testing

`tests/recovery/run.sh [-v] [--table FILE]` (≈ 10 s) builds the fixtures in a
`mktemp` directory and runs every program inside `harness/bin/sbx` with the reference
stage `oracle/stage/opt/lean-vi` bound at `/opt/lean-vi` (the Lean helpers, by default those
of `stage/candidate/opt/lean-vi/libexec`, bound over its helper paths for the Lean side),
`--bind <tmp> /var/preserve --bind <tmp> /var/tmp`, a fixture directory
bound over `/usr/bin` (= `/bin`) that contains copies of `sh`, `cat`, `echo` and the fake
`mail`, and `env -i`-style environments (`HOME`, `PATH`, `LC_ALL=C`, `TERM=dumb`,
`MAILLOG`).  The real preserve directory and the real `/var/tmp` are never touched.

* Root-only paths (`expreserve -a`) run through `rootns` (built from `tests/recovery/rootns.c`) — a nested user
  namespace mapping the invoking user to uid 0, started inside `sbx` (the only binary
  allowed to create user namespaces on the test machine).  `getuid()` is 0 there, files of the
  invoking user appear as root's, other uids are unmapped.
* Not testable without real privileges, hence untested: `chown` of the preserve file to a
  *different* existing user (in the namespace it fails with `EINVAL` for the real uid and
  succeeds only for uid 0), `setuid(getuid())` dropping privileges of a set-uid helper
  (the reference installs the helpers without set-uid bits), delivery through a real
  `/bin/mail`, a preserve directory owned by another user, and power-loss durability.
* Not covered by counted comparisons: UB-1, UB-4 (stdout), the SIGPIPE race of §7, the
  677-file loop of §6, directories larger than one `getdents` buffer (§3).

Requests / hints for the editor port:

1. Exec the helpers with exactly the argument vectors and descriptor plumbing of §2; the
   helpers do not look at the environment except `TZ` (through `ctime`).
2. `preserve()` must hand over a read/write, seekable fd 0; `recover()` must make the
   helper's fd 2 a copy of the editor's fd 1.
3. Treat "helper killed by a signal" as status 0 (`waitfor`), as the reference does.
4. Call `Sys.restoreClosedStdio` early in `main` if `ex` is to see closed standard
   descriptors as closed (§3); decide deliberately about SIGPIPE (the runtime ignores it;
   `Sys.initialSigmode` tells what was inherited).
5. End-to-end tests run a stage (`stage/candidate`, see `docs/BUILDING.md`):
   `Vi.Config.EXRECOVER/EXPRESERVE` are `/opt/lean-vi/libexec/…`, and the sandbox binds
   `<stage>/opt/lean-vi` at `/opt/lean-vi`.
