# Temp file, preserve file and recovery protocol of the frozen ex/vi build

Paths that start with `oracle/` or `compat/` are paths of the evidence repository.
`oracle/src`, `oracle/resolved` and `oracle/stage` are not committed there: the source is
unpacked from `oracle/archive/`, `oracle/resolve-source.sh` writes the resolved copy and
`oracle/build-reference.sh` the stage (`docs/BUILDING.md` of the evidence repository).

Scope: Heirloom ex/vi 3f1e9786 as built by `oracle/build-reference.sh` on x86-64 Linux
(`-DVMUNIX`, no `LARGEF`, glibc).  Sources: `ex_temp.c`, `ex_temp.h`, `ex_tune.h`,
`expreserve.c`, `exrecover.c`, `ex_subr.c` (`preserve`, `onhup`), `ex_unix.c` (`recover`,
`revocer`, `waitfor`), `ex.c`, `ex_cmds.c`.  Line numbers refer to `oracle/src/`
(same numbering in `oracle/resolved/`).  **[probe]** = confirmed against the built
reference; numeric constants were resolved with a compile probe using the frozen flags.
Requirement IDs (`TMP-…`, `REC-…`) point into `compat/requirements/core-part02.json` (TMP)
and `core-part04.json` (REC).

---------------------------------------------------------------------------------------

## 1. Resolved constants

| name | value | where |
| --- | --- | --- |
| `BUFSIZ` (editor and both helpers) | 2048 (`LINE_MAX`) | `ex.h:236-238`, `expreserve.c:119-123` |
| `FNSIZE` | 256 (`_POSIX_PATH_MAX`) | `ex_tune.h:118` |
| `LBLKS` | 900 | `ex_tune.h:152` |
| `HBLKS` | 2 = `1 + (FNSIZE + LBLKS*sizeof(bloc)) / BUFSIZ` | `ex_tune.h:154` |
| `sizeof(struct header)` | 2072 | `ex_temp.h:181-187` |
| `line` / `bbloc` / `bloc` | int32 / int32 / int16 | `ex.h:192-207` |
| `time_t` / `uid_t` | 8 / 4 bytes | glibc x86-64 |
| `INCRMT` / `OFFBTS` / `OFFMSK` / `LBTMSK` | 1024 / 10 / 01777 / 01776 | `ex_temp.h:119-132` |
| `BLKMSK` / `NMBLKS` | 077777 / 077770 (32760) | `ex_temp.h` |
| `BNDRY` / `SHFT` | 2 / 0 | `ex_temp.h` |
| `MAXDIRT` | 12 | `ex_tune.h:156` |
| `INCORB` | 32 (= 65536 / BUFSIZ) | `ex_tune.h:165-170` |
| first text address | `INCRMT*(HBLKS+2)` = 4096 | `ex_temp.c:118-123` |
| byte order | little-endian, native struct layout | |

Note the mismatch that shapes everything below: **blocks on disk are 2048 bytes, but one
block number covers only 1024 units of line address** (the VMUNIX parameters were tuned
for `BUFSIZ` 1024).

## 2. File layout (identical for a temp file and a preserved copy)

All integers little-endian.

```
offset      size   content
0           8      Header.Time    time of last sync (time_t)
8           4      Header.Uid     real uid of the editor
12          4      Header.Flines  number of lines at last sync (int32)
16          256    Header.Savedfile  current file name, NUL terminated ("LOST" if patched, §5)
272         1800   Header.Blocks[900]  int16 block numbers of the line-pointer blocks
2072..4095         unused (zero; exrecover writes "LOST\0" at 4088, §6.3)
4096        2048   block 2: line pointers, slots 0..511
6144        2048   block 3: line pointers, slots 512..1023
8192        ...    block 4 onward: line text, and further pointer blocks allocated on demand
```

* `Blocks[0] = 2`, `Blocks[1] = 3` always (`ex_temp.c:124-125`; checked by expreserve).
  `Blocks[k]` for k ≥ 2 is assigned at sync time once the buffer has at least `512*k` lines;
  the entry after the last assigned one is −1 (`ex_temp.c:379-388`); other entries are 0.
* **Pointer array** (`ex_temp.c:374-399`): slot 0 holds `(int32)Header.Time` on disk;
  slots `1..Flines` are the line pointers in buffer order; slot `Flines+1` is also written
  (memory garbage/undo area) and must be ignored.  Pointer block k is at file offset
  `Blocks[k] * 2048` and carries slots `512k .. 512k+511`.
* **Line pointer** (int32): bit 0 = global-command mark (may be set on disk if a sync
  happened while marks were set — ignore it); block number `b = (p >> 10) & 077777`;
  offset `o = p & 01776` (even, 0..1022).
* **Line text**: NUL-terminated raw bytes starting at file offset `b*2048 + o`.  The text
  runs on inside the same 2048-byte block past offset 1023; if it reaches byte 2047 it
  continues at byte 0 of block `b+1`, then `b+2`, … (`getline`, `ex_temp.c:196-211`:
  `nleft = BUFSIZ - off`, next block = `(p & ~OFFMSK) + INCRMT`).  No newline is stored.
* **Allocation** (`putline`, `ex_temp.c:213-241`): the allocation pointer `tline` starts at
  4096 and advances by `len+1` rounded up to even.  So the next line's address is
  `p + roundup2(len+1)`, i.e. `(b, o)` advanced in 1024-unit blocks, while the bytes were
  written 2048 per block.  The upper half of a block (bytes 1024..2047) only ever holds the
  tail of a line that started in its lower half; after a line that overflows byte 2047 the
  following block numbers are partly consumed by its continuation and skipped by `tline`.
  **[probe]** 61-byte line at address 5088 (block 4, offset 992) lies at file offsets
  9184..9244; the next line has address 5150 (block 5, offset 30).
* Text is append-only: every stored or modified line gets a fresh address; old text stays.
  Bytes not referenced by any pointer are unspecified (zero or stale buffer content).
* Sizes: a small buffer gives a 10240-byte file (5 blocks) **[probe]**.  Limits: a request
  for block number 32760..32767 → `" Tmp file too large"` (33,546,240 address units; file up
  to 67,092,480 bytes); more than 900 pointer blocks (460,799 lines) → same message at sync.
  The check of the block number does not catch every overflow: `tline` advances by the length of the stored
  line, so one long line can carry it from below 33,546,240 to past 33,554,432 (2^25) without
  a block in 32760..32767 being requested; the block number of the next address is taken
  from its low bits, starts again from 0, and that line is written over earlier text.
  **[run 2026-12-11]** a file of three lines (`first`, 34,000,000 × `x`, `last`): read
  without error; `:w` writes 891,026 bytes (the long line comes back as 891,010 × `x`
  followed by `last`), exit 0, in the reference and in the port alike.  The arithmetic
  agrees: `last` gets address 4102 + 34,000,002 = 34,004,104, i.e. block 439, offset 136,
  which is byte 891,010 of the long line.
  **[port 1.0.1]** The port no longer follows the reference here: `putline` and `synctmp`
  check the address against 33,554,432 (2^25) before they store, and give
  `" Tmp file too large"` (root README, "Deliberate differences from the original").

Example header **[probe]** (`od -t x1`): `1a f5 02 6b 00 00 00 00 | e9 03 00 00 |
02 00 00 00 | 66 2e 74 78 74 00 …` and at 272: `02 00 03 00 ff ff 00 00 …`; at 4096:
`1a f5 02 6b | 20 10 00 00 | 0a 10 00 00 | 0e 10 00 00` (slot 0 = time, line 1 = 4128,
line 2 = 4106, slot 3 ignored).

## 3. Names, modes, directories

| artifact | path | creation |
| --- | --- | --- |
| temp file | `<directory option>/Ex%010d` (pid + attempt) | `O_CREAT|O_EXCL|O_RDWR|O_NOFOLLOW`, 0600, ≤ 21 attempts (`ex_temp.c:131-168`) |
| register file | same with `Rx` (`ex_temp.c:480-502`) | same flags; created at first register use; not part of recovery |
| preserved copy | `<PRESERVEDIR>/Ex` + 2 letters + `%010d` (pid of expreserve) | `O_CREAT|O_EXCL|O_WRONLY|O_TRUNC|O_NOFOLLOW`, 0600 (`expreserve.c:279, 439-452, 486-537`) |

* `directory` defaults to `/var/tmp` (`ex_data.c:97-98`); `TMPDIR` is not consulted.  A
  missing/non-directory value is fatal at buffer initialisation: `"<path>" <strerror>`,
  exit status 1 **[probe]**.
* Letters of the preserved copy: pattern ``Exa`XXXXXXXXXX``; `mknext` increments the last
  letter (`` ` `` → `a`, so the first name is `Exaa…`), carrying into the first letter after
  `z`; it probes with `stat` until a free name is found.  After `zz` it prints
  `Can't find a name<TAB>` and keeps cycling.
* Compiled-in paths of this build (reference stage `oracle/stage`; the candidate uses the
  same): helpers `/opt/lean-vi/libexec/{expreserve,exrecover}` (not setuid), preserve
  directory `/var/preserve` (mode 1777 from `make install`; in the sandbox every run binds
  a private directory there).  The helpers
  hard-code `/var/tmp` as *their* temp directory (`expreserve.c:155`, `exrecover.c:128`).
* `fileinit()` keeps the existing temp file when nothing was stored since the last
  initialisation (`tline == 4096`); otherwise it unlinks the old file and creates a new one
  (`ex_temp.c:118-123`).  `cleanup(1)` at exit unlinks temp and register files.

## 4. Checkpoint model (what is on disk when)

Writers:

1. **Text blocks.**  One output buffer holds the block containing `tline`; it is written
   when allocation moves to another block, and at every sync.  Two input buffers are
   written back only if modified.  (`getblock`/`blkio`, `ex_temp.c:243-324`.)
2. **In-core window.**  Blocks 0..31 are mirrored in memory (`INCORB`).  While `laste` is
   set — during the load performed by `:edit`/`:next`/`:recover` (`ex_cmds.c:351-361,
   596-612`) — writes of those blocks are *not* sent to the file.  They are flushed with a
   single `write` of blocks `0..n-1` when a block ≥ 32 is first written (`blkio` → `tflush`)
   or by the next `TSYNC`.  That bulk write stores zeros over blocks 0..3 (header and first
   pointer blocks) until a sync rewrites them.  After such a load `tlaste()` resets
   `dirtcnt` to 0 if deferred blocks exist.
3. **Sync** (`synctmp`, `ex_temp.c:351-413`): skipped when the buffer is empty or deferred
   in-core blocks exist; otherwise flush the three buffers, set `Time`/`Uid`, write the
   pointer blocks, set `Flines`, write the header.  **No `fsync`** (`#ifdef notdef`).

When a sync happens:

* `TSYNC()` (`ex_temp.c:415-427`): if `dirtcnt > 12` → flush in-core window, `dirtcnt = 0`,
  `synctmp()`.  Called before each ex command is read when not inside a global
  (`ex_cmds.c:150-157`), after each line taken by ex text input (`ex_cmdsub.c:138-141`), and
  before each visual command (`ex_vmain.c:146-153`).
* `preserve()` (`:preserve`, SIGHUP, SIGTERM): unconditional flush + `synctmp()`.
* `dirtcnt` is incremented by every `putline()` (each stored line, including lines read
  from the file) and once more per ex text-input line; reset by `fileinit`, by a syncing
  `TSYNC`, by `syserror()`, and by `tlaste()` as above.

Resulting contract (**[probe]**, 20-line file, SIGKILL after N one-line substitutes, then
`exrecover <dir> f`):

| situation | on disk |
| --- | --- |
| small file whose line count plus later stores is ≤ 12 (e.g. 5 lines + 1 change) | temp file length 0 → nothing recoverable (`File not found`) |
| 20-line single-block file just loaded | synced at the first prompt (dirtcnt = 20 > 12): original text recoverable |
| N = 12 further changes | still the original text |
| N = 13 | image with 13 changes |
| N = 14 | image with 13 changes (the 14th is lost) |
| 200-line file (several blocks, all < block 32) just loaded, 1 change | temp file length 0 (in-core window, dirtcnt reset) |

A recovered image is always "the buffer as of the last completed sync".  Text blocks
referenced by a synced pointer array are never rewritten with different bytes, so the
image stays valid while editing continues.  Inconsistent windows: during the pointer/header
writes of a sync, and between a bulk in-core flush and the next sync during a large load.
SIGKILL preserves kernel-cached writes; nothing is promised across power loss.

## 5. Preserve protocol

Editor side (`ex_subr.c:1060-1081`):

```
tflush(); synctmp();
pid = fork();
child:  close(0); dup(tfile);               # stdin = temp file, O_RDWR, shared offset
        execl(EXPRESERVE, "expreserve", (char *)0);
        _exit(1);
parent: waitfor();                          # waits for all children
        return rpid == pid && status == 0;  # a helper killed by a signal counts as status 0
```

* `:preserve` → `error("File preserved.")` on success, `error("Preserve failed!")` otherwise
  (`ex_cmds.c:507-519`); the temp file stays in use.
* SIGHUP / SIGTERM (`onhup`, `ex_subr.c:999-1019`; installed only when the signal was not
  ignored at start-up; also used when stdin stops being a tty): ignore further INT/HUP;
  unmodified buffer → `cleanup(1)`, exit 0; modified → `preserve()`; success →
  `cleanup(1)`, exit 0; failure → exit 1 **leaving the temp files**.
  **[port 1.0.2]** The port no longer follows the reference here: in a visual or open mode wait
  for a command or for typed text it first stores the line under the cursor (`hupSaveLine`), so
  a buffer that is "unmodified" in the reference, because the only change is in `linebuf` or is
  text still being typed (`genbuf`), counts as modified once the line is stored (root README, "Deliberate differences from the original").
* An empty buffer is not synced, so a never-synced temp file makes the helper fail.

`expreserve` (argc == 1, `expreserve.c:216-235, 358-484`):

1. `lseek(0, 0)`, read 2072 bytes of header.  Reject (`Buffer format error<TAB>` on stderr,
   exit 1) if the read is short, `Flines < 0`, `Blocks[0] != 2`, `Blocks[1] != 3`,
   `Uid != getuid()`, or the seek back to 0 fails.
2. If `Savedfile` is empty: write the header back **to the temp file** with
   `Savedfile = "LOST"` (the copy then carries that name).
3. Pick the name (§3), create it, `chown(name, Header.Uid, 0)` (failure ignored).
4. Copy stdin to it in 2048-byte reads until EOF.  Write error → `perror(name)`, unlink,
   exit 1.
5. `notify()`: if `getpwuid(Header.Uid)` succeeds, `putenv("MAILRC=/dev/null")`,
   `setuid(getuid())`, `popen("/bin/mail <login>", "w")` and write:

   ```
   Subject: editor saved ``<name>''
   You were editing the file "<name>"
   at <Www Mmm dd hh:mm> on the machine ``<nodename>''
   when the editor was killed.
   <empty line>
   You can retrieve most of your changes to this file
   using the "recover" command of the editor.
   An easy way to do this is to give the command "vi -r <name>".
   This method also works using "ex" and "edit".
   ```

   For a nameless buffer the first four lines are `Subject: editor saved ``LOST''`,
   `You were editing a file without a name`, `at <time> on the machine ``<host>'' when the
   editor was killed.`, `Since the file had no name, it has been named "LOST".`  The reason
   text is `the system went down` in collector mode.  Time = `ctime(Header.Time)` cut after
   the minutes.  If `/bin/mail` is missing the shell's complaint goes to the inherited
   stderr **[probe]** (`sh: 1: /bin/mail: not found`).  Exit status 0 regardless of mail.

`expreserve <any argument>` (collector, e.g. `-a` at boot; `expreserve.c:237-274`): real
uid must be 0 (`NOT super user`, exit 1); `chdir("/var/tmp")`; for every regular file named
`Ex*`: open read/write, validate as above but **without** the uid check, copy, unlink the
source, notify.  Failures are silent; exit 0.

## 6. Recovery

### 6.1 How the editor calls the helper

* `ex -r` / `-L` without file operand: `execl(EXRECOVER, "exrecover", "-r", 0)` replaces the
  editor (`ex.c:545-552`).
* `ex -r file …`: `savedfile = file`; initial command `recover` instead of `next`
  (`ex.c:553, 633-635`); the flag is sticky — later `:next` also recovers (`ex_cmds.c:478-479`).
* `:recover [file]` (`ex_cmds.c:584-613`): `init()` (fresh buffer), `laste++`, `recover()`,
  `rop2()` (read the pipe as file text), `revocer()` (wait), `rop3()` if status 0.
* `recover()` (`ex_unix.c:385-410`): `pipe`, `fork`; child: `close(2); dup(1)` (helper's
  stderr = editor's stdout), `close(1); dup(pipe write end)`,
  `execl(EXRECOVER, "exrecover", <directory option>, <file>, 0)`.
* `revocer()` (`ex_unix.c:441-450`): non-zero exit status → `edited = 0`; else `change()`
  (buffer modified).

Screen result **[probe]**: `"name" [Dated: Sun Nov 22 14:17:24] 3 lines, 14 characters`,
buffer `[Modified]`; when nothing is found: `"name" File not found`.

### 6.2 `exrecover -r` (listing, `exrecover.c:233-240, 353-446`)

For `PRESERVEDIR` and then `/var/tmp`: `opendir` + `chdir` (failure: `perror(dir)`, skip),
print `<dir>:`; collect entries whose name starts with `E`, that open read-only, whose
2072-byte header reads completely and whose `Uid == getuid()`; none → `No files saved.`;
else sort by `Savedfile` (strcmp) then newest first and print

```
On <Www Mmm dd> at <hh:mm> saved <Flines> lines of file "<Savedfile>"
```

Everything goes to fd 2; exit 0.  The table holds 50 entries per directory; more is
undefined behaviour in the reference.  Live sessions' synced temp files in `/var/tmp` are
listed too **[probe]**.

### 6.3 `exrecover <dir> <file>` (`exrecover.c:241-330, 519-648`)

1. Scan `<dir>`, then `PRESERVEDIR`: for each entry starting with `E`: open **read/write**,
   read the header, require `strcmp(Savedfile, file) == 0` and `Uid == getuid()`.  Each
   match gets `"LOST\0"` written at file offset 4088 and is counted; the one with the
   greatest `Time` is kept open.
2. None → ` File not found`, exit 1.  (`error()` appends a newline only when fd 2 is a tty
   in canonical mode.)  Wrong argc → ` Wrong number of arguments to exrecover`, exit 1.
3. Print (fd 2) ` [Dated: <ctime, 19 chars>` + `]` or `, newest of <n> saved]`.
4. Read `Flines+1` pointers: for k = 0,1,…: seek `Blocks[k]*2048`, read
   `min(2048, remaining*4)` bytes.  Short read → `perror(path)`, exit 1.
5. `scrapbad()` (670-749): `size` = file length; `b = ((size | 1) >> 10) & 077777`; read
   blocks at `b*2048` downward until one contains a NUL; `cnt` = index of its last NUL;
   `maxt = ((b << 10) | cnt) & ~1`.  **[port 1.0.3, read in the code]** The port starts at
   `min((size | 1) >> 10, 077777)` so the block number no longer wraps at 33,554,432 bytes.
   If `b` is odd and `cnt` is 1024 or more, `|` loses bit 10 of `cnt`.  In this case the port
   sets `maxt` to `(b << 10) | 1022`, the last possible line start in the block.
   Every pointer `> maxt` is "lost": replaced by the pointer value 4088 and reported as
   ` [Lost line(s): 1-13 101-200]` (single numbers or `first-last`).  Pointer 4088 decodes to
   block 3, offset 1016 = file offset 7160, i.e.
   the middle of pointer block 3 — **not** the `LOST` text at file offset 4088.  Lost lines
   therefore come out as the bytes at 7160 up to the first NUL: an empty line unless the
   buffer has more than ~766 lines.  **[probe]** 17-block image cut to 10 blocks:
   ` [Dated: …] [Lost line(s): 1-13 101-200]`, 200 lines out, the lost ones empty.
   In both versions, if `b` is even and `cnt` is 1024 or more, `maxt` falls in the next block.
   Some pointers into that block pass the check even if the block is missing.  Reading them
   then fails with a short read → ` <strerror>`, exit 1.
6. Write all lines to stdout, each followed by `\n`.
7. `unlink` the chosen image if its path is absolute; exit 0.

Properties: no locking; the original file is never written; a second recovery finds the
next older image or nothing; a **live** session's synced temp file with the same name and
uid is an eligible (and usually newest) candidate and gets unlinked after being read.
exrecover's line buffer is a fixed 4096 bytes: images containing longer lines overrun it
(reference undefined behaviour).

## 7. Exit statuses

| program | 0 | 1 |
| --- | --- | --- |
| `expreserve` (stdin) | copy made | format error, cannot create, write error |
| `expreserve -a` | scan finished (individual files may have been skipped) | not super-user, cannot enter `/var/tmp` |
| `exrecover -r` | always | — |
| `exrecover dir file` | lines written | bad argc, not found, read/alloc/write error |
| editor after SIGHUP/SIGTERM | unmodified, or preserved | preserve failed (temp files kept) |

## 8. What a compatible implementation must reproduce

* Writer: the exact layout of §2 (2072-byte header, pointer blocks via `Blocks[]`, the
  2048/1024 text addressing), `Blocks[0..1] = 2,3`, slot 0, even addresses, the name and
  mode rules of §3, sync points of §4, and the `LOST` patch of §5.
* Reader: tolerate bit 0 in pointers, the extra slot, arbitrary bytes in unreferenced
  areas, `"LOST\0"` at 4088, and apply the selection, scavenging and deletion rules of §6.
* Helper orchestration: argv vectors, descriptor plumbing, exit-status mapping, message
  texts and their destinations (helper diagnostics on fd 2, which the editor redirects to
  its stdout for `:recover`).
