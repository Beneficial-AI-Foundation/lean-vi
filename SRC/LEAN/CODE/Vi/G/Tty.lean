/-
Global state and constants of `ex_tty.h`: terminal capabilities, tty modes,
cursor tracking and the macro (`map`/`abbreviate`) tables; plus the termios
layout facts (Linux x86-64, glibc) the tty code of the reference relies on.

Representation summary
* Capability strings are `IO.Ref (Option ByteArray)` (`none` = null pointer).
  The reference stores them in `tspace` through `aoftspace`; the port holds
  the strings themselves.
* `tty`/`normf` and every `struct termios` value passed around (`ostart`,
  `setty`, `ostop`, `normal`, `unixex`, `unixwt`, `ovend`) are `Termios`, the
  raw 60-byte `struct termios` image exchanged with `Sys.tcgetattr`/
  `Sys.tcsetattr`; fields are read and updated with the `Termios.*`
  accessors.
* The macro tables are arrays of `MapEnt` holding the strings directly.  The
  reference packs the strings into `mapspace` (limit `MAXCHARMACS`, never
  reclaimed); `msnext`/`imsnext` keep the fill counts so that the "Too much
  macro text" error is reproduced.

Omitted (with reason)
* `libterm/libterm.h` (ex_tty.h:77) — the build links the system libtinfo;
  its entry points are `Sys.tgetent`/`tgetflag`/`tgetnum`/`tgetstr`/`tgoto`/
  `tputs`.
* `tspace`, `aoftspace` (ex_tty.h:108,110) — storage area for capability
  strings and its fill pointer, only passed to `tgetstr`; the port's
  `Sys.tgetstr` returns the string by value.
* `mapspace`, `imapspace` (ex_tty.h:237,238) — string storage of the macro
  tables; replaced by the `MapEnt` fields plus the counters `msnext`/`imsnext`.
* `map`, `addmac1` (ex_tty.h:246,247) — function prototypes (`Vi.H.ExVget`,
  `Vi.H.ExCmdsub`); `addmac(a, b, c, d)` (ex_tty.h:249) is
  `addmac1(a, b, c, d, 0)` and is defined next to `addmac1`.
* `var` — C plumbing.
* Not in ex_tty.h in this build: there is no `ttymode` type (tty modes are
  `struct termios` → `Termios`); `pfast` and `ospeed` are declared in ex.h
  (`Vi.G.Ex`); `xPC`, `sstrs`, `sflags`, `fkeys`, `costnum` are file-level
  definitions of ex_tty.c (owner: `Vi.ExTty`).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G.Tune
import CODE.Vi.G.Ex

namespace Vi

/-! ### `struct termios` (Linux x86-64, glibc; verified with a C probe)

`sizeof (struct termios)` = 60.  Offsets: `c_iflag` 0, `c_oflag` 4, `c_cflag`
8, `c_lflag` 12 (each a 32-bit `tcflag_t`, little endian), `c_line` 16,
`c_cc[NCCS = 32]` 17..48, `c_ispeed` 52, `c_ospeed` 56. -/

/-- The raw image of a `struct termios` as returned by `Sys.tcgetattr` and
accepted by `Sys.tcsetattr`/`Sys.cfgetospeed`.  Being an abbreviation of
`ByteArray`, use the accessors in function-call form (`Termios.c_lflag t`)
when `t` is not syntactically typed `Termios`. -/
abbrev Termios := ByteArray

namespace Termios

/-- `sizeof (struct termios)`. -/
def SIZE : Nat := 60

/-- An all-zero `struct termios` (the C initial value of `tty`/`normf`). -/
def blank : Termios := ⟨Array.replicate 60 0⟩

/-- Little-endian 32-bit field at byte offset `off`. -/
@[inline] def getU32 (t : Termios) (off : Nat) : UInt32 :=
  (cget t off).toUInt32 ||| ((cget t (off + 1)).toUInt32 <<< 8) |||
    ((cget t (off + 2)).toUInt32 <<< 16) ||| ((cget t (off + 3)).toUInt32 <<< 24)

/-- Store a little-endian 32-bit field at byte offset `off`. -/
@[inline] def setU32 (t : Termios) (off : Nat) (v : UInt32) : Termios :=
  (((t.set! off v.toUInt8).set! (off + 1) (v >>> 8).toUInt8).set! (off + 2)
    (v >>> 16).toUInt8).set! (off + 3) (v >>> 24).toUInt8

/-- `t.c_iflag` — input modes. -/
@[inline] def c_iflag (t : Termios) : UInt32 := getU32 t 0
/-- `t.c_iflag = v`. -/
@[inline] def set_c_iflag (t : Termios) (v : UInt32) : Termios := setU32 t 0 v
/-- `t.c_oflag` — output modes. -/
@[inline] def c_oflag (t : Termios) : UInt32 := getU32 t 4
/-- `t.c_oflag = v`. -/
@[inline] def set_c_oflag (t : Termios) (v : UInt32) : Termios := setU32 t 4 v
/-- `t.c_cflag` — control modes. -/
@[inline] def c_cflag (t : Termios) : UInt32 := getU32 t 8
/-- `t.c_cflag = v`. -/
@[inline] def set_c_cflag (t : Termios) (v : UInt32) : Termios := setU32 t 8 v
/-- `t.c_lflag` — local modes. -/
@[inline] def c_lflag (t : Termios) : UInt32 := getU32 t 12
/-- `t.c_lflag = v`. -/
@[inline] def set_c_lflag (t : Termios) (v : UInt32) : Termios := setU32 t 12 v
/-- `t.c_cc[i]` — control character `i` (`VINTR`, `VERASE`, …). -/
@[inline] def c_cc (t : Termios) (i : Nat) : UInt8 := cget t (17 + i)
/-- `t.c_cc[i] = v` (`cc_t` is `unsigned char`: the caller truncates, e.g.
`vdis.toUInt8`). -/
@[inline] def set_c_cc (t : Termios) (i : Nat) (v : UInt8) : Termios := t.set! (17 + i) v

end Termios

/-! #### termios flag bits (`tcflag_t`, `UInt32`)

Used by the reference: `ICRNL`, `IUCLC` (`c_iflag`); `ONLCR`, `TABDLY`, `TAB3`
(`c_oflag`); `ECHO`, `ICANON` (`c_lflag`).  The others are listed for
completeness of the usual set and are not referenced by the compiled source. -/

/-- `<termios.h>` `c_iflag`: ignore CR on input (not used by the reference). -/
def IGNCR : UInt32 := 0o200
/-- `<termios.h>` `c_iflag`: map NL to CR on input (not used by the reference). -/
def INLCR : UInt32 := 0o100
/-- `<termios.h>` `c_iflag`: map CR to NL on input (cleared by `ostart`,
ex_put.c:1222). -/
def ICRNL : UInt32 := 0o400
/-- `<termios.h>` `c_iflag`: map upper case to lower case on input
(`UPPERCASE`, ex_tty.c:110). -/
def IUCLC : UInt32 := 0o1000
/-- `<termios.h>` `c_iflag`: output flow control (not used by the reference). -/
def IXON : UInt32 := 0o2000
/-- `<termios.h>` `c_iflag`: input flow control (not used by the reference). -/
def IXOFF : UInt32 := 0o10000
/-- `<termios.h>` `c_oflag`: output processing (not used by the reference). -/
def OPOST : UInt32 := 0o1
/-- `<termios.h>` `c_oflag`: map NL to CR-NL on output (`NONL`, `pfast`,
`pstart`, `ostart`). -/
def ONLCR : UInt32 := 0o4
/-- `<termios.h>` `c_oflag`: tab delay mask (`GT`, ex_tty.c:113). -/
def TABDLY : UInt32 := 0o14000
/-- `<termios.h>` `c_oflag`: expand tabs to spaces (the compiled branch of
ex_put.c:1120,1226 and ex_tty.c:113 uses `TAB3`). -/
def TAB3 : UInt32 := 0o14000
/-- `<termios.h>` `c_oflag`: same value as `TAB3` (the `#elif` alternative,
not compiled). -/
def XTABS : UInt32 := 0o14000
/-- `<termios.h>` `c_lflag`: enable signals (not used by the reference). -/
def ISIG : UInt32 := 0o1
/-- `<termios.h>` `c_lflag`: canonical input (`ostart`, `setty`, exrecover.c:348). -/
def ICANON : UInt32 := 0o2
/-- `<termios.h>` `c_lflag`: echo input characters (`pstart`, `ostart`). -/
def ECHO : UInt32 := 0o10
/-- `<termios.h>` `c_lflag`: implementation-defined input processing (not
used by the reference). -/
def IEXTEN : UInt32 := 0o100000

/-! #### `c_cc` indices

Used by the reference: `VINTR` (ex_tty.c:127), `VSUSP` (ex_tty.c:219),
`VERASE`, `VKILL` (ex_vops2.c:672-764), `VMIN`, `VTIME` (ex_put.c:1231) and,
in `ttcharoff` (ex_put.c:1170-1203), `VQUIT`, `VSUSP`, `VREPRINT`, `VWERASE`,
`VLNEXT`, `VSTART`, `VSTOP`.  `ttcharoff` also names `VDSUSP`, `VDISCRD` and
`VSTATUS`, none of which exists on Linux (glibc spells the discard character
`VDISCARD`), so those assignments are not compiled. -/

/-- `<termios.h>` `c_cc` index of the interrupt character. -/
def VINTR : Nat := 0
/-- `<termios.h>` `c_cc` index of the quit character. -/
def VQUIT : Nat := 1
/-- `<termios.h>` `c_cc` index of the erase character. -/
def VERASE : Nat := 2
/-- `<termios.h>` `c_cc` index of the kill character. -/
def VKILL : Nat := 3
/-- `<termios.h>` `c_cc` index of the end-of-file character (not used by the
reference). -/
def VEOF : Nat := 4
/-- `<termios.h>` `c_cc` index of the non-canonical read timeout. -/
def VTIME : Nat := 5
/-- `<termios.h>` `c_cc` index of the non-canonical minimum read count. -/
def VMIN : Nat := 6
/-- `<termios.h>` `c_cc` index of the start (XON) character. -/
def VSTART : Nat := 8
/-- `<termios.h>` `c_cc` index of the stop (XOFF) character. -/
def VSTOP : Nat := 9
/-- `<termios.h>` `c_cc` index of the suspend character. -/
def VSUSP : Nat := 10
/-- `<termios.h>` `c_cc` index of the end-of-line character (not used by the
reference). -/
def VEOL : Nat := 11
/-- `<termios.h>` `c_cc` index of the reprint character. -/
def VREPRINT : Nat := 12
/-- `<termios.h>` `c_cc` index of the discard character (the reference tests
for `VDISCRD`, which glibc does not define: not used). -/
def VDISCARD : Nat := 13
/-- `<termios.h>` `c_cc` index of the word-erase character. -/
def VWERASE : Nat := 14
/-- `<termios.h>` `c_cc` index of the literal-next character. -/
def VLNEXT : Nat := 15

/-- `<termios.h>` `TCSADRAIN` — the `when` argument of `sTTY`'s `tcsetattr`
(ex_put.c:1097). -/
def TCSADRAIN : UInt32 := 1

/-! #### Baud codes (`speed_t` values compared with `ospeed`) -/

/-- `<termios.h>` `B0` — hang up; `ospeed` when `tcgetattr` fails. -/
def B0 : Int := 0
/-- `<termios.h>` `B50` -/
def B50 : Int := 1
/-- `<termios.h>` `B75` -/
def B75 : Int := 2
/-- `<termios.h>` `B110` -/
def B110 : Int := 3
/-- `<termios.h>` `B134` -/
def B134 : Int := 4
/-- `<termios.h>` `B150` -/
def B150 : Int := 5
/-- `<termios.h>` `B200` -/
def B200 : Int := 6
/-- `<termios.h>` `B300` (ex_voper.c:358,686) -/
def B300 : Int := 7
/-- `<termios.h>` `B600` -/
def B600 : Int := 8
/-- `<termios.h>` `B1200` (ex_tty.c:106,258,305, ex_set.c:127, ex_vwind.c:466) -/
def B1200 : Int := 9
/-- `<termios.h>` `B1800` -/
def B1800 : Int := 10
/-- `<termios.h>` `B2400` (ex_tty.c:307, ex_set.c:135) -/
def B2400 : Int := 11
/-- `<termios.h>` `B4800` -/
def B4800 : Int := 12
/-- `<termios.h>` `B9600` -/
def B9600 : Int := 13
/-- `<termios.h>` `B19200` -/
def B19200 : Int := 14
/-- `<termios.h>` `B38400` -/
def B38400 : Int := 15
/-- `<termios.h>` `B57600` -/
def B57600 : Int := 0o10001
/-- `<termios.h>` `B115200` -/
def B115200 : Int := 0o10002
/-- `<termios.h>` `B230400` -/
def B230400 : Int := 0o10003

/-! ### String valued capabilities (ex_tty.h:112-162)

Nullable C strings: `none` is the null pointer (capability absent).  The
marker `P` means the string may carry padding information, `P*` padding
proportional to the number of affected lines, `G` that it is a `tgoto`
format.  `zap()` (ex_tty.c:324) fills them from `Sys.tgetstr`. -/

/-- ex_tty.h:112 `AL` — P* Add new blank line. -/
initialize AL : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:113 `AL_PARM` — P* Add n new blank lines. -/
initialize AL_PARM : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:114 `BC` — Back cursor (defined by the terminal library in the reference). -/
initialize BC : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:115 `BT` — P  Back tab. -/
initialize BT : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:116 `CD` — P* Clear to end of display. -/
initialize CD : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:117 `CE` — P  Clear to end of line. -/
initialize CE : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:118 `CL` — P* Clear screen. -/
initialize CL : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:119 `CM` — PG Cursor motion. -/
initialize CM : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:120 `xCS` — PG Change scrolling region (vt100). -/
initialize xCS : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:121 `xCR` — P  Carriage return. -/
initialize xCR : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:122 `DC` — P* Delete character. -/
initialize DC : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:123 `DL` — P* Delete line sequence. -/
initialize DL : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:124 `DL_PARM` — P* Delete n lines. -/
initialize DL_PARM : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:125 `DM` — Delete mode (enter). -/
initialize DM : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:126 `DO` — Down line sequence. -/
initialize DO : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:127 `DOWN_PARM` — Down n lines. -/
initialize DOWN_PARM : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:128 `ED` — End delete mode. -/
initialize ED : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:129 `EI` — End insert mode. -/
initialize EI : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:130 `F0` — String sent by function key 0. -/
initialize F0 : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:130 `F1` — String sent by function key 1. -/
initialize F1 : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:130 `F2` — String sent by function key 2. -/
initialize F2 : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:130 `F3` — String sent by function key 3. -/
initialize F3 : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:130 `F4` — String sent by function key 4. -/
initialize F4 : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:130 `F5` — String sent by function key 5. -/
initialize F5 : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:130 `F6` — String sent by function key 6. -/
initialize F6 : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:130 `F7` — String sent by function key 7. -/
initialize F7 : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:130 `F8` — String sent by function key 8. -/
initialize F8 : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:130 `F9` — String sent by function key 9. -/
initialize F9 : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:132 `HO` — Home cursor. -/
initialize HO : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:133 `IC` — P  Insert character. -/
initialize IC : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:134 `IM` — Insert mode (give as ':im=:' if 'ic'. -/
initialize IM : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:135 `IP` — P* Insert pad after char ins'd using IM+IE. -/
initialize IP : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:136 `KD` — Keypad down arrow. -/
initialize KD : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:137 `KE` — Keypad don't xmit. -/
initialize KE : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:138 `KH` — Keypad home key. -/
initialize KH : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:139 `KL` — Keypad left arrow. -/
initialize KL : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:140 `KR` — Keypad right arrow. -/
initialize KR : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:141 `KS` — Keypad start xmitting. -/
initialize KS : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:142 `KU` — Keypad up arrow. -/
initialize KU : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:143 `LEFT_PARM` — Left n chars. -/
initialize LEFT_PARM : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:144 `LL` — Quick to last line, column 0. -/
initialize LL : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:145 `ND` — Non-destructive space. -/
initialize ND : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:146 `RIGHT_PARM` — Right n spaces. -/
initialize RIGHT_PARM : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:147 `xNL` — Line feed (new line). -/
initialize xNL : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:149 `RC` — Restore cursor from last SC. -/
initialize RC : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:150 `SC` — Save cursor. -/
initialize SC : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:151 `SE` — Standout end (may leave space). -/
initialize SE : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:152 `SF` — P  Scroll forwards. -/
initialize SF : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:153 `SO` — Stand out begin (may leave space). -/
initialize SO : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:154 `SR` — P  Scroll backwards. -/
initialize SR : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:155 `TA` — P  Tab (other than ^I or with padding). -/
initialize TA : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:156 `TE` — Terminal end sequence. -/
initialize TE : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:157 `TI` — Terminal initial sequence. -/
initialize TI : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:158 `UP` — Upline (defined by the terminal library in the reference). -/
initialize UP : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:159 `UP_PARM` — Up n lines. -/
initialize UP_PARM : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:160 `VB` — Visible bell. -/
initialize VB : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:161 `VE` — Visual end sequence. -/
initialize VE : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.h:162 `VS` — Visual start sequence. -/
initialize VS : Cell (Option ByteArray) ← Cell.new none

/-! ### Boolean capabilities and tty mode flags (ex_tty.h:163-192)

All strictly 0/1 in the reference (`zap()` stores `tgetflag` results), hence
`Bool`. -/

/-- ex_tty.h:163 `AM` — Automatic margins. -/
initialize AM : Cell Bool ← Cell.new false

/-- ex_tty.h:164 `BS` — Backspace works. -/
initialize BS : Cell Bool ← Cell.new false

/-- ex_tty.h:165 `CA` — Cursor addressible (computed by `setterm` from `CM`). -/
initialize CA : Cell Bool ← Cell.new false

/-- ex_tty.h:166 `DA` — Display may be retained above. -/
initialize DA : Cell Bool ← Cell.new false

/-- ex_tty.h:167 `DB` — Display may be retained below. -/
initialize DB : Cell Bool ← Cell.new false

/-- ex_tty.h:168 `EO` — Can erase overstrikes with ' '. -/
initialize EO : Cell Bool ← Cell.new false

/-- ex_tty.h:169 `GT` — Gtty indicates tabs (computed by `gettmode`). -/
initialize GT : Cell Bool ← Cell.new false

/-- ex_tty.h:170 `HC` — Hard copy terminal. -/
initialize HC : Cell Bool ← Cell.new false

/-- ex_tty.h:172 `xHZ` — Hazeltine ~ braindamage. -/
initialize xHZ : Cell Bool ← Cell.new false

/-- ex_tty.h:174 `IN` — Insert-null blessing.  Strictly 0/1 (a `tgetflag` result) but also used as a number in column arithmetic (ex_vwind.c:477, ex_vput.c:852,873): convert with `if … then 1 else 0` there. -/
initialize IN : Cell Bool ← Cell.new false

/-- ex_tty.h:175 `MI` — can move in insert mode. -/
initialize MI : Cell Bool ← Cell.new false

/-- ex_tty.h:176 `NC` — No Cr - \r snds \r\n then eats \n (dm2500). -/
initialize NC : Cell Bool ← Cell.new false

/-- ex_tty.h:177 `NS` — No scroll - linefeed at bottom won't scroll. -/
initialize NS : Cell Bool ← Cell.new false

/-- ex_tty.h:178 `OS` — Overstrike works. -/
initialize OS : Cell Bool ← Cell.new false

/-- ex_tty.h:179 `UL` — Underlining works even though !os. -/
initialize UL : Cell Bool ← Cell.new false

/-- ex_tty.h:180 `XB` — Beehive (no escape key, simulate with f1). -/
initialize XB : Cell Bool ← Cell.new false

/-- ex_tty.h:181 `XN` — A newline gets eaten after wrap (concept). -/
initialize XN : Cell Bool ← Cell.new false

/-- ex_tty.h:182 `XT` — Tabs are destructive. -/
initialize XT : Cell Bool ← Cell.new false

/-- ex_tty.h:183 `XX` — Tektronix 4025 insert line. -/
initialize XX : Cell Bool ← Cell.new false

/-- ex_tty.h:190 `NONL` — Terminal can't hack linefeeds doing a CR (from the tty modes). -/
initialize NONL : Cell Bool ← Cell.new false

/-- ex_tty.h:192 `UPPERCASE` — Ick! (upper case only terminal, from the tty modes: `IUCLC`). -/
initialize UPPERCASE : Cell Bool ← Cell.new false

/-- ex_tty.h:148 `PC` — pad character (defined by the terminal library in
the reference; `setterm` sets it from the "pc" capability, ex_tty.c:249).
Pass it to `Sys.tputs`. -/
initialize PC : Cell UInt8 ← Cell.new 0

/-! ### Screen size and cursor tracking (ex_tty.h:194-205) -/

/-- ex_tty.h:194 `TLINES` (ex_data.c:121, initial value 24) — number of lines
on screen. -/
initialize TLINES : Cell Int ← Cell.new 24

/-- ex_tty.h:195 `TCOLUMNS` (ex_data.c:120, initial value 80) — number of
columns on screen. -/
initialize TCOLUMNS : Cell Int ← Cell.new 80

/-- ex_tty.h:196 `OCOLUMNS` — save `TCOLUMNS` for a hack in open mode. -/
initialize OCOLUMNS : Cell Int ← Cell.new 0

/-- `struct winsize` of `<sys/ioctl.h>`, restricted to the two fields the
reference reads (`Sys.winsizeRaw` returns exactly these). -/
structure Winsize where
  /-- rows, in characters -/
  ws_row : Int := 0
  /-- columns, in characters -/
  ws_col : Int := 0
  deriving Inhabited, BEq, Repr

/-- ex_tty.h:198 `winsz` — save window size for stopping comparisons
(`setsize` ex_tty.c:285,296; compared after a suspend, ex_subr.c:1133). -/
initialize winsz : Cell Winsize ← Cell.new {}

/-- ex_tty.h:201 `outcol` — where the cursor is (column; may be `UKCOL`). -/
initialize outcol : Cell Int ← Cell.new 0

/-- ex_tty.h:202 `outline` — where the cursor is (line; may be `UKCOL`). -/
initialize outline : Cell Int ← Cell.new 0

/-- ex_tty.h:204 `destcol` — where the cursor should be (column). -/
initialize destcol : Cell Int ← Cell.new 0

/-- ex_tty.h:205 `destline` — where the cursor should be (line). -/
initialize destline : Cell Int ← Cell.new 0

/-! ### Tty modes (ex_tty.h:207-210) -/

/-- ex_tty.h:207 `tty` — use this one structure to change modes. -/
initialize tty : Cell Termios ← Cell.new Termios.blank

/-- ex_tty.h:209 `normf` — restore tty flags to this (someday). -/
initialize normf : Cell Termios ← Cell.new Termios.blank

/-- ex_tty.h:210 `normtty` — have to restore normal mode from `normf`.
`Int`: a nesting counter (`normtty++` ex_put.c:1116,1219, `normtty--`
ex_put.c:1308, `normtty > 0`). -/
initialize normtty : Cell Int ← Cell.new 0

/-! ### Costs (ex_tty.h:212-217) -/

/-- ex_tty.h:212 `costCM` — # chars to output a typical CM, with padding etc. -/
initialize costCM : Cell Int ← Cell.new 0
/-- ex_tty.h:213 `costSR` — likewise for scroll reverse. -/
initialize costSR : Cell Int ← Cell.new 0
/-- ex_tty.h:214 `costAL` — likewise for insert line. -/
initialize costAL : Cell Int ← Cell.new 0
/-- ex_tty.h:215 `costDP` — likewise for DOWN_PARM. -/
initialize costDP : Cell Int ← Cell.new 0
/-- ex_tty.h:216 `costLP` — likewise for LEFT_PARM. -/
initialize costLP : Cell Int ← Cell.new 0
/-- ex_tty.h:217 `costRP` — likewise for RIGHT_PARM. -/
initialize costRP : Cell Int ← Cell.new 0

/-! ### Macro tables (ex_tty.h:219-244) -/

/-- ex_tty.h:220 `MAXNOMACS` — max number of macros of each kind. -/
def MAXNOMACS : Nat := 128

/-- ex_tty.h:221 `MAXCHARMACS` — max # of chars total in macros. -/
def MAXCHARMACS : Nat := 2048

/-- ex_tty.h:226 `struct maps` — one macro definition.  The strings are held
by value (C: pointers into `mapspace`/`imapspace`); a null pointer is `none`.
A slot is in use iff `mapto` is set; an unmapped slot keeps `mapto` but has
`cap = none` (ex_cmdsub.c:1386). -/
structure MapEnt where
  /-- pressing button that sends this.. -/
  cap : Option ByteArray := none
  /-- same as int: the wide characters of `cap` (`intmac`, ex_cmdsub.c:1306),
  *without* the terminating 0 the C array carries -/
  icap : Option (Array Int) := none
  /-- .. maps to this string -/
  mapto : Option ByteArray := none
  /-- legible description of key -/
  descr : Option ByteArray := none
  /-- did this mapping already (avoid recursion); strictly 0/1
  (ex_vops2.c:878-880, ex_vget.c:265) -/
  hadthis : Bool := false
  deriving Inhabited

/-- ex_tty.h:233 `arrows` — macro defs - 1st 5 built in.  Always
`MAXNOMACS` entries; the reference's scans `for (slot = 0; mp[slot].mapto;
slot++)` can reach index `MAXNOMACS` when the table is full (reading the
first entry of the following table in C) — read with `getD i default`/`[i]!`
semantics decided by the owner of `addmac1`. -/
initialize arrows : Cell (Array MapEnt) ← Cell.new (Array.replicate MAXNOMACS {})

/-- ex_tty.h:234 `immacs` — for while in insert mode.  Always `MAXNOMACS`
entries. -/
initialize immacs : Cell (Array MapEnt) ← Cell.new (Array.replicate MAXNOMACS {})

/-- ex_tty.h:235 `abbrevs` — for word abbreviations.  Always `MAXNOMACS`
entries. -/
initialize abbrevs : Cell (Array MapEnt) ← Cell.new (Array.replicate MAXNOMACS {})

/-- ex_tty.h:236 `ldisc` — line discipline for ucb tty driver (0, or 2 =
NTTYDISC when job control is usable, ex_tty.c:218). -/
initialize ldisc : Cell Int ← Cell.new 0

/-! ### The macro tables as one static region (UB-CMDSUB-5, BUF-abbrevs)

The only model of what lies behind a full macro table; every walker of the
tables uses `mapsGet`/`mapsModify` with the index of the table it starts in.
D-008 third note: the neighbours are fixed by the frozen binary and what is
read or stored there is session data, so it is modelled, not excluded.

Frozen layout (`nm -n oracle/build/ex`): `arrows` 0x47b80, `immacs` 0x48f80,
`abbrevs` 0x4a380 (`MAXNOMACS` 40-byte `struct maps` each: `cap` +0, `icap`
+8, `mapto` +16, `descr` +24, `hadthis` +32), `ldisc` 0x4b780 (`int`), zero
padding, `mapspace` 0x4b7a0.  The reference's walkers
(`for (i = 0; mp[i].mapto; i++)`) have no `MAXNOMACS` bound, so with a full
table they run on into the next one:
* `addmac1` (ex_cmdsub.c:1374) and the listing (ex_cmdsub.c:1233), from any
  of the three tables; `map` (ex_vget.c:634), from `arrows` or `immacs`:
  index `MAXNOMACS * k + j` past the start is entry `j` of the k-th next table;
* the abbreviation lookup (ex_vops2.c:877) and `getbr`'s `hadthis` reset
  (ex_vget.c:264) start in `abbrevs`.
The entry behind `abbrevs` (`abbrevs[MAXNOMACS]`) is `cap` = the 8 bytes at
`ldisc` (the `int` and 4 bytes of padding), `icap`, `mapto`, `descr` =
padding (`mapto` is always NULL, so every walk stops on it), `hadthis` =
`mapspace[0..3]` (never reached: read only for entries with `mapto` set).
Its `cap` is non-null iff `ldisc != 0`; only `addmac1`'s unmap branch reads it
(ex_cmdsub.c:1385: `if (mp[slot].cap)`, nullness only — represented here as
`some ""`) and stores `cap = descr = NULL` there, i.e. `ldisc = 0` (the
padding stays 0).  The definition branch cannot store there: its slot is
`>= MAXNOMACS` and "Too many macros" comes first (ex_cmdsub.c:1398).  `ldisc`
is read by `:stop`/`:suspend` (ex_cmds.c:687) and visual `^Z`
(ex_vmain.c:978), and set to 2 again by `setterm` (ex_tty.c:216-218).
With the 2048 bytes of `mapspace` at most two tables can be full (an entry
takes >= 6 bytes), so `:unmap` from `arrows` cannot reach `ldisc`, `map` from
`arrows` can reach `abbrevs`. -/

/-- The tables from start index `k` (0 `arrows`, 1 `immacs`, 2 `abbrevs`) on,
in memory order. -/
private def mapsFrom (k : Nat) : List (Cell (Array MapEnt)) :=
  [arrows, immacs, abbrevs].drop k

/-- `mp[i]` (read), `mp` the table with start index `k` (see above). -/
def mapsGet (k i : Nat) : ViM MapEnt := do
  let mut i := i
  for r in mapsFrom k do
    if i < MAXNOMACS then
      return (← r.get).getD i {}
    i := i - MAXNOMACS
  if i == 0 then
    -- abbrevs[MAXNOMACS]: cap aliases ldisc, the rest is padding
    return { cap := if (← ldisc.get) != 0 then some ByteArray.empty else none }
  return {}  -- never reached: every walk stops at abbrevs[MAXNOMACS]

/-- `mp[i]` (update), `mp` the table with start index `k`.  On the entry
behind `abbrevs` only a cleared `cap` is observable: `ldisc = 0`. -/
def mapsModify (k i : Nat) (f : MapEnt → MapEnt) : ViM Unit := do
  let mut i := i
  for r in mapsFrom k do
    if i < MAXNOMACS then
      let j := i
      r.modify fun a => a.modify j f
      return
    i := i - MAXNOMACS
  if i == 0 then
    let e ← mapsGet 3 0
    if (f e).cap.isNone then
      ldisc.set 0

/-- ex_tty.h:239 `msnext` — next free location in `mapspace`, as the number
of bytes used so far (`msnext - mapspace`; the C null pointer of the "first
time" test is the same state as 0).  `addmac1` adds `strlen + 1` for every
string it stores and raises "Too much macro text" when
`msnext + strlen(dest) + strlen(src) + strlen(dname) + 3 > MAXCHARMACS`
(ex_cmdsub.c:1405); space is never reclaimed. -/
initialize msnext : Cell Nat ← Cell.new 0

/-- ex_tty.h:240 `imsnext` — next free location in `imapspace`, as the number
of `int`s used so far (`intmac` stores the characters of `src` plus a
terminating 0; cannot overflow before `msnext` does). -/
initialize imsnext : Cell Nat ← Cell.new 0

/-- ex_tty.h:241 `maphopcnt` — check for infinite mapping loops. -/
initialize maphopcnt : Cell Int ← Cell.new 0

/-- ex_tty.h:242 `anyabbrs` — true if abbr or unabbr has been done. -/
initialize anyabbrs : Cell Bool ← Cell.new false

/-- ex_tty.h:243 `ttynbuf` — result of ttyname().  Capacity 255.  The
reference also uses the first byte as a state: 0 = not yet looked up, 1 =
`ttyname` failed (ex_put.c:1252), otherwise a path. -/
initialize ttynbuf : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex_tty.h:244 `ttymesg` — original mode of users tty (`st_mode & 0777`). -/
initialize ttymesg : Cell Int ← Cell.new 0

end Vi
