/-
Option indices of `ex_vars.h`, exactly as `makeoptions` generated them for the
frozen build (`oracle/build/ex_vars.h`): the index of each option in the
`options` table of `ex_data.c` (see `Vi.G.Ex`).

Omitted: nothing.
-/
import CODE.Vi.Basic

namespace Vi

/-- ex_vars.h:2 `AUTOINDENT` -/
def AUTOINDENT : Nat := 0
/-- ex_vars.h:3 `AUTOPRINT` -/
def AUTOPRINT : Nat := 1
/-- ex_vars.h:4 `AUTOWRITE` -/
def AUTOWRITE : Nat := 2
/-- ex_vars.h:5 `BEAUTIFY` -/
def BEAUTIFY : Nat := 3
/-- ex_vars.h:6 `DIRECTORY` -/
def DIRECTORY : Nat := 4
/-- ex_vars.h:7 `EDCOMPATIBLE` -/
def EDCOMPATIBLE : Nat := 5
/-- ex_vars.h:8 `ERRORBELLS` -/
def ERRORBELLS : Nat := 6
/-- ex_vars.h:9 `EXRC` -/
def EXRC : Nat := 7
/-- ex_vars.h:10 `FLASH` -/
def FLASH : Nat := 8
/-- ex_vars.h:11 `HARDTABS` -/
def HARDTABS : Nat := 9
/-- ex_vars.h:12 `IGNORECASE` -/
def IGNORECASE : Nat := 10
/-- ex_vars.h:13 `LISP` -/
def LISP : Nat := 11
/-- ex_vars.h:14 `LIST` -/
def LIST : Nat := 12
/-- ex_vars.h:15 `MAGIC` -/
def MAGIC : Nat := 13
/-- ex_vars.h:16 `MESG` -/
def MESG : Nat := 14
/-- ex_vars.h:17 `MODELINES` -/
def MODELINES : Nat := 15
/-- ex_vars.h:18 `NUMBER` -/
def NUMBER : Nat := 16
/-- ex_vars.h:19 `OPEN` -/
def OPEN : Nat := 17
/-- ex_vars.h:20 `OPTIMIZE` -/
def OPTIMIZE : Nat := 18
/-- ex_vars.h:21 `PARAGRAPHS` -/
def PARAGRAPHS : Nat := 19
/-- ex_vars.h:22 `PROMPT` -/
def PROMPT : Nat := 20
/-- ex_vars.h:23 `READONLY` -/
def READONLY : Nat := 21
/-- ex_vars.h:24 `REDRAW` -/
def REDRAW : Nat := 22
/-- ex_vars.h:25 `REMAP` -/
def REMAP : Nat := 23
/-- ex_vars.h:26 `REPORT` -/
def REPORT : Nat := 24
/-- ex_vars.h:27 `SCROLL` -/
def SCROLL : Nat := 25
/-- ex_vars.h:28 `SECTIONS` -/
def SECTIONS : Nat := 26
/-- ex_vars.h:29 `SHELL` -/
def SHELL : Nat := 27
/-- ex_vars.h:30 `SHIFTWIDTH` -/
def SHIFTWIDTH : Nat := 28
/-- ex_vars.h:31 `SHOWMATCH` -/
def SHOWMATCH : Nat := 29
/-- ex_vars.h:32 `SHOWMODE` -/
def SHOWMODE : Nat := 30
/-- ex_vars.h:33 `SLOWOPEN` -/
def SLOWOPEN : Nat := 31
/-- ex_vars.h:34 `SOURCEANY` -/
def SOURCEANY : Nat := 32
/-- ex_vars.h:35 `TABSTOP` -/
def TABSTOP : Nat := 33
/-- ex_vars.h:36 `TAGLENGTH` -/
def TAGLENGTH : Nat := 34
/-- ex_vars.h:37 `TAGS` -/
def TAGS : Nat := 35
/-- ex_vars.h:38 `TERM` -/
def TERM : Nat := 36
/-- ex_vars.h:39 `TERSE` -/
def TERSE : Nat := 37
/-- ex_vars.h:40 `TIMEOUT` -/
def TIMEOUT : Nat := 38
/-- ex_vars.h:41 `TTYTYPE` -/
def TTYTYPE : Nat := 39
/-- ex_vars.h:42 `WARN` -/
def WARN : Nat := 40
/-- ex_vars.h:43 `WINDOW` -/
def WINDOW : Nat := 41
/-- ex_vars.h:44 `WRAPSCAN` -/
def WRAPSCAN : Nat := 42
/-- ex_vars.h:45 `WRAPMARGIN` -/
def WRAPMARGIN : Nat := 43
/-- ex_vars.h:46 `WRITEANY` -/
def WRITEANY : Nat := 44

/-- ex_vars.h:48 `NOPTS` — number of options. -/
def NOPTS : Nat := 45

end Vi
