/-
`retest` — differential-test driver for `Vi.Regex` (the Lean counterpart of
`tests/regex/driver.c`; same input language, same canonical output).

  P <cflags-hex> <pattern-hex|->                  -> "C <err> <nsub>"
  X <eflags> <nmatch> <start> <subject-hex|->     -> "N" | "M so eo ..." | "E <code>" | "S"

Options:
  --uninit-null     never-written NFA stack frames read as null pointers
                    (default: non-null garbage); see CODE.Vi.Core.Regex.Nfa
  --ub-out=FILE     write the 1-based input line numbers of the X lines
                    during which the reference would have consulted
                    uninitialised memory
  --posix           use the built-in pure `Env.posix` instead of the process
                    locale (must agree with LC_ALL=C)
-/
import CODE.Vi.Core.Regex

open Vi Vi.Regex

@[inline] def hexVal (c : UInt8) : Nat :=
  if 48 ≤ c && c ≤ 57 then (c - 48).toNat
  else if 97 ≤ c && c ≤ 102 then (c - 87).toNat
  else if 65 ≤ c && c ≤ 70 then (c - 55).toNat
  else 255

/-- Skip blanks at `i`. -/
def skipSp (b : ByteArray) (i : Nat) : Nat := Id.run do
  let mut i := i
  while i < b.size && b[i]! == 32 do
    i := i + 1
  return i

/-- Decode a hex token (or `-`) starting at `i`. -/
def unhex (b : ByteArray) (i : Nat) : ByteArray × Nat := Id.run do
  let mut i := skipSp b i
  let mut out := ByteArray.empty
  if i < b.size && b[i]! == 45 then
    return (out, i + 1)
  while i + 1 < b.size && hexVal b[i]! < 16 && hexVal b[i + 1]! < 16 do
    out := out.push (hexVal b[i]! * 16 + hexVal b[i + 1]!).toUInt8
    i := i + 2
  return (out, i)

/-- Parse an unsigned number in the given base at `i`. -/
def number (b : ByteArray) (i : Nat) (base : Nat) : Nat × Nat := Id.run do
  let mut i := skipSp b i
  let mut n := 0
  while i < b.size && hexVal b[i]! < base do
    n := n * base + hexVal b[i]!
    i := i + 1
  return (n, i)

def main (args : List String) : IO UInt32 := do
  let mb ← Sys.setlocaleCtype
  let loc : Sys.Locale := { mbCurMax := mb.toNatClampNeg }
  let env := if args.contains "--posix" then Env.posix else Env.ofLocale loc
  let uninitNull := args.contains "--uninit-null"
  let ubPath := args.findSome? fun a =>
    if a.startsWith "--ub-out=" then some (a.drop 9).toString else none
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut re : Option Regex := none
  let mut out := ByteArray.empty
  let mut lineNo := 0
  let mut ubLines : Array Nat := #[]
  repeat
    let line ← stdin.getLine
    if line.isEmpty then
      break
    lineNo := lineNo + 1
    let b := line.toUTF8
    if b.size == 0 then
      continue
    let c := b[0]!
    if c == 80 then  -- 'P'
      let (cflags, i) := number b 1 16
      let (pat, _) := unhex b i
      match compile env pat cflags with
      | .ok r =>
        re := some { r with uninitNull := uninitNull }
        out := out ++ s!"C 0 {r.nsub}\n".toUTF8
      | .error e =>
        re := none
        out := out ++ s!"C {e} 0\n".toUTF8
    else if c == 88 then  -- 'X'
      let (eflags, i) := number b 1 10
      let (nmatch, i) := number b i 10
      let (start, i) := number b i 10
      let (subj, _) := unhex b i
      match re with
      | none => out := out ++ "S\n".toUTF8
      | some r =>
        re := none
        let r := { r with undefinedSeen := false }
        let (res, r') := regexec r subj start nmatch eflags
        if r'.undefinedSeen then
          ubLines := ubLines.push lineNo
        re := some r'
        match res with
        | .noMatch => out := out ++ "N\n".toUTF8
        | .error e => out := out ++ s!"E {e}\n".toUTF8
        | .interrupted => out := out ++ "I\n".toUTF8  -- not reachable: no interrupt probe
        | .matched m =>
          let mut s := "M"
          for x in m do
            match x with
            | none => s := s ++ " -1 -1"
            | some (so, eo) => s := s ++ s!" {so} {eo}"
          out := out ++ (s ++ "\n").toUTF8
    else if c == 35 || c == 10 then
      continue
    else
      out := out ++ "?\n".toUTF8
    if out.size > 65536 then
      stdout.write out
      out := ByteArray.empty
  stdout.write out
  stdout.flush
  match ubPath with
  | some p => IO.FS.writeFile p (String.intercalate "\n" (ubLines.toList.map toString) ++ "\n")
  | none => pure ()
  return 0
