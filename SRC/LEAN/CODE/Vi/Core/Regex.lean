/-
# `Vi.Regex` — the regular expression engine of the editor, in Lean

A re-implementation of the observable behaviour of the reference's bundled
UXRE library (`libuxre`: `regcomp`, `regexec`, `regerror`) *as ex uses it*.
Nothing here calls C regex code; the C library is only the test oracle
(`tests/regex`, `compat/regex-corpus`, `reports/M4-regex-corpus.md`).

## Modules

| module | ports |
| --- | --- |
| `CODE.Vi.Core.Regex.Defs` | `regex.h`/`re.h` constants, `regerror`, the locale environment `Env` |
| `CODE.Vi.Core.Regex.Bracket` | `bracket.c` (`[...]`) |
| `CODE.Vi.Core.Regex.Parse` | `regparse.c` (lexer, parser) |
| `CODE.Vi.Core.Regex.Dfa` | `regdfa.c` (`leftmost`) |
| `CODE.Vi.Core.Regex.Nfa` | `regnfa.c` |
| `CODE.Vi.Core.Regex` (this file) | `regcomp.c`, `regexec.c`, API |
| `PROOF.ViProofs.Lemmas.Regex` | properties of the API |

## Mapping from the C calls of `ex_re.c` to this API

* `regcomp(re.Expbuf, re.Patbuf, re.Flags)` (ex_re.c:937)
  ⟶ `compile env pattern cflags : Except Nat Regex`.  `pattern` is the C
  string (it ends at its first NUL byte, if any, or at its end); `cflags` is
  `exCflags` (`REG_ANGLES ||| REG_BKTESCAPE ||| REG_BADRANGE`), plus
  `REG_ICASE` for `ignorecase`.  The error value is the `REG_E*` code
  `regcomp` returns (`REG_EBRACK` → "Missing ]", otherwise the text of
  `regerror`, of which ex prints six characters).  `Regex.nsub` is
  `re_nsub`.
* `regexec(re.Expbuf, p, nsub + 1, bralist, eflags)` (ex_re.c:1274), with
  `p = linebuf` or `p = loc2` and `nsub` = `NBRA` (the expression is the
  substitute expression) or 0
  ⟶ `regexec re linebuf (p - linebuf) (nsub + 1) eflags : ExecResult × Regex`.
  The subject is the C string starting at offset `start` of the buffer; the
  library never looks at bytes before `p`.  Offsets in the result are
  offsets into the buffer (`p + rm_so` in C), so `loc1`, `loc2`,
  `braslist[c]`, `braelist[c]` are `m[0].1`, `m[0].2`, `m[c+1].1`,
  `m[c+1].2`.  `ExecResult.error` (only `REG_ESPACE` occurs) is the
  `default:` branch — "Re too complex".
* `execute(gf, addr)`'s two call shapes are wrapped as `Regex.execute`.
* `regfree` — nothing to do.  `regerror` ⟶ `regerror`.

**The `Regex` value returned by `regexec` must replace the one passed in**
(keep one cell per `regcomp` call, i.e. per `Re_ident`; `savere`/`resre`
copy the *pointer* in C).  It carries what the C object mutates during
`regexec`: the DFA state cache (purely a cache) and the NFA's stack-frame
pool, whose contents influence later matches on a small class of patterns
(see `CODE.Vi.Core.Regex.Nfa`).  `exec` is the simple pure form for callers that
do not need that fidelity.

`nmatch` selects the engine exactly as in C (regexec.c:43-55): with
`n = min nmatch (nsub + 1)` the DFA runs iff it was built and `n ≤ 1`.
The two engines differ observably (see below), so the caller must pass the
`nmatch` the C code passes.

## Which UXRE rule each feature follows

* **Syntax** (`regparse.c`): BRE; `^` is an anchor only as the first
  character, `$` only as the last; `*` is literal at the start, after `\(`,
  after an anchor/`\<`/`\>` and after another repetition; intervals
  `\{m\}`, `\{m,\}`, `\{m,n\}` (≤ 5100; in operand position `REG_BADRPT`);
  `\(\)`; `\1`-`\9` and the `\0…` forms (`\010` is group 10, `\0` + non-digit
  a literal `0`, `\00x` is `x0x`); `\<`/`\>` with `REG_ANGLES`; with
  `REG_ICASE` literals are lower-cased when read.
* **Brackets** (`bracket.c`): ranges on encoded values, reversed ranges are
  two singles (`REG_BADRANGE`), `\` quotes the next *byte*
  (`REG_BKTESCAPE`), classes through `wctype`, `[=x=]`/`[.x.]` single
  characters only; every inner error becomes `REG_ILLSEQ`; under `REG_ICASE`
  the wide-range upper bound is exclusive for the upper-case form.
* **Errors**: `REG_BADPAT` (unterminated `[[:`), `REG_EESCAPE`,
  `REG_ESUBREG`, `REG_EBRACK`, `REG_EMPTYSUBBKT`, `REG_NOPAT`, `REG_EPAREN`,
  `REG_EBRACE`, `REG_BADBR`, `REG_BADRPT`, `REG_ILLSEQ`.  The other codes
  cannot be produced with ex's flags.
* **DFA** (`regdfa.c:leftmost`, used for `nmatch ≤ 1` or no groups, unless
  the pattern forces the NFA): left-most longest, whole match only;
  `REG_ICASE` by `{p, toupper(p)}`; `.` and brackets never match an
  undecodable byte; `\{0,n\}` (n ≥ 2) accepts `n + 1` repetitions
  (regdfa.c's expansion).
* **NFA** (`regnfa.c`, otherwise): left-most start, longest, then the
  lexicographically largest `(so₁, eo₁, so₂, …)` over the paths the engine
  explores; entering group k unsets all higher groups; `REG_ICASE` by
  `c == p || tolower(c) == p`; the start filter compares the raw first
  character with the lower-cased literal; negated brackets match an
  undecodable byte; `\<` succeeds unconditionally at the first character
  without `REG_NOTBOL` and fails there with it; `\>` only tests the next
  character; loop records, the frame pool and its defects as in C.

## Not implemented (unreachable from ex), with the reason

* All `regcomp` flags other than `REG_ICASE`, `REG_ANGLES`, `REG_BKTESCAPE`,
  `REG_BADRANGE` (`compile` answers `REG_EUNSUPPORTED`): ex passes exactly
  `REG_ANGLES | REG_BKTESCAPE | REG_BADRANGE [| REG_ICASE]` (ex_re.c:929-933).
  This excludes ERE syntax, `REG_NEWLINE`, `REG_NOSUB`, `REG_ONESUB`, C
  escapes, `REG_AVOIDNULL` and so on.
* `REG_NOTEOL`, `REG_NONEMPTY` at `regexec`: ex passes 0 or `REG_NOTBOL`.
* Collation tables, multi-character collating elements, equivalence weights
  (`_collelem.c`, `_collmult.c`, the MCCE paths): the reference build stubs
  `libuxre_lc_collate` (`stubs.c`), so they are dead code in every locale.
* `regdfaexec_opt` and the any-match loop of `libuxre_regdfaexec`: only for
  `nmatch == 0`, which ex never passes (`regexec` here answers `nmatch = 0`
  with the existence of a match, which is what those loops compute).

## Limits

The library has no limits of its own besides `BRACE_MAX` (5100, reproduced);
it fails with `REG_ESPACE` when `malloc` fails.  Where the reference's
resource use is unbounded the Lean engine answers `REG_ESPACE` at a fixed
point instead (`ctxLimit`, loops that never terminate); see
`compat/discrepancies/regex-4.md`.
-/
import CODE.Vi.Core.Regex.Nfa

namespace Vi.Regex

/-- A compiled regular expression (`regex_t` and what hangs off it). -/
structure Regex where
  /-- `re_nsub` — the number of `\(`. -/
  nsub : Nat
  /-- The `regcomp` flags. -/
  cflags : Nat
  env : Env
  bkts : Array Bracket
  /-- `re_flags & REG_NFA`: the NFA engine was built. -/
  nfa : Option NfaProg
  /-- `re_flags & REG_DFA`: the DFA engine was built. -/
  dfa : Option DfaProg
  /-- State of the DFA (a cache). -/
  dfaCache : DfaCache
  /-- State of the NFA: the stack frames left by earlier `regexec` calls. -/
  pool : Pool := {}
  /-- How never-written stack frames behave (`nfaExec`); `false` in the editor. -/
  uninitNull : Bool := false
  /-- Set once an NFA run consulted a never-written stack frame: from then
  on the reference's behaviour depends on uninitialised memory. -/
  undefinedSeen : Bool := false
  deriving Inhabited

/-- Result of `regexec`. -/
inductive ExecResult where
  /-- `REG_NOMATCH`. -/
  | noMatch
  /-- 0: `m[i]` is `pmatch[i]` for `i < nmatch` — `some (so, eo)` as offsets
  into the subject buffer, `none` for `rm_so == -1`. -/
  | matched (m : Array (Option (Nat × Nat)))
  /-- Any other return value (`REG_ESPACE`). -/
  | error (code : Nat)
  /-- The interrupt probe stopped the NFA (no C counterpart: there the signal
  handler longjmps out of `regexec`). -/
  | interrupted
  deriving Inhabited

/-- regcomp.c:35 `regcomp`. -/
def compile (env : Env) (pattern : ByteArray) (cflags : Nat) : Except Nat Regex :=
  if cflags &&& supportedCflags != cflags then
    .error REG_EUNSUPPORTED
  else
    match regparse env pattern cflags with
    | .error e => .error e
    | .ok p =>
      /- Build the engine(s): if the pattern insists on an NFA, only the NFA;
         otherwise the DFA, and the NFA too if there are subexpressions. -/
      let nfa := if p.nsub != 0 || p.nfa then some (NfaProg.ofTree p.tree p.maxref) else none
      let dfa := if p.nfa then none else some (DfaProg.ofTree env (cflags &&& REG_ICASE != 0) p.tree)
      let cache := match dfa with
        | some d => DfaCache.init d
        | none => default
      .ok { nsub := p.nsub, cflags := cflags, env := env, bkts := p.bkts, nfa := nfa, dfa := dfa,
            dfaCache := cache }

/-- The reported offsets are sane: inside `[start, limit]`, ordered, and
every group lies inside the whole match. -/
def validMatch (m : Array (Option (Nat × Nat))) (start limit : Nat) : Bool :=
  match m[0]? with
  | none => true
  | some none => false
  | some (some (so0, eo0)) =>
    start ≤ so0 && so0 ≤ eo0 && eo0 ≤ limit &&
    m.all fun
      | none => true
      | some (so, eo) => so0 ≤ so && so ≤ eo && eo ≤ eo0

/-- Engine dispatch of regexec.c:36 (without the final sanity check).
`intr` is the NFA's interrupt probe (`NfaK.intr`). -/
def regexecCore (re : Regex) (subject : ByteArray) (start nmatch eflags : Nat)
    (intr : Nat → Bool := fun _ => false) : ExecResult × Regex :=
  let notbol := eflags &&& REG_NOTBOL != 0
  -- impose limits from compile flags
  let n := if nmatch > re.nsub + 1 then re.nsub + 1 else nmatch
  let fill (m : Array (Option (Nat × Nat))) : Array (Option (Nat × Nat)) :=
    -- Fill unused part of mp[].
    m ++ Array.replicate (nmatch - m.size) none
  match (if n ≤ 1 then re.dfa else none) with
  | some prog =>
    let cache := re.dfaCache
    let re := { re with dfaCache := default }
    let (r, cache) := dfaExec re.env re.bkts prog cache subject start notbol
    let re := { re with dfaCache := cache }
    match r with
    | none => (.noMatch, re)
    | some (so, eo) => (.matched (fill (if n == 0 then #[] else #[some (so, eo)])), re)
  | none =>
    match re.nfa with
    | none => (.error REG_ESPACE, re)  -- not reachable: one engine always exists
    | some prog =>
      let pool := re.pool
      let re := { re with pool := {} }
      let (r, pool, ub) :=
        nfaExec re.env re.bkts prog (re.cflags &&& REG_ICASE != 0) pool subject start n notbol
          re.uninitNull intr
      let re := { re with pool := pool, undefinedSeen := re.undefinedSeen || ub }
      match r with
      | .noMatch => (.noMatch, re)
      | .espace => (.error REG_ESPACE, re)
      | .interrupted => (.interrupted, re)
      | .matched rm =>
        let m := (Array.range n).map fun k =>
          let so := rm.getD (2 * k) (-1)
          let eo := rm.getD (2 * k + 1) (-1)
          if so < 0 then none else some (so.toNat, eo.toNat)
        (.matched (fill m), re)

/-- regexec.c:36 `regexec(ep, buf + start, nmatch, pmatch, eflags)`.

Returns the result and the expression with its updated engine state (see
the module comment).  A match whose offsets would violate `validMatch`
(never observed; it would mean the engine left the string) is reported as
`REG_ESPACE` instead, so that callers can rely on the offsets
(`PROOF.ViProofs.Lemmas.Regex`). -/
def regexec (re : Regex) (subject : ByteArray) (start nmatch eflags : Nat)
    (intr : Nat → Bool := fun _ => false) : ExecResult × Regex :=
  match regexecCore re subject start nmatch eflags intr with
  | (.matched m, re') =>
    if validMatch m start subject.size then (.matched m, re') else (.error REG_ESPACE, re')
  | r => r

/-- The simple form: match the whole buffer as ex's substitute does
(`nmatch = NBRA + 1`), with a freshly compiled expression's engine state.
`none` — no match (or `REG_ESPACE`); otherwise the `min (nsub + 1) 10`
spans of the whole match and the groups. -/
def exec (re : Regex) (subject : ByteArray) (eflags : Nat) :
    Option (Array (Option (Nat × Nat))) :=
  match (regexec re subject 0 (NBRA + 1) eflags).1 with
  | .matched m => some (m.extract 0 (min (re.nsub + 1) (NBRA + 1)))
  | _ => none

/-- The two `regexec` call shapes of ex_re.c:1248 `execute(gf, addr)`:
`resume = none` is `gf == 0` (match the line from its start), `resume = some
loc2` is `gf != 0` (continue at `loc2` with `REG_NOTBOL`); `subst` says
whether the expression is the substitute expression (`re.Re_ident ==
subre.Re_ident`, i.e. `nsub = NBRA`).  The `re.Circfl` test of the caller is
not included. -/
def Regex.execute (re : Regex) (linebuf : ByteArray) (resume : Option Nat) (subst : Bool) :
    ExecResult × Regex :=
  let nmatch := (if subst then NBRA else 0) + 1
  match resume with
  | none => regexec re linebuf 0 nmatch 0
  | some loc2 => regexec re linebuf loc2 nmatch REG_NOTBOL

end Vi.Regex
