/-
`Vi.Regex` — the DFA engine: a port of libuxre `regdfa.c`.

`regexec` uses this engine whenever the DFA was built (the pattern contains
no `\<`, `\>`, back-reference or interval bound above 255) and at most
`pmatch[0]` is wanted (`nmatch ≤ 1`, or the pattern has no `\(`): the
function ported here is `leftmost()`, the left-most longest match without
subexpression information.

What is kept from the reference
* `findposn`'s rewriting of the parse tree: under `REG_ICASE` a literal
  becomes `lower | upper`; an interval becomes a chain of copies exactly as
  regdfa.c:169-229 builds it — including its off-by-one for `\{0,n\}`
  (n ≥ 2), which yields `n + 1` optional copies (the NFA engine counts
  correctly, so the two engines disagree on such patterns, as in C);
* positions, `first`/`follow` sets, state signatures (sets of positions),
  the transition function `regtrans` and the scan loop of `leftmost`.

What is represented differently (not observable)
* The follow set of a position is computed on demand from the (shared)
  tree instead of being tabulated at `regcomp` time, and states are kept in
  a table that is flushed when it grows large (C: 32 states).  A
  transition therefore depends only on the set of positions, as in C.
* The `STAR(ALL)` prefix and the two "any match" states exist only for the
  `nmatch == 0` scan (`libuxre_regdfaexec`, `regdfaexec_opt`), which ex
  never requests; the `leftmost()` start states are derived directly.
* Position numbers differ from C's (only membership of the END position,
  number 0, is ever observed).
-/
import Std.Data.HashMap
import CODE.Vi.Core.Regex.Parse

namespace Vi.Regex

/-! ### Position operations, encoded as integers

`op ≥ 0` — match this character; the negative values are the reference's
`ROP_*` codes. -/
def OP_BOL : Int := -2
def OP_EOL : Int := -3
def OP_ANYCH : Int := -5
def OP_END : Int := -14
/-- `ROP_BKT` with bracket index `i` is `OP_BKT0 - i`. -/
def OP_BKT0 : Int := -100

/-- The parse tree as the DFA sees it after `findposn`: intervals expanded,
case variants split, groups dropped; every node knows the number of leaves
(positions) below it and whether it can match the empty string. -/
inductive PTree where
  | leaf (op : Int)
  | empty
  | cat (l r : PTree) (size : Nat) (nullable : Bool)
  | alt (l r : PTree) (size : Nat) (nullable : Bool)
  | star (t : PTree)
  | plus (t : PTree)
  | quest (t : PTree)
  deriving Inhabited

namespace PTree

def size : PTree → Nat
  | .leaf _ => 1
  | .empty => 0
  | .cat _ _ s _ => s
  | .alt _ _ s _ => s
  | .star t => t.size
  | .plus t => t.size
  | .quest t => t.size

/-- regdfa.c:236 `first` returns 0 ("can match empty"). -/
def nullable : PTree → Bool
  | .leaf _ => false
  | .empty => true
  | .cat _ _ _ n => n
  | .alt _ _ _ n => n
  | .star _ => true
  | .plus t => t.nullable
  | .quest _ => true

def mkCat (l r : PTree) : PTree := .cat l r (l.size + r.size) (l.nullable && r.nullable)
def mkAlt (l r : PTree) : PTree := .alt l r (l.size + r.size) (l.nullable || r.nullable)

/-- regdfa.c:169-229: the `ROP_BRACE` rewrite of `findposn`.  `t` is the
(already rewritten) operand; all copies share it. -/
def expandBrace (t : PTree) (lo hi : Nat) : PTree := Id.run do
  -- the towering chain is `mkCat l r`
  let mut l := if lo == 0 then PTree.quest t else t
  let mut r := t
  let mut lo := lo
  let mut hi := hi
  if lo != 0 then
    if hi == BRACE_INF then
      lo := lo - 1
    else
      hi := hi - lo
      if hi == 0 then
        lo := lo - 1
    -- while (--lo != 0)
    for _ in [1 : lo] do
      l := mkCat l r
      r := t
  if hi == BRACE_INF then
    r := .plus r
  else if hi != 0 then
    r := .quest r
    let q := r
    -- while (--hi != 0)
    for _ in [1 : hi] do
      l := mkCat l r
      r := q
  return mkCat l r

/-- regdfa.c:86 `findposn` — rewrite the parse tree for the DFA. -/
partial def ofTree (env : Env) (icase : Bool) : Tree → PTree
  | .lit wc =>
    if icase then
      let up := env.toUpper wc
      if up != wc then mkAlt (.leaf wc) (.leaf up) else .leaf wc
    else .leaf wc
  | .bol => .leaf OP_BOL
  | .eol => .leaf OP_EOL
  | .any => .leaf OP_ANYCH
  | .endT => .leaf OP_END
  | .bkt i => .leaf (OP_BKT0 - Int.ofNat i)
  | .empty => .empty
  -- `\<`, `\>` and back-references force the NFA: the DFA is not built
  | .lt => .empty
  | .gt => .empty
  | .ref _ => .empty
  | .cat l r => mkCat (ofTree env icase l) (ofTree env icase r)
  | .alt l r => mkAlt (ofTree env icase l) (ofTree env icase r)
  | .star t => .star (ofTree env icase t)
  | .plus t => .plus (ofTree env icase t)
  | .quest t => .quest (ofTree env icase t)
  | .brace t lo hi => expandBrace (ofTree env icase t) lo hi
  | .lp t _ => ofTree env icase t

/-- The positions reachable by the empty string (regdfa.c:236 `first`),
appended to `acc` in ascending order.  The subtree occupies the position
numbers `base ..< base + size`; in a binary node the right child comes
first (so `ROP_END` is position 0). -/
partial def firstInto (t : PTree) (base : Nat) (acc : Array Nat) : Array Nat :=
  match t with
  | .leaf _ => acc.push base
  | .empty => acc
  | .cat l r _ _ =>
    let acc := if l.nullable then firstInto r base acc else acc
    firstInto l (base + r.size) acc
  | .alt l r _ _ => firstInto l (base + r.size) (firstInto r base acc)
  | .star t => firstInto t base acc
  | .plus t => firstInto t base acc
  | .quest t => firstInto t base acc

end PTree

/-- Union of two ascending duplicate-free arrays. -/
def unionSorted (a b : Array Nat) : Array Nat := Id.run do
  if a.isEmpty then return b
  if b.isEmpty then return a
  let mut out : Array Nat := Array.mkEmpty (a.size + b.size)
  let mut i := 0
  let mut j := 0
  while i < a.size && j < b.size do
    let x := a[i]!
    let y := b[j]!
    if x < y then
      out := out.push x
      i := i + 1
    else if y < x then
      out := out.push y
      j := j + 1
    else
      out := out.push x
      i := i + 1
      j := j + 1
  while i < a.size do
    out := out.push a[i]!
    i := i + 1
  while j < b.size do
    out := out.push b[j]!
    j := j + 1
  return out

/-- The operation and the follow set (regdfa.c:274 `follow`) of position
`id`: walk down from the root, collecting what can follow the subtree. -/
partial def PTree.locate (t : PTree) (base id : Nat) (after : Array Nat) : Int × Array Nat :=
  match t with
  | .leaf op => (op, after)
  | .empty => (OP_END, #[])
  | .cat l r _ _ =>
    if id < base + r.size then r.locate base id after
    else
      let fr := r.firstInto base #[]
      l.locate (base + r.size) id (if r.nullable then unionSorted fr after else fr)
  | .alt l r _ _ =>
    if id < base + r.size then r.locate base id after else l.locate (base + r.size) id after
  | .star t => t.locate base id (unionSorted (t.firstInto base #[]) after)
  | .plus t => t.locate base id (unionSorted (t.firstInto base #[]) after)
  | .quest t => t.locate base id after

/-- The lazily built automaton (regdfa.h:46 `struct re_dfa_`): state 0 is the
dead state, state 1 the `leftmost()` start state when not at the beginning of
the line (`dp->leftmost`), state `leftbol` the start state at the beginning
(`dp->leftbol`).  It is a cache: any value reachable from `DfaCache.init`
gives the same answers. -/
structure DfaCache where
  /-- Signature (ascending set of positions) of each state. -/
  sigs : Array (Array Nat)
  /-- `dp->acc`: the state contains position 0 (`ROP_END`). -/
  acc : Array Bool
  index : Std.HashMap (Array Nat) Nat
  /-- `dp->trans`: `trans[256 * st + c]` is the successor of `st` on the
  byte-sized character `c` plus one, or 0 if not yet computed. -/
  trans : Array Nat
  /-- The same for characters outside `0..255` (C recomputes those). -/
  wtrans : Std.HashMap Nat Nat
  /-- Operation and follow set of the positions met so far. -/
  posn : Std.HashMap Nat (Int × Array Nat)
  leftbol : Nat
  /-- Number of invariant states (`dp->nfix`). -/
  nfix : Nat
  /-- Total size of the signatures (to bound the cache). -/
  weight : Nat
  /-- Total size of the follow sets in `posn`. -/
  posnWeight : Nat
  deriving Inhabited

/-- Everything `regexec` needs to run the DFA. -/
structure DfaProg where
  root : PTree
  /-- `first(root)`: the signature of `dp->leftmost`. -/
  init : Array Nat
  /-- The signature of `dp->leftbol`: `init` plus what follows its
  `ROP_BOL` positions. -/
  initBol : Array Nat
  deriving Inhabited

def DfaProg.ofTree (env : Env) (icase : Bool) (t : Tree) : DfaProg :=
  let root := PTree.ofTree env icase t
  let init := root.firstInto 0 #[]
  let initBol := init.foldl (init := init) fun acc p =>
    let (op, fol) := root.locate 0 p #[]
    if op == OP_BOL then unionSorted acc fol else acc
  { root := root, init := init, initBol := initBol }

namespace DfaCache

/-- Bounds on the cache: number of states and total signature size (beyond
them the states are flushed, like regdfa.c:363), and total size of the
remembered follow sets (beyond it those are forgotten). -/
def maxStates : Nat := 4096
def maxWeight : Nat := 1 <<< 22
def maxPosnWeight : Nat := 1 <<< 23

private def pushState (c : DfaCache) (sig : Array Nat) : DfaCache :=
  -- the fields are taken out of the structure first so that they are
  -- updated in place
  let { sigs, acc, index, trans, wtrans, posn, leftbol, nfix, weight, posnWeight } := c
  let id := sigs.size
  let trans := Id.run do
    let mut t := trans
    for _ in [0 : 256] do
      t := t.push 0
    return t
  { sigs := sigs.push sig
    acc := acc.push (sig.size != 0 && sig[0]! == 0)
    index := index.insert sig id
    trans := trans
    wtrans := wtrans
    posn := posn
    leftbol := leftbol
    nfix := nfix
    weight := weight + sig.size
    posnWeight := posnWeight }

@[inline] def setTrans (c : DfaCache) (key v : Nat) : DfaCache :=
  let { sigs, acc, index, trans, wtrans, posn, leftbol, nfix, weight, posnWeight } := c
  { sigs, acc, index, trans := trans.set! key v, wtrans, posn, leftbol, nfix, weight, posnWeight }

@[inline] def setWTrans (c : DfaCache) (key v : Nat) : DfaCache :=
  let { sigs, acc, index, trans, wtrans, posn, leftbol, nfix, weight, posnWeight } := c
  { sigs, acc, index, trans, wtrans := wtrans.insert key v, posn, leftbol, nfix, weight, posnWeight }

@[inline] def setPosn (c : DfaCache) (p : Nat) (i : Int × Array Nat) : DfaCache :=
  let { sigs, acc, index, trans, wtrans, posn, leftbol, nfix, weight, posnWeight } := c
  if posnWeight ≥ maxPosnWeight then
    { sigs, acc, index, trans, wtrans, posn := ({} : Std.HashMap Nat (Int × Array Nat)).insert p i, leftbol, nfix,
      weight, posnWeight := i.2.size + 1 }
  else
    { sigs, acc, index, trans, wtrans, posn := posn.insert p i, leftbol, nfix, weight,
      posnWeight := posnWeight + i.2.size + 1 }

/-- The invariant states (regdfa.c:560-600); `posn` is carried over. -/
def initWith (prog : DfaProg) (posn : Std.HashMap Nat (Int × Array Nat)) (posnWeight : Nat) :
    DfaCache :=
  let c : DfaCache :=
    { sigs := #[], acc := #[], index := {}, trans := #[], wtrans := {}, posn := posn,
      leftbol := 1, nfix := 0, weight := 0, posnWeight := posnWeight }
  let c := pushState c #[]          -- 0: dead state
  let c := pushState c prog.init    -- 1: leftmost
  let c :=
    if prog.initBol == prog.init then c
    else { pushState c prog.initBol with leftbol := 2 }
  { c with nfix := c.sigs.size }

def init (prog : DfaProg) : DfaCache := initWith prog {} 0

/-- regdfa.c:331 `addstate`: the index of the state with signature `sig`,
installing it if it is new (after flushing the cache if it is full). -/
def addState (prog : DfaProg) (c : DfaCache) (sig : Array Nat) : Nat × DfaCache × Bool :=
  match c.index[sig]? with
  | some id => (id, c, false)
  | none =>
    if c.sigs.size ≥ maxStates || c.weight ≥ maxWeight then
      let { sigs := _, acc := _, index := _, trans := _, wtrans := _, posn, leftbol := _, nfix := _,
            weight := _, posnWeight } := c
      let c := initWith prog posn posnWeight
      match c.index[sig]? with
      | some id => (id, c, true)
      | none => (c.sigs.size, pushState c sig, true)
    else (c.sigs.size, pushState c sig, false)

end DfaCache

/-- Does a position with operation `op` match the character `wc`
(regdfa.c:436-474)?  `wc` is 0 at the end of the string, `-1` for an invalid
multibyte sequence. -/
@[inline] def posMatch (env : Env) (bkts : Array Bracket) (subject : ByteArray) (op : Int)
    (wc : WChar) : Bool :=
  if op ≥ 0 then op == wc
  else if op == OP_EOL then wc == 0
  else if op == OP_ANYCH then wc > 0
  else if op ≤ OP_BKT0 then
    wc > 0 && (bkts[(OP_BKT0 - op).toNat]!).exec env wc subject 0 == 0
  else false  -- ROP_END; ROP_BOL only matches the pseudo character of regdfacomp

/-- regdfa.c:416 `regtrans`: the successor of state `st` on character `wc`. -/
def dfaTrans (env : Env) (bkts : Array Bracket) (prog : DfaProg) (subject : ByteArray)
    (c : DfaCache) (st : Nat) (wc : WChar) : Nat × DfaCache := Id.run do
  let small := 0 ≤ wc && wc < 256
  let key := if small then 256 * st + wc.toNat else st * 4294967296 + (wc + 1).toNat
  if small then
    let v := c.trans[key]!
    if v != 0 then
      return (v - 1, c)
  else
    match c.wtrans[key]? with
    | some v => return (v, c)
    | none => pure ()
  let mut c := c
  let sig := c.sigs[st]!
  let mut parts : Array (Array Nat) := #[]
  for p in sig do
    let mut info : Int × Array Nat := (OP_END, #[])
    match c.posn[p]? with
    | some i => info := i
    | none =>
      info := prog.root.locate 0 p #[]
      c := c.setPosn p info
    if posMatch env bkts subject info.1 wc then
      parts := parts.push info.2
  -- union of the follow sets of the matching positions
  let mut nsig : Array Nat := #[]
  if parts.size == 1 then
    nsig := parts[0]!
  else if parts.size == 2 then
    nsig := unionSorted parts[0]! parts[1]!
  else if parts.size > 2 then
    let total := parts.foldl (fun n q => n + q.size) 0
    let np := prog.root.size
    if np ≤ 64 * total + 1024 then
      -- regtrans's `posset`: mark, then collect in ascending order
      let mut marks := ByteArray.mk (Array.replicate np 0)
      let mut lo := np
      let mut hi := 0
      let mut cnt := 0
      for q in parts do
        for x in q do
          if marks[x]! == 0 then
            marks := marks.set! x 1
            cnt := cnt + 1
            if x < lo then lo := x
            if x > hi then hi := x
      nsig := Array.mkEmpty cnt
      for x in [lo : hi + 1] do
        if marks[x]! != 0 then
          nsig := nsig.push x
    else
      let mut all : Array Nat := Array.mkEmpty total
      for q in parts do
        all := all ++ q
      all := all.qsort (· < ·)
      let mut last := all[0]!
      nsig := nsig.push last
      for x in all do
        if x != last then
          nsig := nsig.push x
          last := x
  let (nst, c', flushed) := DfaCache.addState prog c nsig
  c := c'
  -- after a flush `st` no longer names a state (unless it is invariant)
  if !flushed || st < c.nfix then
    if small then
      c := c.setTrans key (nst + 1)
    else
      c := c.setWTrans key nst
  return (nst, c)

/-- The scan loop of regdfa.c:625 `leftmost` (see `dfaExec`): `beg` is the
start of the current attempt, `s` the scan position, `st` the state,
`end_` (valid if `haveEnd`) the end of the longest match found so far. -/
partial def dfaLoop (env : Env) (bkts : Array Bracket) (prog : DfaProg) (subject : ByteArray)
    (c : DfaCache) (beg s : Nat) (haveEnd : Bool) (end_ st : Nat) : Option (Nat × Nat) × DfaCache :=
  let b := cget subject s
  let one := env.isOneByte b
  -- the cached transition, if this is a byte-sized character
  let v := if one then c.trans[256 * st + b.toNat]! else 0
  let (wc, s) : WChar × Nat := if one then (Int.ofNat b.toNat, s + 1) else env.nextc subject s
  let (nst, c) : Nat × DfaCache := if v != 0 then (v - 1, c) else dfaTrans env bkts prog subject c st wc
  if nst == 0 then
    -- dead state
    if haveEnd then (some (beg, end_), c)
    else if cget subject beg == 0 then (none, c)
    else
      let beg := (env.nextc subject beg).2
      -- newst: (state 1 is `dp->leftmost`)
      if c.acc[1]! then dfaLoop env bkts prog subject c beg beg true beg 1
      else dfaLoop env bkts prog subject c beg beg false 0 1
  else if wc == 0 then
    if c.acc[nst]! then
      let s := s - 1  -- don't include \0
      (some (beg, if !haveEnd || end_ < s then s else end_), c)
    else if haveEnd then (some (beg, end_), c)
    else (none, c)
  else if c.acc[nst]! && (!haveEnd || end_ < s) then
    dfaLoop env bkts prog subject c beg s true s nst
  else
    dfaLoop env bkts prog subject c beg s haveEnd end_ nst

/-- regdfa.c:625 `leftmost` — the left-most longest match of the string
`subject[start ..]` (up to its first NUL): `some (so, eo)` as offsets into
`subject`, or `none` (`REG_NOMATCH`). -/
def dfaExec (env : Env) (bkts : Array Bracket) (prog : DfaProg) (cache : DfaCache)
    (subject : ByteArray) (start : Nat) (notbol : Bool) : Option (Nat × Nat) × DfaCache :=
  let st := if notbol then 1 else cache.leftbol
  -- initial empty match allowed
  dfaLoop env bkts prog subject cache start start cache.acc[st]! start st

end Vi.Regex
