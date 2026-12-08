/-
`Vi.Regex` — the NFA engine: a port of libuxre `regnfa.c`.

`regexec` uses this engine when the pattern insists on it (`\<`, `\>`, a
back-reference, an interval bound above 255) or when subexpression offsets
are wanted and the pattern has groups.

The reference engine walks a list of *contexts* (one per path through the
graph, never merged) in list order.  Each context carries the offsets of its
groups and — for loops whose body may be empty and for intervals — a loop
record `(wasgp, str, cnt)`; records of enclosing loops live on a per-context
stack whose frames come from a pool owned by the compiled expression.

Two properties of that C code shape this port:

1. **The frame pool is shared mutable state with aliasing bugs.**
   `newctxt` copies the stack of the forking context with `mkstck(np, new,
   0)`, which drops the top frame of the copy, releases a frame the forking
   context still uses or overwrites it in place (regnfa.c:434-466).  As soon
   as a context forks while it has a non-empty stack (an interval or a
   possibly-empty `*` loop nested in another one, or a back-reference inside
   one), the result depends on the exact frame addresses, on the order in
   which contexts run, on frames left over from *earlier `regexec` calls on
   the same compiled expression*, and — when a never-written frame is read —
   on uninitialised heap memory.  The reference's answers on such patterns
   are often "wrong" (`\([0-9]\{1,3\}\.\)\{3\}` does not match `1.2.3.`
   with `nmatch > 1`) but they are what the editor shows, so the pool is
   simulated literally: frames are numbered in allocation order, the free
   list, the in-place overwrites and the end-of-call relinking
   (regnfa.c:1049-1054) are reproduced, and the pool is part of the value
   returned by `regexec` (`Pool`).  A never-written frame field is the
   distinguished value `uninit`; see `compat/discrepancies/regex-3.md`.

2. **Without such nesting no frame is ever used**, a context's future
   depends only on `(gp, wasgp, cnt)`, and the final choice among accepting
   contexts is a maximum (leftmost start, longest, then lexicographically
   largest `(so₁, eo₁, so₂, …)`).  For those patterns (and no
   back-references) contexts that reach the same state after consuming a
   character are merged, keeping the one that dominates.  This gives the
   answers of the reference without its exponential blow-up
   (`NfaProg.dedup`).
-/
import Std.Data.HashMap
import CODE.Vi.Core.Regex.Dfa

namespace Vi.Regex

/-- Graph node operations (regnfa.c `Graph.op`). -/
inductive NOp where
  | lit (wc : WChar)
  | any
  | bol
  | eol
  | lt
  | gt
  | bkt (idx : Nat)
  | ref (n : Nat)
  | lp (n : Nat)
  | rp (n : Nat)
  /-- `ROP_OR`: fork to `alt`, continue at `next`. -/
  | or
  /-- `ROP_MTOR`: `ROP_OR`, except might be an empty loop. -/
  | mtor
  /-- `ROP_BRACE` with `num[0]`, `num[1]`; `next` is its `ROP_MTOR`. -/
  | brace (lo hi : Nat)
  | endN
  /-- `ROP_NOP`: removed by `nopskip`. -/
  | nop
  deriving Inhabited

/-- regnfa.c:40 `Graph`. -/
structure Node where
  op : NOp
  next : Nat := 0
  alt : Nat := 0
  deriving Inhabited

/-- The `lit` operands on the path from `entry` through `lp`, `rp`, `nop`
and `lit` nodes (at most one visit per node): the start filter of `nfaMain`. -/
def litPrefix (nodes : Array Node) (entry : Nat) : Array WChar := Id.run do
  let mut gp := entry
  let mut out : Array WChar := #[]
  for _ in [0 : nodes.size] do
    match nodes[gp]? with
    | some { op := .lit wc, next, .. } => out := out.push wc; gp := next
    | some { op := .lp _, next, .. } | some { op := .rp _, next, .. }
    | some { op := .nop, next, .. } => gp := next
    | _ => break
  return out

/-- regnfa.c:74 `struct re_nfa_`, the immutable part. -/
structure NfaProg where
  nodes : Array Node
  /-- `np->gp`. -/
  entry : Nat
  /-- `np->rmmin`: `maxref + 1` or 0. -/
  rmmin : Nat
  /-- `np->beg`: 0, `OP_BOL`, or the character every match starts with. -/
  beg : Int
  /-- Contexts may be merged (see the module comment, point 2). -/
  dedup : Bool
  /-- Some context can fork with a non-empty stack (point 1). -/
  needsStack : Bool
  /-- `litPrefix` of the graph (empty when `beg` is `OP_BOL` or a literal
  other than its first operand, which would contradict `firstop`), see
  `nfaMain`. -/
  pre : Array WChar := #[]
  deriving Inhabited

namespace NfaProg

private def setNext (nodes : Array Node) (i nxt : Nat) : Array Node :=
  nodes.modify i fun n => { n with next := nxt }

/-- regnfa.c:155 `mkgraph`: returns the node table, the first and the last
node of the subgraph, and "might match empty". -/
partial def mkgraph (t : Tree) (nodes : Array Node) : Array Node × Nat × Nat × Bool :=
  let single (op : NOp) (mt : Bool) : Array Node × Nat × Nat × Bool :=
    (nodes.push { op := op }, nodes.size, nodes.size, mt)
  match t with
  | .ref n => single (.ref n) true  -- safe--can't really tell
  | .bkt i => single (.bkt i) false
  | .lit wc => single (.lit wc) false
  | .any => single .any false
  | .bol => single .bol false
  | .eol => single .eol false
  | .lt => single .lt false
  | .gt => single .gt false
  | .endT => single .endN false
  | .empty => single .nop true
  | .cat l r =>
    let (nodes, rf, rl, rmt) := mkgraph r nodes
    let (nodes, lf, ll, lmt) := mkgraph l nodes
    (setNext nodes ll rf, lf, rl, lmt && rmt)
  | .alt l r =>
    -- not produced by the parser in this configuration
    let (nodes, rf, rl, rmt) := mkgraph r nodes
    let (nodes, lf, ll, lmt) := mkgraph l nodes
    let new := nodes.size
    let nop := new + 1
    let nodes := nodes.push { op := .or, next := lf, alt := rf }
    let nodes := nodes.push { op := .nop }
    (setNext (setNext nodes ll nop) rl nop, new, nop, lmt || rmt)
  | .quest t =>
    let (nodes, lf, ll, _) := mkgraph t nodes
    let new := nodes.size
    let nop := new + 1
    let nodes := nodes.push { op := .or, next := lf, alt := nop }
    let nodes := nodes.push { op := .nop }
    (setNext nodes ll nop, new, nop, true)
  | .star t =>
    let (nodes, lf, ll, lmt) := mkgraph t nodes
    let new := nodes.size
    let nodes := nodes.push { op := if lmt then .mtor else .or, alt := lf }
    (setNext nodes ll new, new, new, true)
  | .plus t =>
    let (nodes, lf, ll, lmt) := mkgraph t nodes
    let new := nodes.size
    let nodes := nodes.push { op := if lmt then .mtor else .or, alt := lf }
    (setNext nodes ll new, lf, new, lmt)
  | .brace t lo hi =>
    let (nodes, lf, ll, lmt) := mkgraph t nodes
    let new := nodes.size
    let nop := new + 1
    if lo == 0 then
      let nodes := nodes.push { op := .brace lo hi, next := nop }
      let nodes := nodes.push { op := .mtor, alt := lf }
      (setNext nodes ll new, new, nop, true)
    else
      -- already done 1
      let nodes := nodes.push { op := .brace (lo - 1) (if hi != BRACE_INF then hi - 1 else hi), next := nop }
      let nodes := nodes.push { op := .mtor, alt := lf }
      (setNext nodes ll new, lf, nop, lmt)
  | .lp t n =>
    let (nodes, lf, ll, lmt) := mkgraph t nodes
    let new := nodes.size
    let nop := new + 1
    let nodes := nodes.push { op := .lp n, next := lf }
    let nodes := nodes.push { op := .rp n }
    (setNext nodes ll nop, new, nop, lmt)

/-- regnfa.c:274 `firstop`. -/
partial def firstop : Tree → Int
  | .alt l r =>
    let op := firstop l
    if op == 0 || op != firstop r then 0 else op
  | .brace t lo _ => if lo == 0 then 0 else firstop t
  | .cat l _ => firstop l
  | .plus t => firstop t
  | .lp t _ => firstop t
  | .lit wc => wc
  | .bol => OP_BOL
  | _ => 0

/-- Static facts about the tree: `(mt, loopish, needsStack, hasRef)` where
`mt` is `mkgraph`'s "might match empty", `loopish` says the subtree contains
a node that uses the loop record (an interval, a possibly-empty star/plus, a
back-reference), and `needsStack` that such a node occurs inside the body of
another loop-record user. -/
partial def analyse : Tree → Bool × Bool × Bool × Bool
  | .ref _ => (true, true, false, true)
  | .empty => (true, false, false, false)
  | .cat l r =>
    let (a1, b1, c1, d1) := analyse l
    let (a2, b2, c2, d2) := analyse r
    (a1 && a2, b1 || b2, c1 || c2, d1 || d2)
  | .alt l r =>
    let (a1, b1, c1, d1) := analyse l
    let (a2, b2, c2, d2) := analyse r
    (a1 || a2, b1 || b2, c1 || c2, d1 || d2)
  | .quest t => let (_, b, c, d) := analyse t; (true, b, c, d)
  | .star t => let (a, b, c, d) := analyse t; (true, b || a, c || (a && b), d)
  | .plus t => let (a, b, c, d) := analyse t; (a, b || a, c || (a && b), d)
  | .brace t lo _ => let (a, b, c, d) := analyse t; (lo == 0 || a, true, c || b, d)
  | .lp t _ => analyse t
  | _ => (false, false, false, false)

/-- regnfa.c:322 `libuxre_regnfacomp`. -/
def ofTree (t : Tree) (maxref : Nat) : NfaProg := Id.run do
  let (nodes0, first, _, _) := mkgraph t #[]
  -- nopskip: delete all ROP_NOPs from the graph
  let skip (i : Nat) : Nat := Id.run do
    let mut j := i
    for _ in [0 : nodes0.size] do
      match nodes0[j]!.op with
      | .nop => j := nodes0[j]!.next
      | _ => break
    return j
  let nodes := nodes0.map fun n =>
    match n.op with
    | .endN => n
    | .or | .mtor => { n with next := skip n.next, alt := skip n.alt }
    | _ => { n with next := skip n.next }
  let (_, _, needsStack, hasRef) := analyse t
  let beg := firstop t
  let pre := litPrefix nodes (skip first)
  let pre := if beg < 0 || (beg > 0 && pre.size > 0 && pre[0]! != beg) then #[] else pre
  return { nodes := nodes, entry := skip first, rmmin := if maxref != 0 then maxref + 1 else 0,
           beg := beg, dedup := !needsStack && !hasRef, needsStack := needsStack, pre := pre }

end NfaProg

/-- The value of a `Stack` field that was never written since `malloc`. -/
def uninit : Int := -2
/-- The null pointer. -/
def null : Int := -1

/-- regnfa.c:50 `Stack` frames of one compiled expression (`np->allsp`), in
allocation order, and the free list `np->sp`.  `wasgp` is a node number,
`str` an offset into the subject buffer (the reference stores pointers:
offsets are comparable across calls because ex always matches inside
`linebuf`); both can be `null` or `uninit`. -/
structure Pool where
  prev : Array Int := #[]
  wasgp : Array Int := #[]
  str : Array Int := #[]
  cnt : Array Nat := #[]
  free : Int := null
  deriving Inhabited

namespace Pool

/-- regnfa.c:402 `newstck`. -/
def newstck (p : Pool) : Pool × Nat :=
  let { prev, wasgp, str, cnt, free } := p
  if free == null then
    -- get more: four frames linked through `prev`
    let n := prev.size
    let prev := (((prev.push (Int.ofNat (n + 1))).push (Int.ofNat (n + 2))).push (Int.ofNat (n + 3))).push null
    let wasgp := (((wasgp.push uninit).push uninit).push uninit).push uninit
    let str := (((str.push uninit).push uninit).push uninit).push uninit
    let cnt := (((cnt.push 0).push 0).push 0).push 0
    ({ prev, wasgp, str, cnt, free := prev[n]! }, n)
  else
    let f := free.toNat
    ({ prev, wasgp, str, cnt, free := prev[f]! }, f)

/-- Push a frame holding `(w, s, c)` on the stack `sp`; returns the new top. -/
def push (p : Pool) (sp w s : Int) (c : Nat) : Pool × Int :=
  let (p, f) := p.newstck
  let { prev, wasgp, str, cnt, free } := p
  ({ prev := prev.set! f sp, wasgp := wasgp.set! f w, str := str.set! f s, cnt := cnt.set! f c,
     free }, Int.ofNat f)

/-- regnfa.c:905-912 pop the frame `sp` back to the free list. -/
def release (p : Pool) (sp : Nat) : Pool :=
  let { prev, wasgp, str, cnt, free } := p
  { prev := prev.set! sp free, wasgp, str, cnt, free := Int.ofNat sp }

/-- regnfa.c:434-466 `mkstck(np, new, 0)` as called by `newctxt` with
`new->sp = cp->sp = top`: "copy existing stack tail".  Returns the pool, the
`sp` of the new context and `false` if the copy loop cannot terminate (the
reference then hangs or exhausts memory). -/
def forkStack (p : Pool) (top : Nat) : Pool × Int × Bool := Id.run do
  let mut p := p
  let nsp := p.prev[top]!
  if nsp == null then
    -- only one below: the frame goes to the free list (although the
    -- forking context still points at it)
    return (p.release top, null, true)
  let mut cur := top
  let mut q := nsp.toNat
  let mut iter := 0
  while true do
    iter := iter + 1
    if iter > 2 * p.prev.size + 16 || p.prev.size > 4194304 then
      return (p, nsp, false)
    let { prev, wasgp, str, cnt, free } := p
    let wasgp := wasgp.set! cur wasgp[q]!
    let str := str.set! cur str[q]!
    let cnt := cnt.set! cur cnt[q]!
    let pq := prev[q]!
    let prev := prev.set! cur pq
    p := { prev, wasgp, str, cnt, free }
    if pq == null then
      break
    let (p', f) := p.newstck
    p := { p' with prev := p'.prev.set! cur (Int.ofNat f) }
    cur := f
    q := (p.prev[q]!).toNat
  return (p, nsp, true)

/-- regnfa.c:1049-1054: at the end of `regexec` every frame is put back on
the free list, oldest first. -/
def relink (p : Pool) : Pool :=
  let n := p.prev.size
  if n == 0 then p
  else
    { p with
      prev := Array.ofFn (n := n) fun i => if i.val + 1 < n then Int.ofNat (i.val + 1) else null
      free := 0 }

end Pool

/-- regnfa.c:61 `Context`. -/
structure Ctx where
  gp : Nat
  sp : Int := null
  wasgp : Int := null
  str : Int := null
  cnt : Nat := 0
  nset : Nat := 0
  /-- `rm[]`: `so` at `2k`, `eo` at `2k+1`, as offsets into the subject, -1 = unset. -/
  rm : Array Int
  /-- Number of forks among the ancestors since the last consumed character
  (detects loops that never terminate in C). -/
  eps : Nat := 0
  deriving Inhabited

inductive NfaResult where
  | noMatch
  /-- `rm[0 .. nmatch)` flattened. -/
  | matched (rm : Array Int)
  /-- `REG_ESPACE`. -/
  | espace
  /-- The caller's interrupt probe (`NfaK.intr`) answered `true`: the run was
  abandoned (the reference's signal handler longjmps out of `regexec`; the
  editor runs its handlers and, if none unwinds, starts the match again). -/
  | interrupted
  deriving Inhabited

/-- regnfa.c:556 `casecmp`: does the subject at `s` continue with the bytes
`subject[so .. so+len)`, ignoring case if `icase`? -/
def casecmp (env : Env) (icase : Bool) (subject : ByteArray) (s so len : Nat) : Bool := Id.run do
  -- strncmp
  let mut eq := true
  for j in [0 : len] do
    if cget subject (s + j) != cget subject (so + j) then
      eq := false
      break
  if eq then
    return true
  if !icase then
    return false
  let endp := so + len
  let mut p := so
  let mut q := s
  while true do
    if cget subject q == 0 then
      return false
    let (wc1, q') := env.nextc subject q
    q := q'
    let (wc2, p') := env.nextc subject p
    p := p'
    if wc1 != wc2 then
      if env.toLower wc1 != env.toLower wc2 then
        return false
    if p ≥ endp then
      break
  return true

/-- Is context `a` at least as good as `b` for every continuation (same
state, no back-references)?  Earlier start first, then the lexicographically
larger vector of the group offsets that take part in the final comparison
(entries at and above `nset` count as unset). -/
def ctxBetter (a b : Ctx) (nmatch : Nat) : Bool := Id.run do
  let a0 := a.rm.getD 0 (-1)
  let b0 := b.rm.getD 0 (-1)
  if a0 != b0 then
    return a0 < b0
  for k in [1 : nmatch] do
    let aso := if k < a.nset then a.rm[2 * k]! else -1
    let bso := if k < b.nset then b.rm[2 * k]! else -1
    if aso != bso then
      return aso > bso
    let aeo := if k < a.nset then a.rm[2 * k + 1]! else -1
    let beo := if k < b.nset then b.rm[2 * k + 1]! else -1
    if aeo != beo then
      return aeo > beo
  return false

/-- Upper bound on simultaneously live contexts; beyond it the result is
`REG_ESPACE`, the reference's answer when `malloc` fails
(`compat/discrepancies/regex-4.md`). -/
def ctxLimit : Nat := 4194304

/-- The constants of one `regexec` call. -/
structure NfaK where
  env : Env
  bkts : Array Bracket
  nodes : Array Node
  subject : ByteArray
  icase : Bool
  notbol : Bool
  uninitNull : Bool
  dedup : Bool
  /-- `np->used`. -/
  used : Nat
  /-- `xp->nmatch`. -/
  nmatch : Nat
  nnodes : Nat
  /-- A chain of forks longer than this without a consumed character can
  only come from a loop the reference never leaves (it then allocates
  contexts until `malloc` fails). -/
  epsLimit : Nat
  /-- Interrupt probe, asked once per context walked (its argument is the
  walk index, so that the call is not shared between iterations).  `true`
  abandons the run with `.interrupted`.  Constantly `false` except in the
  editor, which passes a peek at the native "signal arrived" flag. -/
  intr : Nat → Bool := fun _ => false

/-- The mutable state of one `regexec` call. -/
structure NfaG where
  pool : Pool
  /-- `np->cur`: contexts to be continued now (those before the walk index
  are already done). -/
  cur : Array Ctx
  /-- `np->step`: contexts waiting for a step of the NFA. -/
  step : Array Ctx
  /-- State key → index into `step` (only when contexts are merged). -/
  stepIdx : Std.HashMap Nat Nat
  /-- `xp->match` (valid once `rmso ≥ 0`). -/
  best : Array Int
  rmso : Int
  /-- A never-written frame decided a branch. -/
  ub : Bool
  /-- 0: running; 1: match with `nmatch == 0`; 2: `REG_ESPACE`; 3: interrupted. -/
  stop : Nat
  /-- Frame returned by the last `pushFrame`. -/
  lastFrame : Int

namespace NfaG

/-- regnfa.c:467-477 `mkstck(np, cp, gp)`: push the current loop record down. -/
def pushFrame (g : NfaG) (csp cwas cstr : Int) (ccnt : Nat) : NfaG :=
  let { pool, cur, step, stepIdx, best, rmso, ub, stop, lastFrame := _ } := g
  let (pool, f) := pool.push csp cwas cstr ccnt
  { pool, cur, step, stepIdx, best, rmso, ub, stop, lastFrame := f }

def releaseFrame (g : NfaG) (f : Nat) : NfaG :=
  let { pool, cur, step, stepIdx, best, rmso, ub, stop, lastFrame } := g
  { pool := pool.release f, cur, step, stepIdx, best, rmso, ub, stop, lastFrame }

/-- regnfa.c:487 `newctxt(np, cp, gp)`: append a copy of the context that
continues at node `alt`.  `i` is the number of contexts already walked. -/
def fork (g : NfaG) (k : NfaK) (i alt : Nat) (csp cwas cstr : Int) (ccnt cnset : Nat)
    (crm : Array Int) (eps : Nat) : NfaG :=
  let { pool, cur, step, stepIdx, best, rmso, ub, stop, lastFrame } := g
  if csp == null then
    let cur := cur.push { gp := alt, sp := null, wasgp := cwas, str := cstr, cnt := ccnt,
                          nset := cnset, rm := crm, eps := eps }
    let stop := if cur.size - i + step.size > ctxLimit || eps > k.epsLimit then 2 else stop
    { pool, cur, step, stepIdx, best, rmso, ub, stop, lastFrame }
  else
    -- copy tail of stack
    let (pool, nsp, ok) := pool.forkStack csp.toNat
    let cur := cur.push { gp := alt, sp := nsp, wasgp := cwas, str := cstr, cnt := ccnt,
                          nset := cnset, rm := crm, eps := eps }
    let stop :=
      if !ok || cur.size - i + step.size > ctxLimit || eps > k.epsLimit then 2 else stop
    { pool, cur, step, stepIdx, best, rmso, ub, stop, lastFrame }

/-- `tostep:` move the context to the step list (merging it with an
equivalent one when that is sound, see the module comment). -/
def park (g : NfaG) (k : NfaK) (gp : Nat) (csp cwas cstr : Int) (ccnt cnset : Nat)
    (crm : Array Int) : NfaG :=
  let { pool, cur, step, stepIdx, best, rmso, ub, stop, lastFrame } := g
  let c : Ctx := { gp := gp, sp := csp, wasgp := cwas, str := cstr, cnt := ccnt, nset := cnset,
                   rm := crm, eps := 0 }
  if k.dedup then
    let key := (gp * (k.nnodes + 1) + (cwas + 1).toNat) * 5102 + ccnt
    match stepIdx[key]? with
    | none =>
      let n := step.size
      { pool, cur, step := step.push c, stepIdx := stepIdx.insert key n, best, rmso, ub,
        stop, lastFrame }
    | some j =>
      if ctxBetter c step[j]! k.nmatch then
        { pool, cur, step := step.set! j c, stepIdx, best, rmso, ub, stop, lastFrame }
      else
        { pool, cur, step, stepIdx, best, rmso, ub, stop, lastFrame }
  else
    { pool, cur, step := step.push c, stepIdx, best, rmso, ub, stop, lastFrame }

/-- regnfa.c:918 `case ROP_END`: a context reached the end of the graph. -/
def finish (g : NfaG) (k : NfaK) (cnset : Nat) (crm : Array Int) : NfaG := Id.run do
  if k.nmatch == 0 then
    return { g with stop := 1 }
  -- Mark any skipped subexpressions as failing to match.
  let mut rm := crm
  for j in [cnset : k.nmatch] do
    rm := (rm.set! (2 * j) (-1)).set! (2 * j + 1) (-1)
  -- Note the left-most match that's longest.
  let n := rm[0]!
  let best := g.best
  let mut record := false
  if g.rmso < 0 || n < g.rmso then
    record := true
  else if g.rmso < n || best[1]! > rm[1]! then
    pure ()
  else if best[1]! < rm[1]! then
    record := true
  else
    /- Same start and length: choose the one with the larger earlier
       subpatterns, in which each rm_so and rm_eo serves as a separator. -/
    for j in [1 : k.nmatch] do
      let len := best[2 * j]!
      let nlen := rm[2 * j]!
      if len < nlen then
        record := true
        break
      if len > nlen then
        break
      let len := best[2 * j + 1]!
      let nlen := rm[2 * j + 1]!
      if len < nlen then
        record := true
        break
      if len > nlen then
        break
  if record then
    return { g with best := rm, rmso := n }
  return g

end NfaG

/-- The body of the context loop of regnfa.c:598 `libuxre_regnfaexec`
(labels `again`, `tonext`, `poptonext`, `nextwc`, `tostep`, `spin`,
`checkspin`, `failed`): run the context `(gp, csp, cwas, cstr, ccnt, cnset,
crm)` on the current character until it is parked on the step list, forked
away or dropped.

`wc` is the current character, `s1` its offset, `s` the offset after it,
`s2` the offset of the previous character (`s2null`: there is none).  `i` is
the number of contexts of `g.cur` already taken; `pop` means "do `poptonext`
first, then continue at `gp`". -/
partial def nfaWalk (k : NfaK) (wc : WChar) (s s1 s2 : Nat) (s2null : Bool) (i : Nat)
    (pop : Bool) (gp : Nat) (csp cwas cstr : Int) (ccnt cnset : Nat) (crm : Array Int) (ceps : Nat)
    (g : NfaG) : NfaG :=
  if pop then
    -- poptonext: cp->wasgp = 0; pop stack
    if csp == null then
      nfaWalk k wc s s1 s2 s2null i false gp null null cstr ccnt cnset crm ceps g
    else
      let f := csp.toNat
      let nsp := g.pool.prev[f]!
      let nwas := g.pool.wasgp[f]!
      let nstr := g.pool.str[f]!
      let ncnt := g.pool.cnt[f]!
      nfaWalk k wc s s1 s2 s2null i false gp nsp nwas nstr ncnt cnset crm ceps (g.releaseFrame f)
  else
  let node := k.nodes[gp]!
  match node.op with
  | .lit op =>
    if op == wc || (k.icase && op == k.env.toLower wc) then
      g.park k node.next csp cwas cstr ccnt cnset crm
    else g
  | .any =>
    if wc > 0 then g.park k node.next csp cwas cstr ccnt cnset crm else g
  | .or =>
    let g := g.fork k i node.alt csp cwas cstr ccnt cnset crm (ceps + 1)
    if g.stop != 0 then g
    else nfaWalk k wc s s1 s2 s2null i false node.next csp cwas cstr ccnt cnset crm ceps g
  | .lp n =>
    if n < k.used then
      let crm := (crm.set! (2 * n) (Int.ofNat s1)).set! (2 * n + 1) (-1)
      -- Mark any skipped subexpressions as failing to participate.
      let crm := Id.run do
        let mut rm := crm
        for j in [cnset : n] do
          rm := (rm.set! (2 * j) (-1)).set! (2 * j + 1) (-1)
        return rm
      nfaWalk k wc s s1 s2 s2null i false node.next csp cwas cstr ccnt (n + 1) crm ceps g
    else
      nfaWalk k wc s s1 s2 s2null i false node.next csp cwas cstr ccnt cnset crm ceps g
  | .rp n =>
    let crm := if n < k.used then crm.set! (2 * n + 1) (Int.ofNat s1) else crm
    nfaWalk k wc s s1 s2 s2null i false node.next csp cwas cstr ccnt cnset crm ceps g
  | .bol =>
    if s2null && !k.notbol then
      nfaWalk k wc s s1 s2 s2null i false node.next csp cwas cstr ccnt cnset crm ceps g
    else g
  | .eol =>
    if wc == 0 then
      nfaWalk k wc s s1 s2 s2null i false node.next csp cwas cstr ccnt cnset crm ceps g
    else g
  | .lt =>
    let ok :=
      if s2null then !k.notbol
      else if wc != 95 && !k.env.isAlnum wc then false
      else
        let pwc := (k.env.nextc k.subject s2).1
        !(pwc == 95 || k.env.isAlnum pwc)
    if ok then nfaWalk k wc s s1 s2 s2null i false node.next csp cwas cstr ccnt cnset crm ceps g
    else g
  | .gt =>
    if wc == 95 || k.env.isAlnum wc then g
    else nfaWalk k wc s s1 s2 s2null i false node.next csp cwas cstr ccnt cnset crm ceps g
  | .bkt bi =>
    if cwas == Int.ofNat gp then
      -- rest of MCCE; checkspin:
      if Int.ofNat s1 ≥ cstr then
        nfaWalk k wc s s1 s2 s2null i true node.next csp cwas cstr ccnt cnset crm ceps g
      else g.park k gp csp cwas cstr ccnt cnset crm
    else
      let r := (k.bkts[bi]!).exec k.env wc k.subject s
      if r < 0 then g
      else if r == 0 then g.park k node.next csp cwas cstr ccnt cnset crm  -- only matched wc
      else
        -- spin: mkstck(np, cp, gp); stay here until reach past s+n
        let g := if cwas == uninit then { g with ub := true } else g
        if cwas != null && !(cwas == uninit && k.uninitNull) then
          let g := g.pushFrame csp cwas cstr ccnt
          g.park k gp g.lastFrame (Int.ofNat gp) (Int.ofNat s + r) 0 cnset crm
        else
          g.park k gp csp (Int.ofNat gp) (Int.ofNat s + r) 0 cnset crm
  | .ref n =>
    if cwas == Int.ofNat gp then
      -- rest of matched string; checkspin:
      if Int.ofNat s1 ≥ cstr then
        nfaWalk k wc s s1 s2 s2null i true node.next csp cwas cstr ccnt cnset crm ceps g
      else g.park k gp csp cwas cstr ccnt cnset crm
    else if n ≥ cnset then g
    else
      let eo := crm[2 * n + 1]!
      if eo < 0 then g
      else
        let so := crm[2 * n]!
        let len := eo - so
        if len == 0 then
          nfaWalk k wc s s1 s2 s2null i false node.next csp cwas cstr ccnt cnset crm ceps g
        else if !casecmp k.env k.icase k.subject s1 so.toNat len.toNat then g
        else
          let d := Int.ofNat (s - s1)
          if d ≥ len then g.park k node.next csp cwas cstr ccnt cnset crm
          else
            -- spin with n = len - d
            let g := if cwas == uninit then { g with ub := true } else g
            if cwas != null && !(cwas == uninit && k.uninitNull) then
              let g := g.pushFrame csp cwas cstr ccnt
              g.park k gp g.lastFrame (Int.ofNat gp) (Int.ofNat s + (len - d)) 0 cnset crm
            else
              g.park k gp csp (Int.ofNat gp) (Int.ofNat s + (len - d)) 0 cnset crm
  | .endN => g.finish k cnset crm
  | .nop => nfaWalk k wc s s1 s2 s2null i false node.next csp cwas cstr ccnt cnset crm ceps g
  | .brace .. | .mtor =>
    let isBrace := match node.op with | .brace .. => true | _ => false
    let lo := match node.op with | .brace l _ => l | _ => 0
    let hi := match node.op with | .brace _ h => h | _ => 0
    -- case ROP_BRACE: gp = gp->next; goto mtor;
    let m := if isBrace then node.next else gp
    let mnode := k.nodes[m]!
    let mI := Int.ofNat m
    let first := cwas != mI
    if !first && cstr == Int.ofNat s then
      -- spinning
      nfaWalk k wc s s1 s2 s2null i true mnode.next csp cwas cstr ccnt cnset crm ceps g
    else
      -- first time: mkstck(np, cp, gp)
      let g := if first && cwas == uninit then { g with ub := true } else g
      let doPush := first && cwas != null && !(cwas == uninit && k.uninitNull)
      let g := if doPush then g.pushFrame csp cwas cstr ccnt else g
      let csp := if doPush then g.lastFrame else csp
      let ccnt := if first then 0 else ccnt
      let cstr := Int.ofNat s
      if isBrace && ccnt ≥ hi then
        nfaWalk k wc s s1 s2 s2null i true mnode.next csp mI cstr ccnt cnset crm ceps g
      else
        let ccnt := if isBrace then ccnt + 1 else ccnt
        if isBrace && ccnt ≤ lo then
          -- a mandatory iteration: same context, into the body
          nfaWalk k wc s s1 s2 s2null i false mnode.alt csp mI cstr ccnt cnset crm ceps g
        else
          let ccnt := if isBrace && ccnt > BRACE_MAX then BRACE_MAX else ccnt
          let g := g.fork k i mnode.alt csp mI cstr ccnt cnset crm (ceps + 1)
          if g.stop != 0 then g
          else nfaWalk k wc s s1 s2 s2null i true mnode.next csp mI cstr ccnt cnset crm ceps g

/-- "Walk the current Contexts list, trying each" (regnfa.c:659): contexts
appended while walking are walked too. -/
partial def nfaRunCur (k : NfaK) (wc : WChar) (s s1 s2 : Nat) (s2null : Bool) (i : Nat)
    (g : NfaG) : NfaG :=
  if g.stop != 0 || i ≥ g.cur.size then g
  else if k.intr i then { g with stop := 3 }
  else
    let { pool, cur, step, stepIdx, best, rmso, ub, stop, lastFrame } := g
    let cp := cur[i]!
    let cur := cur.set! i default
    let g : NfaG := { pool, cur, step, stepIdx, best, rmso, ub, stop, lastFrame }
    let { gp, sp, wasgp, str, cnt, nset, rm, eps } := cp
    let g := nfaWalk k wc s s1 s2 s2null (i + 1) false gp sp wasgp str cnt nset rm eps g
    nfaRunCur k wc s s1 s2 s2null (i + 1) g

/-! ### Start filters (no C counterpart)

Two shortcuts that skip work whose outcome is known, with the same results:

* **`beg` scan.**  With an empty context list and a literal `beg`, the
  outer loop only steps over characters other than `beg` and NUL; in a
  single-byte locale (every character is one byte, `Env.nextc` returns it
  unchanged) `skipBeg` finds the next stop in one byte loop, otherwise
  `skipStartMb` steps with `Env.nextc` like the outer loop; the outer loop
  resumes there with the offsets the stepping would leave (`s1` = the
  character before).  A
  `beg` byte whose fresh context the prefix filter below would not start is
  stepped over the same way (`skipStart`).
* **Literal prefix** (not with `REG_ICASE`).  `litPrefix` is the sequence of
  `lit` operands on the path from the entry node through `lp`/`rp`/`nop`/`lit`
  nodes only.  A fresh context started at a position where the subject does
  not continue with that sequence (compared as the `lit` case of `nfaWalk`
  does) dies on the mismatching `lit` without having forked, finished,
  pushed or released a frame, or set `ub`: it is not started.  Its absence
  changes nothing else: a context that it could have been merged with
  (`park`, same node at the same position) walks the same nodes over the same
  characters and dies at the same place, and the other contexts keep their
  relative order.  The only difference is the number of live contexts seen by
  `ctxLimit` (the stand-in for the reference's `malloc` failure), which is
  smaller by the number of such doomed contexts (and whatever is done per
  walked context happens less often).  With an empty list and the remaining
  positions, the `beg` test of the outer loop applies sooner;
  `beg`, when it is a literal, is the first operand of the prefix (`firstop`
  follows the same `lp` nesting), so those positions start doomed contexts
  as well.  That needs the exact comparison: with `REG_ICASE` the `lit` case
  also accepts the other case of `beg`, which the `beg` test does not (a
  context surviving at such a position in the reference only because a doomed
  one kept the list non-empty), hence no prefix filter then. -/

/-- Offset of the next byte at or after `j` that is `b` or NUL (or the end). -/
partial def skipBeg (subject : ByteArray) (b : UInt8) (j : Nat) : Nat :=
  let c := cget subject j
  if c == b || c == 0 then j else skipBeg subject b (j + 1)

/-- Does the subject continue at the current character `wc` (whose
successor is at `s`) with `pre[j ..]`, compared as `nfaWalk`'s `lit` case? -/
partial def prefixOk (k : NfaK) (pre : Array WChar) (j : Nat) (wc : WChar) (s : Nat) : Bool :=
  if h : j < pre.size then
    let op := pre[j]
    if op == wc || (k.icase && op == k.env.toLower wc) then
      if j + 1 < pre.size then
        let (wc', s') := k.env.nextc k.subject s
        prefixOk k pre (j + 1) wc' s'
      else true
    else false
  else true

/-- The `beg` scan from `s` with an empty context list (single-byte locale,
literal `beg` = `b`): the first offset that is NUL (or the end) or `b` where
a fresh context would not be doomed by the literal prefix.  The positions
before it are either other bytes (skipped by the `beg` test) or `b` with a
doomed context (the iteration starts nothing, walks nothing and swaps two
empty lists). -/
partial def skipStart (k : NfaK) (pre : Array WChar) (b : UInt8) (s : Nat) : Nat :=
  let j := skipBeg k.subject b s
  if cget k.subject j == b && !k.icase && !prefixOk k pre 0 (Int.ofNat b.toNat) (j + 1) then
    skipStart k pre b (j + 1)
  else j

/-- `skipStart` for any locale, stepping with `Env.nextc` as the outer loop
does from the character at `s`: 0 if that character already is NUL or `beg`
with a fresh context not doomed by the prefix, else 1 + the offset of the
last character stepped over (the next one is the stop). -/
partial def skipStartMb (k : NfaK) (pre : Array WChar) (beg : WChar) (last s : Nat) : Nat :=
  let (wc, s') := k.env.nextc k.subject s
  if wc == 0 then last
  else if wc != beg || (!k.icase && !prefixOk k pre 0 wc s') then
    skipStartMb k pre beg (s + 1) s'
  else last

/-- The outer loop of regnfa.c:598 `libuxre_regnfaexec`: one iteration per
character of the string (`s1`: the previous character's offset, `s1null`:
there was none; `s`: the scan position).  `pre` is `NfaProg.pre` (see the
start filters above). -/
partial def nfaMain (k : NfaK) (beg : Int) (entry : Nat) (rm0 : Array Int) (pre : Array WChar)
    (s1 : Nat) (s1null : Bool) (s : Nat) (g : NfaG) : NfaResult × NfaG :=
  let j := if g.cur.isEmpty && k.env.mbCurMax == 1 && 0 < beg && beg < 256 then
      skipStart k pre beg.toNat.toUInt8 s
    else s
  if j != s then
    nfaMain k beg entry rm0 pre (j - 1) false j g
  else
  let r := if g.cur.isEmpty && k.env.mbCurMax != 1 && 0 < beg then skipStartMb k pre beg 0 s
    else 0
  if r != 0 then
    nfaMain k beg entry rm0 pre (r - 1) false (k.env.nextc k.subject (r - 1)).2 g
  else
  /- Get next character from string.  If the engine proper hasn't started
     and the engine requires a particular character to start and this
     character isn't it, try the next one. -/
  let s2 := s1
  let s2null := s1null
  let s1 := s
  let (wc, s) := k.env.nextc k.subject s
  if g.cur.isEmpty && beg != wc && beg != 0 && !(beg == OP_BOL && s2null && !k.notbol) then
    if beg == OP_BOL || wc == 0 then (.noMatch, g)
    else nfaMain k beg entry rm0 pre s1 false s g
  else
    /- Start the engine by inserting a fresh initial context if there's no
       known match as yet (unless it is doomed by the literal prefix). -/
    let g :=
      if g.rmso < 0 && (k.icase || prefixOk k pre 0 wc s) then
        let { pool, cur, step, stepIdx, best, rmso, ub, stop, lastFrame } := g
        { pool, cur := cur.push { gp := entry, rm := rm0 }, step, stepIdx, best, rmso, ub, stop,
          lastFrame }
      else g
    let g := nfaRunCur k wc s s1 s2 s2null 0 g
    if g.stop == 1 then (.matched #[], g)
    else if g.stop == 2 then (.espace, g)
    else if g.stop == 3 then (.interrupted, g)
    else if wc == 0 then
      -- the input string has been entirely scanned
      (if g.rmso ≥ 0 then .matched g.best else .noMatch, g)
    else
      -- make the next step list current for the next character
      let { pool, cur := _, step, stepIdx, best, rmso, ub, stop, lastFrame } := g
      let g : NfaG := { pool, cur := step, step := #[], stepIdx := if k.dedup then {} else stepIdx,
                        best, rmso, ub, stop, lastFrame }
      if g.cur.isEmpty && g.rmso ≥ 0 then (.matched g.best, g)
      else nfaMain k beg entry rm0 pre s1 false s g

/-- regnfa.c:598 `libuxre_regnfaexec` on the string `subject[start ..]`.

`uninitNull` selects how a never-written frame's `wasgp` behaves in the one
place where it matters, the test `cp->wasgp != 0` of `mkstck`: `false` — a
non-null garbage pointer; `true` — a null pointer.  The third component of
the result tells whether that test was ever made on such a value (the
reference's answer then depends on uninitialised memory). -/
def nfaExec (env : Env) (bkts : Array Bracket) (prog : NfaProg) (icase : Bool) (pool : Pool)
    (subject : ByteArray) (start nmatch : Nat) (notbol uninitNull : Bool)
    (intr : Nat → Bool := fun _ => false) :
    NfaResult × Pool × Bool :=
  let used := max nmatch prog.rmmin
  let k : NfaK :=
    { env, bkts, nodes := prog.nodes, subject, icase, notbol, uninitNull, dedup := prog.dedup,
      used, nmatch, nnodes := prog.nodes.size, epsLimit := 4 * prog.nodes.size + 64, intr }
  if 0 < prog.beg &&
      (if env.mbCurMax == 1 then
        prog.beg < 256 && cget subject (skipStart k prog.pre prog.beg.toNat.toUInt8 start) == 0
      else
        let r := skipStartMb k prog.pre prog.beg 0 start
        let j := if r == 0 then start else (env.nextc subject (r - 1)).2
        (env.nextc subject j).1 == 0) then
    -- the `beg` scan reaches the end without starting a context: `nfaMain`
    -- would return `.noMatch` with the state unchanged
    (.noMatch, pool.relink, false)
  else
  let g : NfaG :=
    { pool, cur := #[], step := #[], stepIdx := {}, best := #[], rmso := -1, ub := false,
      stop := 0, lastFrame := null }
  let (r, g) := nfaMain k prog.beg prog.entry (Array.replicate (2 * used) (-1)) prog.pre start
    true start g
  let res := match r with
    | .matched rm => NfaResult.matched (rm.extract 0 (2 * nmatch))
    | r => r
  (res, g.pool.relink, g.ub)

end Vi.Regex
