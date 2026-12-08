/-
`Vi.Regex` — the pattern parser: a port of libuxre `regparse.c` (`lex`,
`leaf`, `post`, `cat`, `alt`, `libuxre_regparse`) for the `regcomp` flags ex
uses (`REG_ANGLES | REG_BKTESCAPE | REG_BADRANGE`, optionally `REG_ICASE`):
basic regular expressions with `\( \)`, `\{m,n\}`, back-references, `\<`,
`\>` and "auto-quoting" of misplaced `*`.

Not ported because no flag ex passes can reach it: `REG_PARENS`, `REG_OR`,
`REG_PLUS`, `REG_QUEST`, `REG_BRACES`, `REG_NOBRACES`, `REG_ANCHORS`,
`REG_ADDITIVE`, `REG_NLALT`, `REG_NEWLINE`, `REG_ESCNL`, `REG_ESCSEQ`,
`REG_OLDESC`, `REG_NOBACKREF`, `REG_NOAUTOQUOTE`, `REG_MTPARENBAD`,
`REG_MTPARENFAIL` (the corresponding branches of `lex`/`leaf`).
-/
import CODE.Vi.Core.Regex.Bracket

namespace Vi.Regex

/-- re.h:118 `Tree` — the parse tree.  Leaves carry what `tp->op` and
`tp->right.info` carry in C. -/
inductive Tree where
  /-- `op >= 0`: match this wide character (0 is possible, see `lex`). -/
  | lit (wc : WChar)
  /-- `ROP_BOL` — `^` anchor. -/
  | bol
  /-- `ROP_EOL` — `$` anchor. -/
  | eol
  /-- `ROP_ANYCH` — `.`. -/
  | any
  /-- `ROP_LT` — `\<`. -/
  | lt
  /-- `ROP_GT` — `\>`. -/
  | gt
  /-- `ROP_EMPTY` — empty string (`\(\)` and `x\{0\}`). -/
  | empty
  /-- `ROP_END` — final (added). -/
  | endT
  /-- `ROP_BKT` — `[...]`; index into the bracket table. -/
  | bkt (idx : Nat)
  /-- `ROP_REF` — `\digit`. -/
  | ref (n : Nat)
  /-- `ROP_CAT`. -/
  | cat (l r : Tree)
  /-- `ROP_OR` — only created by the DFA's `REG_ICASE` rewrite. -/
  | alt (l r : Tree)
  /-- `ROP_STAR`. -/
  | star (t : Tree)
  /-- `ROP_PLUS` (`\{1,\}`). -/
  | plus (t : Tree)
  /-- `ROP_QUEST` (`\{0,1\}`). -/
  | quest (t : Tree)
  /-- `ROP_BRACE` with `num[0]`, `num[1]` (`BRACE_INF` = no upper bound). -/
  | brace (t : Tree) (lo hi : Nat)
  /-- `ROP_LP` — group number `n` (0 is the whole expression). -/
  | lp (t : Tree) (n : Nat)
  deriving Inhabited

/-- Tokens of `lex` (`lxp->tok` together with `lxp->info`). -/
inductive Tok where
  | lit (wc : WChar)
  | lp
  | rp
  /-- `ROP_STAR`; `fromBrace` records `lxp->pat[-1] == '}'` (it came from
  `\{0,\}` and is not subject to auto-quoting). -/
  | star (fromBrace : Bool)
  /-- `ROP_PLUS` (only from `\{1,\}`). -/
  | plus
  /-- `ROP_QUEST` (only from `\{0,1\}`). -/
  | quest
  | brace (lo hi : Nat)
  /-- `ROP_NOP` — `\{1,1\}`. -/
  | nop
  /-- `ROP_EMPTY` — `\{0,0\}`. -/
  | empty
  | bol
  | eol
  | any
  | bkt (idx : Nat)
  | lt
  | gt
  | ref (n : Nat)
  | endT
  /-- `ROP_OR` — only the initial value of `lxp->tok` ("enables ^ as anchor"). -/
  | orT
  deriving Inhabited

/-- re.h:103 `Lex` — lexical context while parsing. -/
structure Lex where
  /-- The pattern; read as a C string (NUL at and after the end). -/
  p : ByteArray
  /-- `lxp->pat` as an offset into `p`. -/
  pat : Nat := 0
  env : Env
  icase : Bool
  angles : Bool
  bktescape : Bool
  badrange : Bool
  /-- `lxp->flags & REG_NFA`. -/
  nfa : Bool := false
  tok : Tok := .orT
  /-- `lxp->clist`: group `i + 1` is closed (available to `\digit`). -/
  clist : Array Bool := #[]
  maxref : Nat := 0
  nleft : Nat := 0
  nright : Nat := 0
  /-- The `Bracket` objects, in order of appearance. -/
  bkts : Array Bracket := #[]

abbrev ParseM := StateT Lex (Except Nat)

@[inline] private def isdigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- regparse.c:372-447 the `interval:` part of `lex`: `lxp->pat` is just
after `\{`. -/
private def lexInterval : ParseM Tok := do
  let lx ← get
  let p := lx.p
  let mut pat := lx.pat
  -- `badbr:` REG_BADBR, or REG_EBRACE if the pattern ends here
  let badbr (pat : Nat) : ParseM Tok :=
    throw (if cget p pat == 0 then REG_EBRACE else REG_BADBR)
  if !isdigit (cget p pat) then
    return (← badbr pat)
  let mut num := (cget p pat).toNat - 48
  pat := pat + 1
  while isdigit (cget p pat) do
    num := num * 10 + ((cget p pat).toNat - 48)
    if num > BRACE_MAX then
      return (← badbr pat)
    pat := pat + 1
  let lo := num
  let mut hi := num
  if cget p pat == 44 then  -- ','
    hi := BRACE_INF
    pat := pat + 1
    if isdigit (cget p pat) then
      num := (cget p pat).toNat - 48
      pat := pat + 1
      while isdigit (cget p pat) do
        num := num * 10 + ((cget p pat).toNat - 48)
        if num > BRACE_MAX then
          return (← badbr pat)
        pat := pat + 1
      if num < lo then
        return (← badbr pat)
      hi := num
  if cget p pat != 92 then  -- '\\'
    return (← badbr pat)
  pat := pat + 1
  if cget p pat != 125 then  -- '}'
    return (← badbr pat)
  pat := pat + 1
  -- Replace interval with simpler equivalents where possible.
  let mut tok := Tok.brace lo hi
  let mut nfa := lx.nfa
  if hi ≤ 1 then
    if lo == 1 then tok := .nop
    else if hi == 0 then tok := .empty
    else tok := .quest
  else if hi == BRACE_INF then
    if lo == 0 then tok := .star true
    else if lo == 1 then tok := .plus
    else if lo > BRACE_DFAMAX then nfa := true
  else if hi > BRACE_DFAMAX then
    nfa := true
  set { lx with pat := pat, nfa := nfa }
  return tok

/-- `backref:` (regparse.c:489). -/
private def lexBackref (num : Nat) : ParseM Tok := do
  let lx ← get
  if num > lx.nleft || !(lx.clist.getD (num - 1) false) then
    throw REG_ESUBREG
  set { lx with maxref := max lx.maxref num, nfa := true }
  return .ref num

/-- The `default:` case of `lex` (regparse.c:603): an ordinary character,
decoded and lower-cased under `REG_ICASE`.  `first` is the byte already
consumed at `lx.pat - 1`. -/
private def lexOrdinary (first : UInt8) : ParseM Tok := do
  let lx ← get
  let mut wc : WChar := Int.ofNat first.toNat
  if !lx.env.isOneByte first then
    let (w, n) := lx.env.mb2wc lx.p (lx.pat - 1)
    wc := w
    if n > 0 then
      set { lx with pat := lx.pat + n.toNat }
    else if n < 0 then
      throw REG_ILLSEQ
  if lx.icase then
    wc := lx.env.toLower wc
  return .lit wc

/-- regparse.c:96 `lex` — fetch the next token into `lxp->tok`. -/
def lex : ParseM Unit := do
  let lx ← get
  let p := lx.p
  let c := cget p lx.pat
  if c == 0 then
    -- `lxp->pat--`: continue to report ROP_END
    set { lx with tok := Tok.endT }
    return
  set { lx with pat := lx.pat + 1 }
  let tok ← (do
    if c == 46 then  -- '.'
      return Tok.any
    else if c == 42 then  -- '*'
      return Tok.star false
    else if c == 94 then  -- '^'
      -- an anchor only at the very beginning (lxp->tok is initially ROP_OR)
      return (match lx.tok with | .orT => Tok.bol | _ => Tok.lit 94)
    else if c == 36 then  -- '$'
      -- an anchor only just before the pattern end
      return (if cget p (lx.pat + 1) == 0 then Tok.eol else Tok.lit 36)
    else if c == 91 then  -- '['
      let neg := cget p (lx.pat + 1) == 94
      let start := if neg then lx.pat + 2 else lx.pat + 1
      match Bracket.comp lx.env p start neg lx.icase lx.badrange lx.bktescape with
      | .error e => throw e
      | .ok (b, aft) =>
        modify fun lx => { lx with pat := aft, bkts := lx.bkts.push b }
        return Tok.bkt lx.bkts.size
    else if c == 92 then  -- '\\'
      let d := cget p (lx.pat + 1)
      if d == 0 then
        throw REG_EESCAPE
      modify fun lx => { lx with pat := lx.pat + 1 }
      if d == 60 && lx.angles then  -- '<'
        modify fun lx => { lx with nfa := true }
        return Tok.lt
      else if d == 62 && lx.angles then  -- '>'
        modify fun lx => { lx with nfa := true }
        return Tok.gt
      else if d == 60 || d == 62 then
        return Tok.lit (Int.ofNat d.toNat)
      else if d == 40 then  -- '('
        modify fun lx => { lx with clist := lx.clist.push false, nleft := lx.nleft + 1 }
        return Tok.lp
      else if d == 41 then  -- ')'
        let lx ← get
        if lx.nright + 1 > lx.nleft then
          throw REG_EPAREN
        -- the group being closed is the highest numbered as-yet-unclosed one
        let mut num := lx.nleft
        let mut cl := lx.clist
        while num > 0 do
          num := num - 1
          if !cl[num]! then
            cl := cl.set! num true
            break
        set { lx with nright := lx.nright + 1, clist := cl }
        return Tok.rp
      else if d == 123 then  -- '{'
        lexInterval
      else if 49 ≤ d && d ≤ 57 then  -- '1'..'9'
        lexBackref (d.toNat - 48)
      else if d == 48 then  -- '0'
        let lx ← get
        let pat := lx.pat
        if isdigit (cget p pat) then
          -- "This loop ignores wraparounds" (`num` is a `size_t`)
          let mut num := (cget p pat).toNat - 48
          let mut q := pat + 1
          while isdigit (cget p q) do
            num := (num * 10 + ((cget p q).toNat - 48)) % 18446744073709551616
            q := q + 1
          if num != 0 then
            set { lx with pat := q }
            lexBackref num
          else
            -- `lxp->pat -= n`: back to the first digit; the token is the
            -- byte that ended the digits (regparse.c:540, `wc` is not reset)
            return Tok.lit (Int.ofNat (cget p q).toNat)
        else
          return Tok.lit 48
      else if d == 97 || d == 98 || d == 102 || d == 110 || d == 114 || d == 116 || d == 118
          || d == 120 then
        -- a b f n r t v x: `goto out` without the REG_ICASE mapping (all lower case)
        return Tok.lit (Int.ofNat d.toNat)
      else
        lexOrdinary d
    else
      -- ( ) + ? | { and newline are ordinary without their flags
      lexOrdinary c)
  modify fun lx => { lx with tok := tok }

/-- regparse.c:669 `leaf` for `ROP_BOL`, `ROP_EOL`, `ROP_LT`, `ROP_GT`: look
ahead for what would have been taken to be postfix operators. -/
private def anchor (t : Tree) : ParseM Tree := do
  lex
  let lx ← get
  match lx.tok with
  | .star false => set { lx with tok := Tok.lit 42 }
  | .star true | .plus | .quest | .brace .. | .empty | .nop => throw REG_BADRPT
  | _ => pure ()
  return t

mutual

/-- regparse.c:627 `leaf`.  On return `lxp->tok` is the token after the leaf. -/
partial def leaf : ParseM Tree := do
  let lx ← get
  match lx.tok with
  | .lit wc =>
    lex
    return .lit wc
  | .star false =>
    -- auto-quote: `tp->op = lxp->pat[-1]`
    lex
    return .lit 42
  | .star true | .plus | .quest | .brace .. | .empty | .nop =>
    throw REG_BADRPT
  | .any =>
    lex
    return .any
  | .bol => anchor .bol
  | .eol => anchor .eol
  | .lt => anchor .lt
  | .gt => anchor .gt
  | .bkt i =>
    lex
    return .bkt i
  | .ref n =>
    lex
    return .ref n
  | .lp =>
    let sub := lx.nleft
    lex
    let lx ← get
    let child ← (match lx.tok with
      | .rp => pure Tree.empty  -- empty parens
      | _ => do
        let t ← (try cat catch e => do
          -- `if (lxp->err == REG_BADPAT) goto parenerr;`
          let lx ← get
          if e == REG_BADPAT && lx.nleft != lx.nright then
            throw REG_EPAREN
          throw e)
        let lx ← get
        match lx.tok with
        | .rp => pure t
        | _ => throw (if lx.nleft != lx.nright then REG_EPAREN else REG_BADPAT))
    lex
    return .lp child sub
  | .rp | .endT | .orT =>
    throw REG_BADPAT

/-- regparse.c:749 `post`. -/
partial def post : ParseM Tree := do
  let lp ← leaf
  let lx ← get
  match lx.tok with
  | .empty =>
    -- this was {0,0}: the operand is dropped
    lex
    return .empty
  | .brace lo hi =>
    lex
    return .brace lp lo hi
  | .star _ =>
    lex
    return .star lp
  | .plus =>
    lex
    return .plus lp
  | .quest =>
    lex
    return .quest lp
  | .nop =>
    -- this was {1,1}
    lex
    return lp
  | _ => return lp

/-- regparse.c:786 `cat` (and `alt`, regparse.c:812: there is no alternation
operator in this configuration). -/
partial def cat : ParseM Tree := do
  let mut lp ← post
  repeat
    let lx ← get
    match lx.tok with
    | .orT | .rp | .endT => break
    | _ =>
      let rp ← post
      lp := .cat lp rp
  return lp

end

/-- Result of `regparse`. -/
structure Parsed where
  /-- `CAT(LP 0 (re), END)`. -/
  tree : Tree
  /-- `lex.nleft` (`re_nsub`). -/
  nsub : Nat
  maxref : Nat
  /-- `lex.flags & REG_NFA`: the pattern insists on the NFA. -/
  nfa : Bool
  bkts : Array Bracket

/-- regparse.c:838 `libuxre_regparse`. -/
def regparse (env : Env) (pattern : ByteArray) (cflags : Nat) : Except Nat Parsed :=
  let lx : Lex :=
    { p := pattern, env := env
      icase := cflags &&& REG_ICASE != 0
      angles := cflags &&& REG_ANGLES != 0
      bktescape := cflags &&& REG_BKTESCAPE != 0
      badrange := cflags &&& REG_BADRANGE != 0 }
  let run : ParseM Tree := do
    lex
    let lx ← get
    match lx.tok with
    | .endT => throw REG_NOPAT
    | _ => pure ()
    cat
  match run.run lx with
  | .error e => .error e
  | .ok (t, lx) =>
    .ok { tree := .cat (.lp t 0) .endT, nsub := lx.nleft, maxref := lx.maxref, nfa := lx.nfa,
          bkts := lx.bkts }

end Vi.Regex
