import Yuta.Surface.Wasm

/-! UK-H63 (an experiment, nothing is proved). **Many steps of a recursion on a row of
bytes at once.** Nothing here knows an array or an operation on one.

A step that comes back to the same function, and only counts, can be done `n` times by
adding `n` times (`leap`). A step that puts the byte that it read before the result
of the rest can be done `n` times by one copy (`spread`). `n` is how long the tests on
the way stay the same: up to a byte, up to 0 of a counter, up to the end.

Both change only bodies that `Fn.tidy` made, so `Compile.eval` is as it was. -/
namespace Surface.Wasm.IR

abbrev Shapes := List (String × List (List Kind))

inductive Role where
  | entry | internal | recursive | closure
  deriving Repr, BEq, Inhabited

structure Sig where
  args : List Kind := []
  result : List Kind := []
  role : Role := .internal
  captures : List Kind := []
  deriving Repr, Inhabited

inductive Mode where
  | own | borrow
  deriving BEq, Inhabited, Repr

def Kind.mode : Kind → Mode
  | .data _ true => .own
  | _ => .borrow

def Kind.root : Kind → Option String
  | .data k true => some k
  | _ => none

inductive Input where
  | word (x : Operand)
  | widen (x : Operand)
  deriving BEq, Repr

def Input.erase : Input → Operand
  | .word x | .widen x => x

/-- The numeric expansion of one row selector. It is shared by emission
and checking. Optimizers use RowMatch directly. -/
def selectorCode (first : Nat) (a e : Operand) : List Exp :=
  [.bin .ne a e, .bin .ne a e, .bin .ne e (.const 0),
   .bin .and (.var (first+1)) (.var (first+2)),
   .bin .add (.var first) (.var (first+3))]

structure RowMatch where
  first : Nat
  selector : Operand
  start : Operand
  stop : Operand
  exclusive : Bool
  cell : Nat
  piece : Nat
  deriving Repr, Inhabited

structure Info where
  locals : List (Nat × Kind) := []
  arithmetic : List (Nat × Input × Input) := []
  tables : List (Nat × Nat × Nat) := []
  calls : List (Operand × Sig) := []
  unpack : Bool := false
  matchesData : List (Nat × String) := []
  fields : List (Nat × Nat × Nat × Nat) := []
  joins : List (Nat × Kind) := []
  /-- An absent component of a dependent join has no value on this arm. -/
  padding : List (Nat × Nat) := []
  widened : List Nat := []
  cells : List (Nat × String × Nat × Nat) := []
  closures : List (Nat × Nat) := []
  sig : Sig := {}
  /-- Selector, beginning, end and permission to return the opened byte. -/
  rows : List RowMatch := []
  deriving Repr, Inhabited

end Surface.Wasm.IR
namespace Surface.Wasm.Rows

abbrev Defs := List (Nat × Exp)

def _root_.Surface.Wasm.Operand.def? (d : Defs) : Operand → Option Exp
  | .var i => d.lookup i
  | _ => none

/-! ### A row that is there already -/

/-- What is computed so far, and the opened bytes that were given away. The byte of a
row that is opened is free, but only once: another row can lie right behind it, so
what `near` checks when it runs does not say whose byte it is. -/
structure Opened where
  views : List IR.RowMatch := []
  opened : List IR.RowMatch := []
  given : List Operand := []

def Opened.advance (s : Opened) (v : Nat) : Opened :=
  match s.views.find? (fun r => r.piece+1 == v) with
  | some r => {s with opened := r::s.opened}
  | none => s

mutual
/-- A byte that was read is put back where it is, and `near` hears which byte is free. -/
def back (s : Opened) : List Ins → List Ins × Opened
  | [] => ([],s)
  | i::is =>
    let (here,s) := backOne s i
    let (more,s) := back s is
    (here ++ more,s)
def backOne (s : Opened) : Ins → List Ins × Opened
  | .set v e =>
    ([.set v e],s.advance v)
  | .call [p,q] id (x::a::e::more) =>
    let near := id == Helper.near.id
    if near || id == Helper.cons.id then
      let same := s.opened.find? fun r =>
        x == .var r.piece && a == .var (r.piece+1) && e == r.stop &&
        (!r.exclusive || !s.given.contains r.start)
      match same with
      | some r => ([.set p (.bin .add r.start (.const 0)),.set q (.bin .add e (.const 0))],{s with given := s.given.insert r.start})
      | none =>
        let free := if near then (s.opened.find? fun r =>
          r.exclusive && !s.given.contains r.start).map (·.start) else none
        ([.call [p,q] id (if near then [x,a,e,free.getD (.const 0)] else [x,a,e])],{s with given := free.toList ++ s.given})
    else ([.call [p,q] id (x::a::e::more)],s)
  | .switch w cs ds =>
    let (cs,given) := backCases s cs
    ([.switch w cs ds],{s with given})
  | i => ([i],s)
/-- What is given away in one case is given away after all of them. -/
def backCases (s : Opened) : List (List Ins × List Operand) → List (List Ins × List Operand) × List Operand
  | [] => ([],s.given)
  | (c,xs)::cs =>
    let (c,t) := back s c
    let (cs,given) := backCases s cs
    ((c,xs)::cs,(t.given ++ given).eraseDups)
end

/-- Restore opened rows along the selected path, including the last block. -/
def backLast (depth : Nat) (d : Opened) (code : List Ins) (e : Last) : List Ins × Last :=
  match depth with
  | 0 => (code,e)
  | depth+1 =>
    let (code,d) := back d code
    match e with
    | .switch w cs => (code,.switch w (cs.map fun (c,e) => backLast depth d c e))
    | e => (code,e)

/-! ### Check the operands before restoring opened heads -/
namespace Audit

def advance (s : Opened) : Ins → Opened
  | .set v _ => s.advance v
  | _ => s

def apart (s : Opened) : Ins → Bool
  | .set v (.bin .step p (.const 1)) =>
    s.views.any fun r => r.piece+1 == v && r.start == p && r.exclusive
  | .call [_,_] i (x::a::e::_) =>
    if i != Helper.near.id && i != Helper.cons.id then true else
    let taken := fun p => s.opened.any fun r => r.exclusive && r.start == p
    s.opened.all fun r =>
      x != .var r.piece || a != .var (r.piece+1) || (!taken e && (r.exclusive || !taken r.start))
  | _ => true

-- A handoff must be introduced by this pass.
def clean : Ins → Bool
  | .set _ (.bin .add _ (.const 0)) => false
  | .call _ i [_,_,_,p] => i != Helper.near.id || p == .const 0
  | _ => true

mutual
def block (d : Opened) : List Ins → Bool
  | [] => true
  | i::is => clean i && apart d i && children d i && block (advance d i) is
def children (d : Opened) : Ins → Bool
  | .switch _ cs _ => arms d cs
  | _ => true
def arms (d : Opened) : List (List Ins × List Operand) → Bool
  | [] => true
  | (c,_)::cs => block d c && arms d cs
end

def checkLast (depth : Nat) (d : Opened) (code : List Ins) (t : Last) : Bool :=
  match depth with
  | 0 => true
  | k+1 => block d code &&
    match t with
    | .switch _ cs =>
      let d := code.foldl advance d
      cs.all fun (c,e) => checkLast k d c e
    | _ => true

end Audit

def audit (b : Body) (info : IR.Info := {}) := Audit.checkLast 1000 {views := info.rows} b.code b.last

def checkedBack (b : Body) (info : IR.Info := {}) : Body :=
  if audit b info then
    let (code,last) := backLast 1000 {views := info.rows} b.code b.last
    {b with code, last}
  else b

/-! ### How long the tests stay the same -/

/-- What is known when a test is computed: the byte at the start, a parameter, and
whether the counter is not 0. -/
structure Given where
  piece : Nat
  tables : List (Nat × Nat × Nat)
  byte : Option Nat := none
  param : Option (Nat × Nat) := none
  more : Option (Nat × Nat) := none

def lessOne := wordSize-1

mutual
/-- A test for all values that `Given` stands for. -/
def value (data : Tables) (d : Defs) (g : Given) : Nat → Operand → Option Nat
  | _,.const n => some n
  | 0,_ => none
  | depth+1,.var i =>
    if i == g.piece then g.byte else match g.param with
    | some (k,n) => if k == i then some n else valueOf data d g i depth (d.lookup i)
    | none => valueOf data d g i depth (d.lookup i)
def valueOf (data : Tables) (d : Defs) (g : Given) (dest : Nat) : Nat → Option Exp → Option Nat
  | 0,_ | _,none => none
  | depth+1,some e => match e with
    | .load8 p off => do
      guard (g.tables.lookup dest == some (off,1))
      match table data ((← value data d g depth p)+off) 1 with | .num n => some n | _ => none
    | .bin .ne (.var i) (.const 0) | .bin .ne (.const 0) (.var i) => match g.more with
      | some (k,n) => if k == i then some n else do Op.run .ne (← value data d g depth (.var i)) 0
      | none => do Op.run .ne (← value data d g depth (.var i)) 0
    | .bin .lt x (.var i) => match g.more with
      -- `k - 1 < k`, but for 0.
      | some (k,n) =>
        let down := x.def? d
        if k == i && (down == some (.bin .add (.const lessOne) (.var k)) || down == some (.bin .add (.var k) (.const lessOne))) then some n
        else do Op.run .lt (← value data d g depth x) (← value data d g depth (.var i))
      | none => do Op.run .lt (← value data d g depth x) (← value data d g depth (.var i))
    | .bin o x y => do o.run (← value data d g depth x) (← value data d g depth y)
    | _ => none
end

/-- When a test gives something else. -/
inductive Until where
  | bytes (xs : List Operand)
  | zero (k : Nat)
  /-- Never: it depends only on what does not change. So it is computed once: is
  `w`, with this code before it, the case `j` of `n`? -/
  | fixed (code : List Ins) (w : Operand) (j n : Nat)
  deriving Repr

/-- Code for `w` from the parameters that do not change, if that is all it needs. -/
def fixed? (d : Defs) (params : Nat) (steps : List Nat) : Nat → Operand → Option (List Ins)
  | _,.const _ => some []
  | 0,_ => none
  | depth+1,.var i => if i < params then if steps[i]? == some 0 then some [] else none else do
    let e ← d.lookup i
    unless e matches .bin .. | .tag _ do none
    return (← e.operands.mapM (fixed? d params steps depth)).flatten ++ [.set i e]

def until? (info : IR.Info) (data : Tables) (d : Defs) (params piece : Nat) (steps : List Nat) (w : Operand) (j n : Nat) : Option Until := do
  if let some code := fixed? d params steps 100 w then return .fixed code w j n
  -- With two cases, the second one is for all numbers but 0.
  if let .var k := w then if k < params && steps[k]? == some lessOne && n == 2 && inArm n j 1 then return .zero k
  let tables := info.tables
  let v := fun (g : Given) => (value data d g 100 w).map (inArm n j)
  let all := (List.range 256).map fun x => v {piece, tables, byte := some x}
  if all.all (·.isSome) then
    let stops := (List.range 256).filter fun x => all[x]? != some (some true)
    if stops.length ≤ 2 then return .bytes (stops.map .const) else none
  let ks := List.range params
  if let some k := ks.find? fun k => steps[k]? == some lessOne && v {piece, tables, more := some (k,1)} == some true
      && (v {piece, tables, more := some (k,0)}) == some false then return .zero k
  let k ← ks.find? fun k => info.sig.args[k]? == some .byte && steps[k]? == some 0 && (List.range 256).all fun x =>
    (List.range 256).all fun y => match v {piece, tables, byte := some x, param := some (k,y)} with
      | some hit => hit == (x != y)
      | none => false
  return .bytes [.var k]

/-! ### Ways through a step -/

/-- Code without calls and without new memory. -/
def pureOf : List Ins → Option Defs
  | [] => some []
  | .set _ (.make ..)::_ => none
  | .set v e::is => (· ++ [(v,e)]) <$> pureOf is
  | _ => none

/-- A way: the tests, what is computed, and at the end what is not pure any more. -/
structure Way where
  tests : List (Operand × Nat × Nat) := []
  defs : Defs := []
  tail : List Ins := []
  last : Last

def ways (depth : Nat) (code : List Ins) (e : Last) : List Way :=
  match depth with
  | 0 => []
  | depth+1 =>
    let start := code.takeWhile fun i => (pureOf [i]).isSome
    let d := (pureOf start).getD []
    let tail := code.drop start.length
    match tail,e with
    | [],.switch w cs => cs.zipIdx.flatMap fun ((c,e),j) =>
      (ways depth c e).map fun x => {x with tests := (w,j,cs.length)::x.tests, defs := x.defs ++ d}
    | _,_ => [{defs := d, tail, last := e}]

/-- A non-final case has exactly one preimage. The last case is an
upper interval, so replacing its selector by the case number can change it. -/
def singletonArm (n i : Nat) := inArm n i i && !inArm n i (i+1)

/-- What each parameter grows by when the call only counts. -/
def steps? (d : Defs) (tests : List (Operand × Nat × Nat)) (params : Nat) (xs : List Operand) : Option (List Nat) := do
  if xs.length != params then none
  xs.zipIdx.mapM fun (x,i) => if x == .var i || tests.any (fun (w,j,n) => w == .var i && singletonArm n j && x == .const j) then some 0 else match x.def? d with
    | some (.bin .add y (.const c)) | some (.bin .step y (.const c)) => if y == .var i then some c else none
    | some (.bin .sub y (.const c)) => if y == .var i then some ((wordSize-c) % wordSize) else none
    | _ => none

mutual
def renames (s : Names) : List Ins → List Ins
  | [] => []
  | i::is => rename s i::renames s is
def rename (s : Names) : Ins → Ins
  | .set v e => .set v (e.under s)
  | .call ds id xs => .call ds id (xs.map (·.under s))
  | .callPtr ds p xs => .callPtr ds (p.under s) (xs.map (·.under s))
  | .switch w cs ds => .switch (w.under s) (renameCases s cs) ds
def renameCases (s : Names) : List (List Ins × List Operand) → List (List Ins × List Operand)
  | [] => []
  | (c,xs)::cs => (renames s c,xs.map (·.under s))::renameCases s cs
end
mutual
def renameLast (s : Names) : Last → Last
  | .give xs => .give (xs.map (·.under s))
  | .call id xs => .call id (xs.map (·.under s))
  | .callPtr p xs => .callPtr (p.under s) (xs.map (·.under s))
  | .again xs => .again (xs.map (·.under s))
  | .switch w cs => .switch (w.under s) (renameEnds s cs)
def renameEnds (s : Names) : List (List Ins × Last) → List (List Ins × Last)
  | [] => []
  | (c,e)::cs => (renames s c,renameLast s e)::renameEnds s cs
end

/-- How many steps go the way: code that gives it, from the variable `next` on. -/
def count (locals : IR.Kinds) (names : Names) (a e next : Nat) (us : List Until) : Option (List Ins × Nat × Operand × IR.Kinds) := do
  let stops := (us.flatMap fun | .bytes xs => xs.map (·.under names) | _ => []).eraseDups
  let row := [(Operand.var a).under names,(Operand.var e).under names]
  let first ← match stops with
    | [] => some (Ins.call [next] Helper.rest.id row)
    | [x] => some (.call [next] Helper.scan.id (row ++ [x,x]))
    | [x,y] => some (.call [next] Helper.scan.id (row ++ [x,y]))
    | _ => none
  let mut code := [first]
  let mut n := next
  for k in (us.filterMap fun | .zero k => some k | _ => none).eraseDups do
    code := code ++ [.call [n+1] Helper.min.id [.var n,(Operand.var k).under names]]
    n := n+1
  let mut counts := (List.range (n+1-next)).map fun i => (next+i,IR.Kind.num)
  for u in us do
    if let .fixed c w j m := u then
      -- The original path still binds these locals. Copy the dependency
      -- graph into fresh slots, sharing repeated operands of this test.
      let mut subst := names
      let mut copied := []
      let mut dst := n+1
      for ins in c do
        let .set v e := ins | none
        if (subst.lookup v).isSome then continue
        let k ← locals.lookup v
        copied := Ins.set dst (e.under subst) :: copied
        counts := (dst,k)::counts
        subst := (v,.var dst)::subst
        dst := dst+1
      code := copied.reverse ++ [.switch (w.under subst) ((List.range m).map fun i => if i == j then (code,[.var n]) else ([],[.const 0])) [dst]]
      counts := (dst,.num)::counts
      n := dst
  return (code,n+1,.var n,counts)

/-- The parameters after `n` steps. -/
def after (old : Names) (n : Operand) (steps : List Nat) (alone : Bool) (a next : Nat) : List Ins × Nat × Names × IR.Kinds := Id.run do
  let mut code : List Ins := []
  let mut next := next
  let mut names := old
  let mut kinds : IR.Kinds := []
  for (c,i) in steps.zipIdx do
    if c == 0 then continue
    if c == 1 then code := code ++ [.set next (.bin (if alone && i == a then .step else .add) ((Operand.var i).under old) n)]
    else if c == lessOne then code := code ++ [.set next (.bin .sub ((Operand.var i).under old) n)]
    else
      code := code ++ [.set next (.bin .mul n (.const c)),.set (next+1) (.bin .add ((Operand.var i).under old) (.var next))]
      kinds := (next,.num)::kinds
      next := next+1
    -- A stepped counter no longer inherits a byte bound from its argument.
    kinds := (next,if i == a then .beginRow alone else .num)::kinds
    names := (i,.var next)::names
    next := next+1
  return (code,next,names,kinds)

/-- A cell has zero packed bytes. Adding even zero to its address is
undefined in the tree machine. Join unchanged and advanced parameters
before the next way, so the original body is emitted only once. -/
def advanceIfNonzero (old : Names) (n : Operand) (steps : List Nat) (alone : Bool) (a next : Nat) :
    List Ins × Nat × Names × IR.Kinds :=
  let (more,test,names,kinds) := after old n steps alone a next
  let moved := names.take (names.length - old.length)
  let ds := (List.range moved.length).map (test+1+·)
  let same := moved.map fun (i,_) => (Operand.var i).under old
  let cmp := IR.nonzero test n
  let code := [cmp.ins,
    .switch (.var test) [([],same),(more,moved.map Prod.snd)] ds]
  let joins := (ds.zip moved).map fun (d,i,_) =>
    (d,if i == a then IR.Kind.beginRow alone else .num)
  (code,test+1+ds.length,(moved.map Prod.fst).zip (ds.map .var) ++ old,cmp.decl::joins ++ kinds)

/-- Many steps at once, where a body allows it: first along each way back to the start,
or else along one way that puts a byte before a row that the rest gives. -/
def manyTyped (data : Tables) (id : Nat) (f : Body) (info : IR.Info := {}) : Body × IR.Kinds :=
  (go : Option (Body × IR.Kinds)).getD (f,info.locals)
where
  go := do
    let all := ways 20 f.code f.last
    -- The row that a way opened, the steps of a call, and when the way ends. The row
    -- can be opened before other tests or after them.
    let along := fun (way : Way) xs => do
      let steps ← steps? way.defs way.tests f.params xs
      way.tests.findSome? fun (row,j,n) => do
        let view ← info.rows.find? (·.selector == row)
        let .var a := view.start | none
        let .var z := view.stop | none
        guard (a < f.params && z < f.params)
        -- The selector of matched ranges over 0, 1, 2. Only 2 is contiguous.
        if !inArm n j 2 || inArm n j 1 || steps[a]? != some 1 || steps[z]? != some 0 then none
        let us ← (way.tests.filter (·.1 != row)).mapM fun (w,j,n) => until? info data way.defs f.params view.piece steps w j n
        return (a,z,steps,us,view.piece)
    let alone := fun (a : Nat) => info.sig.args[a]? == some (.beginRow true)
    let leaps := all.filterMap fun way => match way.tail,way.last with | [],.again xs => along way xs | _,_ => none
    if !leaps.isEmpty then
      let (code,next,names,kinds) := leaps.foldl (init := (([] : List Ins),f.locals,([] : Names),info.locals)) fun (code,next,names,kinds) (a,z,steps,us,_) =>
        match count info.locals names a z next us with
        | none => (code,next,names,kinds)
        | some (c,next,n,counts) =>
          let (more,next,names,decls) := advanceIfNonzero names n steps (alone a) a next
          (code ++ c ++ more,next,names,decls ++ counts ++ kinds)
      return ({f with locals := next, code := code ++ renames names f.code, last := renameLast names f.last},kinds)
    all.findSome? fun way => match way.tail,way.last with
      | [.call rs j xs,.call [p,q] h (x::r::t::_)],.give rets => do
        -- What else the rest gives is given as it is.
        let i ← (List.range rs.length).find? fun i => (rs.drop i).take 2 |>.map Operand.var |> (· == [r,t])
        let onto := fun (p q : Nat) => ((rs.set i p).set (i+1) q).map Operand.var
        if j != id || rets != onto p q then none
        if h != Helper.cons.id && h != Helper.near.id then none
        let (a,z,steps,us,piece) ← along way xs
        if x != .var piece then none
        let (code,next,n,counts) ← count info.locals [] a z f.locals us
        let (more,next,names,decls) := after [] n steps (alone a) a next
        let put := if h == Helper.near.id && !alone a then Helper.beforeNew else Helper.before
        let new := (List.range rs.length).map (next+3+·)
        let at_ := fun k => Operand.var (next+3+k)
        let cmp := IR.nonzero next n
        return ({f with locals := next+3+rs.length, code := code ++ [cmp.ins], last := .switch (.var next) [(f.code,f.last),
          (more ++ [.call new id ((List.range f.params).map fun i => (Operand.var i).under names),
            .call [next+1,next+2] put.id [.var a,n,at_ i,at_ (i+1)]],.give (((new.set i (next+1)).set (i+1) (next+2)).map .var))]},cmp.decl::decls ++ counts ++ info.locals)
      | _,_ => none

def many (data : Tables) (id : Nat) (f : Body) (info : IR.Info := {}) : Body :=
  (manyTyped data id f info).1

/-! ### All functions -/

/-- Edges describe storage reachable from a value, not the effects of
calling it. All implementations of the same arrow contribute captures.
A missing layout is conservative. A cycle alone does not imply writable
storage: mark the least set reaching an exclusive row. -/
def reachesExclusive (infos : Array IR.Info) (layouts : IR.Shapes) : IR.Kind → Bool := Id.run do
  let cells := layouts.map fun (key,arms) => (IR.Kind.data key false,arms.flatten)
  let envs := infos.toList.filterMap fun info => do
    guard (info.sig.role == .closure)
    let some (.clo key) := info.sig.args.head? | none
    return (IR.Kind.clo key,info.sig.captures)
  let edges := cells ++ envs
  let known := edges.map Prod.fst
  let reaches := fun (marked : List IR.Kind) (k : IR.Kind) =>
    let ref := fun t => !known.contains t || marked.contains t
    match k with
    | .beginRow exclusive => exclusive
    | .data key _ => ref (.data key false)
    | .clo _ => ref k
    | _ => false
  let mut marked := []
  for _ in [:edges.length] do
    let next := edges.filterMap fun (key,fields) =>
      if fields.any (reaches marked) then some key else none
    if next == marked then break
    marked := next
  return reaches marked

/-- Only equal direct calls with no writable result can be shared.
The ownership check observes every alias introduced here. -/
def fresh (infos : Array IR.Info) (layouts : IR.Shapes) : Nat → Bool :=
  let reaches := reachesExclusive infos layouts
  let separate := infos.map fun info => info.sig.result.any reaches
  fun id => if id ≥ Helper.first then id == Helper.near.id || id == Helper.beforeNew.id
    else separate.getD id true

def finishTyped (fns : Array Fn) (data : Tables) (infos : Array IR.Info) (layouts : IR.Shapes) : Array (Body × IR.Kinds) :=
  let new := fresh infos layouts
  fns.mapIdx fun id f =>
    let b := checkedBack (f.tidy id new) (infos.getD id {})
    let (b,kinds) := manyTyped data id b (infos.getD id {})
    let (l,last) := b.last.prune
    ({b with code := (prune b.code l).1, last},kinds)

def finish (fns : Array Fn) (data : Tables) (infos : Array IR.Info := #[]) (layouts : IR.Shapes := []) : Array Body :=
  (finishTyped fns data infos layouts).map Prod.fst

end Surface.Wasm.Rows
