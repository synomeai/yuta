import research.ReductionRequest
import Yuta.Surface.Link

/-! UK-H26 と UK-H27 で同じ変更と判定方法を使う。各検査器固有の仮定は呼び出し側に置く。 -/
namespace KernelCases
open Yuta.Term Yuta.Metatheory
open YutaUsage (Mode Calls)

instance : Inhabited Mode := ⟨.index⟩
deriving instance Inhabited for Binder, Field, Row, Family

/-- Where a check stops; `none` when it accepts. -/
abbrev Stop := Option String

def said : E α → Stop
  | .ok _ => none
  | .error m => some m

abbrev Fam := String × Bool × Family

def famUK (d : Env) (x : Fam) : Stop :=
  let (k,b,f) := x
  match if b then declareData d k f else declare d k f with
  | .error m => some m
  | .ok _ => if familyScoped k f then none else some "unbound declaration variable"

/-- `Request.check` without checking the environment again. -/
def askUK (d : Env) (q : Request) (t : Expr) : Stop := said do
  let mut g : Ctx := []
  for b in q.ctx.reverse do
    discard <| sortLevel (← Yuta.Term.infer d limit false g b.ty).ty
    b.validate d.data
    g := b::g
  discard <| sortLevel (← Yuta.Term.infer d limit false g q.expected).ty
  let p ← Yuta.Term.infer d limit true q.ctx t
  Yuta.Term.same p.ty q.expected
  let frame := resources d q.ctx
  unless (List.finRange frame.length).all fun i => decide (YutaUsage.Fits (frame.get i).mode (p.use i.val)) do
    throw "binder usage"

/-! Changing one place. -/

abbrev R := StateM StdGen
def pick (n : Nat) : R Nat := modifyGet fun g => let (x,g) := randNat g 0 (n-1); (x,g)
def oneOf [Inhabited α] (xs : List α) : R α := return xs[← pick xs.length]!

def modes : List Mode := [.index,.pass .linear,.pass .erased,.pass .reuse,.pass .ghostReuse]

partial def size : Expr → Nat
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => 1 + size a + size t
  | .pack a b c | .split a b c => 1 + size a + size b + size c
  | .fam _ xs | .intro _ _ xs => 1 + (xs.map size).sum
  | .elim _ _ m bs x => 1 + size m + (bs.map size).sum + size x
  | _ => 1

partial def subterms (t : Expr) : List Expr :=
  t :: match t with
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => subterms a ++ subterms t
  | .pack a b c | .split a b c => subterms a ++ subterms b ++ subterms c
  | .fam _ xs | .intro _ _ xs => xs.flatMap subterms
  | .elim _ _ m bs x => subterms m ++ bs.flatMap subterms ++ subterms x
  | _ => []

def swapAt (xs : List α) (i j : Nat) : List α :=
  match xs[i]?,xs[j]? with
  | some a,some b => (xs.set i b).set j a
  | _,_ => xs

/-- Change this node, but none below it. `pool` has terms to put here. -/
def bend (pool : Array Expr) (names : List String) (depth : Nat) (t : Expr) : R Expr := do
  let other : R Expr := do
    match ← pick 3 with
    | 0 => return .var (← pick (depth+1))
    | 1 => return pool[← pick pool.size]!
    | _ => if names.isEmpty then return .univ 0 else return .global (← oneOf names)
  if (← pick 4) == 0 then return ← other
  match t with
  | .univ l => return .univ (if (← pick 2) == 0 then l+1 else l-1)
  | .var i => return .var (← oneOf [i+1,i-1,← pick (depth+1)])
  | .pi k b a e => match ← pick 4 with
    | 0 => return .pi (if k matches .once then .many else .once) b a e
    | 1 => return .lam k b a e
    | _ => return .pi k (← oneOf modes) a e
  | .lam k b a e => match ← pick 4 with
    | 0 => return .lam (if k matches .once then .many else .once) b a e
    | 1 => return subst [← other] e
    | _ => return .lam k (← oneOf modes) a e
  | .sigma b c a e => if (← pick 2) == 0 then return .sigma (← oneOf modes) c a e else return .sigma b (← oneOf modes) a e
  | .app f x => match ← pick 4 with
    | 0 => return f
    | 1 => return .app x f
    | 2 => return .app t x
    | _ => return .app f (← other)
  | .pack s x y => match ← pick 4 with
    | 0 => return .pack s y x
    | 1 => return .pack s x x
    | 2 => return .pack s y y
    | _ => return x
  | .split x m e => match ← pick 3 with
    | 0 => return .split x e m
    | 1 => return .split x m (subst [.var 1,.var 0] (lift 2 e))
    | _ => return x
  | .global _ => other
  | .fam k xs => if xs.isEmpty then other else
    match ← pick 3 with
    | 0 => return .fam k (swapAt xs (← pick xs.length) (← pick xs.length))
    | 1 => return .fam k (xs.eraseIdx (← pick xs.length))
    | _ => return .fam k (xs.set (← pick xs.length) (← other))
  | .intro k j xs => match ← pick 5 with
    | 0 => return .intro k (j+1) xs
    | 1 => return .intro k (j-1) xs
    | 2 => return .intro k j (swapAt xs (← pick (xs.length+1)) (← pick (xs.length+1)))
    | 3 => return .intro k j (xs.eraseIdx (← pick (xs.length+1)))
    | _ => return .intro k j (xs.set (← pick (xs.length+1)) (← other))
  | .elim k p m bs x => match ← pick 5 with
    | 0 => return .elim k p m (swapAt bs (← pick (bs.length+1)) (← pick (bs.length+1))) x
    | 1 =>
      let i ← pick (p.length+1)
      let row := p[i]?.getD []
      let j ← pick (row.length+1)
      return .elim k (p.set i (row.set j (!(row[j]?.getD false)))) m bs x
    | 2 => return .elim k p m (bs.eraseIdx (← pick (bs.length+1))) x
    | 3 => return .elim k p m (bs.set (← pick (bs.length+1)) (← other)) x
    | _ => return .elim k p m bs (← other)

/-- Bend the node with number `n`, counting from the root. -/
partial def bendAt (pool : Array Expr) (names : List String) (n depth : Nat) (t : Expr) : R Expr := do
  if n == 0 then return ← bend pool names depth t
  let many := fun (xs : List Expr) (n : Nat) => do
    let mut left := n
    let mut out := []
    let mut done := false
    for x in xs do
      if !done && left < size x then out := out ++ [← bendAt pool names left depth x]; done := true
      else
        out := out ++ [x]
        unless done do left := left - size x
    return out
  let two := fun (a e : Expr) (d : Nat) => do
    if n-1 < size a then return (← bendAt pool names (n-1) depth a,e)
    else return (a,← bendAt pool names (n-1-size a) (depth+d) e)
  match t with
  | .pi k b a e => let (a,e) ← two a e 1; return .pi k b a e
  | .lam k b a e => let (a,e) ← two a e 1; return .lam k b a e
  | .sigma b c a e => let (a,e) ← two a e 1; return .sigma b c a e
  | .app a e => let (a,e) ← two a e 0; return .app a e
  | .pack a x y => match ← many [a,x,y] (n-1) with | [a,x,y] => return .pack a x y | _ => return t
  | .split x m e =>
    if n-1 < size x then return .split (← bendAt pool names (n-1) depth x) m e
    let n := n-1-size x
    if n < size m then return .split x (← bendAt pool names n (depth+1) m) e
    return .split x m (← bendAt pool names (n-size m) (depth+2) e)
  | .fam k xs => return .fam k (← many xs (n-1))
  | .intro k j xs => return .intro k j (← many xs (n-1))
  | .elim k p m bs x => match ← many (m::x::bs) (n-1) with
    | m::x::bs => return .elim k p m bs x
    | _ => return t
  | _ => return t

def change (pool : Array Expr) (names : List String) (depth : Nat) (t : Expr) : R Expr := do
  bendAt pool names (← pick (size t)) depth t

/-- The same new mode or call for the parameter `n` of a type and of its body,
so that the types still agree and only the counting differs. -/
def both (n : Nat) (k : Calls → Calls) (m : Mode) : Expr → Expr → Expr × Expr
  | .pi c b a e,.lam c' b' a' e' => match n with
    | 0 => (.pi (k c) m a e,.lam (k c') m a' e')
    | n+1 => let (e,e') := both n k m e e'; (.pi c b a e,.lam c' b' a' e')
  | a,t => (a,t)

def arity : Expr → Expr → Nat
  | .pi _ _ _ e,.lam _ _ _ e' => arity e e' + 1
  | _,_ => 0

def flip : Calls → Calls | .once => .many | .many => .once

def changeEntry (pool : Array Expr) (names : List String) (e : Entry) : R Entry := do
  let .definition t := e.source | do
    if (← pick 3) == 0 then return {e with binding.mode := ← oneOf modes}
    return {e with binding.ty := ← change pool names 0 e.binding.ty}
  match ← pick 8 with
  | 0 => return {e with binding.mode := ← oneOf modes}
  | 1 => return {e with binding.ty := ← change pool names 0 e.binding.ty}
  | 2 | 3 =>
    let n := arity e.binding.ty t
    if n == 0 then return {e with binding.mode := ← oneOf modes}
    let keep := (← pick 2) == 0
    let (a,t) := both (← pick n) (if keep then id else flip) (← oneOf modes) e.binding.ty t
    return {e with binding.ty := a, source := .definition t}
  | _ => return {e with source := .definition (← change pool names 0 t)}

def changeField (pool : Array Expr) (k : String) (depth : Nat) (f : Field) : R Field := do
  match f with
  | .stored b => match ← pick 4 with
    | 0 => return .stored {b with ty := ← change pool [] depth b.ty}
    | 1 => return .child b.mode []
    | 2 => return .stored {b with ty := .pi .many .index b.ty (.fam k [])}
    | _ => return .stored {b with mode := ← oneOf modes}
  | .child m ix => match ← pick 4 with
    | 0 => return .stored ⟨m,.fam k ix⟩
    | 1 => if ix.isEmpty then return .child m [.var 0] else return .child m (ix.set 0 (← change pool [] depth ix[0]!))
    | _ => return .child (← oneOf modes) ix

def changeFam (pool : Array Expr) (x : Fam) : R Fam := do
  let (k,b,f) := x
  if f.rows.isEmpty then
    if f.indices.isEmpty then return (k,b,{f with indices := [pool[← pick pool.size]!]})
    return (k,b,{f with indices := f.indices.set 0 (← change pool [] 0 f.indices[0]!)})
  let i ← pick f.rows.length
  let r := f.rows[i]!
  let put := fun (r : Row) => (k,b,{f with rows := f.rows.set i r})
  match ← pick 8 with
  | 0 => return (k,!b,f)
  | 1 =>
    if f.indices.isEmpty then return (k,!b,f)
    let j ← pick f.indices.length
    return (k,b,{f with indices := f.indices.set j (← change pool [] j f.indices[j]!)})
  | 2 =>
    if r.result.isEmpty then return put {r with result := [.var 0]}
    let j ← pick r.result.length
    return put {r with result := r.result.set j (← change pool [] r.fields.length r.result[j]!)}
  | 3 => return put {r with fields := swapAt r.fields (← pick (r.fields.length+1)) (← pick (r.fields.length+1))}
  | _ =>
    if r.fields.isEmpty then return put {r with fields := [.stored ⟨← oneOf modes,pool[← pick pool.size]!⟩]}
    let j ← pick r.fields.length
    return put {r with fields := r.fields.set j (← changeField pool k j r.fields[j]!)}

/-- The body of a definition under its first `n` parameters. -/
def peel : Nat → Ctx → Expr → Expr → Request × Expr
  | n+1,g,.pi _ b a e,.lam _ _ _ t => peel n (⟨b,a⟩::g) e t
  | _,g,a,t => (⟨g,a⟩,t)

def changeAsk (pool : Array Expr) (names : List String) (q : Request) (t : Expr) : R (Request × Expr) := do
  let n := q.ctx.length
  match ← pick 6 with
  | 0 | 1 =>
    if n == 0 then return (q,← change pool names n t)
    let i ← pick n
    return ({q with ctx := q.ctx.set i {q.ctx[i]! with mode := ← oneOf modes}},t)
  | 2 =>
    if n == 0 then return ({q with expected := ← change pool names n q.expected},t)
    let i ← pick n
    return ({q with ctx := q.ctx.set i {q.ctx[i]! with ty := ← change pool names (n-1-i) q.ctx[i]!.ty}},t)
  | 3 => return ({q with expected := ← change pool names n q.expected},t)
  | _ => return (q,← change pool names n t)

/-! Counting. -/

structure Tally where
  same : Nat := 0
  accepted : Nat := 0
  timeout : Nat := 0
  split : Nat := 0
  uk : Nat := 0
  m1 : Nat := 0
  why : List ((String × String) × Nat) := []
  deriving Inhabited

def head (s : String) : String :=
  if s.startsWith "type mismatch" then "type mismatch" else if s.startsWith "unknown family" then "unknown family" else s

def Tally.show (t : Tally) : String :=
  s!"same {t.same} (accepted {t.accepted}), timeouts {t.timeout}, split {t.split}, uk {t.uk/1000000}ms, m1 {t.m1/1000000}ms"

abbrev Tallies := List (String × Tally)

def judge (ref : IO.Ref Tallies) (kind : String) (whole : Bool) (uk m1 : Unit → Stop) (what : Unit → String) : IO Bool := do
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure uk
  -- Force the answers inside the measurement.
  if a == some "" then IO.println ""
  let t1 ← IO.monoNanosNow
  let b ← IO.lazyPure m1
  if b == some "" then IO.println ""
  let t2 ← IO.monoNanosNow
  let old := ((← ref.get).lookup kind).getD {}
  let mut t := {old with uk := old.uk+(t1-t0), m1 := old.m1+(t2-t1)}
  let out := a == some checkingExhausted || a == some conversionExhausted
  if out then t := {t with timeout := t.timeout+1}
  else if a.isNone == b.isNone then
    t := {t with same := t.same+1, accepted := t.accepted + (if a.isNone then 1 else 0)}
    let key := (head (a.getD "accepted"),b.getD "accepted")
    t := {t with why := (key,(t.why.lookup key).getD 0 + 1)::t.why.filter (·.1 != key)}
  else
    t := {t with split := t.split+1}
    if t.split ≤ 5 || whole then IO.println s!"SPLIT {kind}: uk {(a.map head).getD "accepts"}, m1 {b.getD "accepts"}\n{what ()}"
  if t2-t0 > 5000000000 then IO.println s!"SLOW {kind}: uk {(t1-t0)/1000000}ms m1 {(t2-t1)/1000000}ms"
  ref.modify fun r => (kind,t)::r.filter (·.1 != kind)
  return a.isNone && b.isNone

def showEntry (e : Entry) : String := s!"  {e.name} [{repr e.binding.mode}] : {repr e.binding.ty}\n  := {match e.source with | .definition t => toString (repr t) | _ => "unknown"}"

deriving instance Repr for Field, Row, Family

def spin (gen : IO.Ref StdGen) (x : R α) : IO α := do
  let (a,g) := x.run (← gen.get)
  gen.set g
  return a

/-- The environments of one program: each part, each generic trial, and the
linked result. -/
def environments (all : List Surface.Spec) : Except String (List (String × List String × Env)) := do
  let (parts,trials) ← (Surface.splitting all).last
  let one := fun (name : String) (w : Surface.World) => (name,w.lawOnly,w.env.toEnv)
  let mut out := (parts.map fun (target,_,w) => one s!"part {target.getD "-"}" w) ++
    trials.map fun (_,w) => one s!"trial {w.genericKey?.getD "-"}" w
  if let .ok b := Surface.build all then
    if parts.any (·.1.isSome) && b.holes.isEmpty then out := out ++ [one "linked" b.core]
  return out

end KernelCases
