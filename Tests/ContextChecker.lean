import Yuta.Kernel.Declarations

/-! One context for constants and local variables, tried outside the kernel.

    Γ ::= · | Γ, x^s :ᵐ A [:= t]

Families are a table of closed declarations. A Spec that uses a hidden type,
a function or a law has it as an earlier variable, and a family over them has
them as parameters. There is no `global`. The checker is not verified: it is
here so that counterexamples can be looked for. -/
namespace OneContextTrial
open Yuta.Term (Expr E Info Uses Ctx Binder Field Row Family Branch lift subst mapVars apps limit compute same sortLevel fixedAt)
open Yuta.Term.Expr
open Yuta.Typing (Decl family self uniform idle given branchScope former)
open YutaUsage (Mode Calls Fits)

/-! `x^n : A` says that `x a₁ … aₙ` is a type whose values may be copied. The
syntax of UK2 has no place for it, so it is written on the type of the binder. -/
def mark (n : Nat) (a : Expr) : Expr := .app (.global s!"^{n}") a
def unmark : Expr → Option Nat × Expr
  | .app (.global k) a => if k.startsWith "^" then ((k.drop 1).toString.toNat?,a) else (none,.app (.global k) a)
  | a => (none,a)

/-- `ty` and `body` have every older body in place. -/
structure Ent where
  binding : Binder
  body : Option Expr := none
  /-- The body as it was written. Its demand is counted for the names, so it is
  this one, and not `body`, that may stand for the variable where it is used. -/
  term : Option Expr := none
abbrev Tel := List Ent

/-- Conditions left out, to see that a search notices. -/
inductive Slip where
  | none
  /-- A marked variable takes any type. -/
  | claim
  /-- `let` does not count what its term consumes. -/
  | spend
  /-- The mark forgets its number: the variable is trusted at any number of
  arguments. No error is expected, since the type of the variable has it. -/
  | arity
  /-- A mode that copies needs no evidence. -/
  | evidence
  deriving BEq

/-- Every visible body in its place. -/
def view (g : Tel) (t : Expr) : Expr := if g.all (·.body.isNone) then t else
  mapVars (fun d i => match g[i]? with
    | some {body := some b,..} => lift (i+1+d) b
    | _ => .var (i+d)) 0 t

abbrev Free := Nat → Option Nat
def under (o : Option Nat) (f : Free) : Free | 0 => o | i+1 => f i
def free (g : Tel) : Free := fun i => (g[i]?).bind fun e => (unmark e.binding.ty).1

def claimed (f : Free) (s : Slip) : Nat → Expr → Bool
  | n,.app h _ => claimed f s (n+1) h
  | n,.var i => f i == some n || (s == .arity && (f i).isSome)
  | _,_ => false

/-- May values of this normal type be copied? -/
def copies (d : Yuta.Typing.Table) (s : Slip) (fuel : Nat) (f : Free) : Expr → Bool := match fuel with
  | 0 => fun _ => false
  | n+1 => fun
    | .univ _ | .pi .many .. => true
    | .fam k xs => match (d.find k).bind Decl.share with
      | some ps => ps.all fun i => (xs[i]?.map (copies d s n f)).getD false
      | none => false
    | .sigma b c a e => (b == .index || copies d s n f (unmark a).2) &&
        (c == .index || copies d s n (under (unmark a).1 f) (unmark e).2)
    | t => claimed f s 0 t

/-- `x` keeps the promise that the binder type `a` makes. -/
def keeps (d : Yuta.Typing.Table) (s : Slip) (f : Free) (a x : Expr) : E Unit := do
  if s == .claim then return
  if let some n := (unmark a).1 then
    let x := apps (lift n x) ((List.range n).reverse.map .var)
    unless copies d s limit (fun i => if i < n then none else f (i-n)) (← compute x) do throw "the type cannot be copied"

structure Got where
  out : Expr
  ty : Expr
  use : Uses := fun _ => 0

def zero : Uses := fun _ => 0

/-- `lets`: the term of a redex `(λ x. e) t` is visible in `e`. -/
structure Mode' where
  slip : Slip := .none
  lets : Bool := true

def validate (d : Yuta.Typing.Table) (o : Mode') (f : Free) (b : Binder) : E Unit := do
  if b.mode == .pass .reuse || b.mode == .pass .ghostReuse then
    unless o.slip == .evidence || copies d o.slip limit f (← compute (unmark b.ty).2) do throw "sharing requires evidence"

mutual
partial def infer (d : Yuta.Typing.Table) (o : Mode') (active : Bool) (g : Tel) (t : Expr) : E Got := do
  let go := infer d o
  match t with
  | .var i =>
    let some e := g[i]? | throw "unbound index"
    return ⟨view g t,lift (i+1) (unmark e.binding.ty).2,fun j => if active && i == j then 1 else 0⟩
  | .global _ => throw "unknown global"
  | .univ l => return ⟨t,.univ (l+1),zero⟩
  | .pi _ b a e | .sigma b _ a e =>
    let (a',l) ← sort d o g a
    validate d o (free g) ⟨b,a'⟩
    let h : Tel := {binding := ⟨b,a'⟩}::g
    let (e',r) ← sort d o h e
    match t with
    | .sigma _ c .. =>
      validate d o (free h) ⟨c,e'⟩
      return ⟨.sigma b c a' e',.univ (max l r),zero⟩
    | .pi k .. =>
      if (unmark e).1.isSome then throw "a mark on a result"
      return ⟨.pi k b a' e',.univ (max l r),zero⟩
    | _ => throw "unreachable"
  | .lam k b a e =>
    let (a',_) ← sort d o g a
    validate d o (free g) ⟨b,a'⟩
    let p ← go active ({binding := ⟨b,a'⟩}::g) e
    (Binder.mk b a').close active (p.use 0)
    if active && k == .many then
      for (x,i) in g.zipIdx do
        unless x.binding.mode.weight.get 0 == .many || (p.use (i+1)).get 0 == 0 do throw "capture"
    return ⟨.lam k b a' p.out,.pi k b a' p.ty,fun i => p.use (i+1)⟩
  | .app (.lam k b a e) x =>
    if !o.lets then return ← call d o active g (.lam k b a e) x
    let (a',_) ← sort d o g a
    validate d o (free g) ⟨b,a'⟩
    let q ← go (active && b.consumes) g x
    same q.ty (unmark a').2
    keeps d o.slip (free g) a' q.out
    let p ← go active ({binding := ⟨b,a'⟩,body := some q.out}::g) e
    (Binder.mk b a').close active (p.use 0)
    return ⟨.app (.lam k b a' p.out) q.out,subst [q.out] p.ty,
      fun i => (if o.slip == .spend then 0 else (Binder.mk b a').scale (q.use i)) + p.use (i+1)⟩
  | .app f x => call d o active g f x
  | .pack s x y =>
    let (s',_) ← sort d o g s
    let .sigma b c a e ← compute s' | throw "expected sigma"
    let (xs,u) ← args d o active g [] [⟨b,a⟩,⟨c,e⟩] [x,y]
    let [x',y'] := xs | throw "arity"
    return ⟨.pack s' x' y',s',u⟩
  | .split x m e =>
    let p ← go active g x
    let .sigma b c a u ← compute p.ty | throw "expected pair"
    let (m',_) ← sort d o ({binding := .index p.ty}::g) m
    let q ← go active ({binding := ⟨c,u⟩}::{binding := ⟨b,a⟩}::g) e
    same q.ty (Yuta.Term.exposePair p.ty m')
    (Binder.mk b a).close active (q.use 1)
    (Binder.mk c u).close active (q.use 0)
    return ⟨.split p.out m' q.out,subst [p.out] m',fun i => p.use i + q.use (i+2)⟩
  | .fam id xs =>
    let f ← Yuta.Typing.family d id
    let (xs',_) ← args d o false g [] (f.shape.indices.map Binder.index) xs
    return ⟨.fam id xs',.univ 0,zero⟩
  | .intro id j xs =>
    let f ← Yuta.Typing.family d id
    let some row := f.shape.rows[j]? | throw "invalid constructor"
    let (xs',u) ← args d o active g [] (row.fields.map (Field.binding id)) xs
    return ⟨.intro id j xs',.fam id (row.result.map (subst xs'.reverse)),u⟩
  | .elim id routes m bs x =>
    let f ← Yuta.Typing.family d id
    unless routes.length == f.shape.rows.length && bs.length == f.shape.rows.length do throw "coverage"
    let p ← go active g x
    let .fam k ix ← compute p.ty | throw "expected family"
    unless k == id do throw "wrong subject"
    let ps := ix.take f.params
    unless ps.length == f.params do throw "arity"
    let given := fun k t => given k [] (f.shape.indices.take f.params) ps t
    unless idle f.params m do throw "a parameter is used through its binder"
    let q ← go false g m
    let m' := q.out
    let land ← compute q.ty
    same land (given .many (subst ps.reverse (Yuta.Typing.motiveTy id f (Yuta.Term.motiveLevel land))))
    let mut plans := []
    let mut outs := []
    for ((row,j),(bits,b)) in (f.shape.rows.zipIdx).zip (routes.zip bs) do
      unless idle f.params b do throw "a parameter is used through its binder"
      let scope ← branchScope f.params id ps row bits m'
      let q ← go active g b
      same q.ty (given .once (scope.expected id j row m'))
      plans := plans ++ [(scope.recursive,({ty := q.ty,use := q.use} : Info))]
      outs := outs ++ [q.out]
    let all := plans
    return ⟨.elim id routes m' outs p.out,apps m' (ix ++ [p.out]),fun i => p.use i + Yuta.Term.charge all i⟩

/-- A type of a binder, with its mark. -/
partial def sort (d : Yuta.Typing.Table) (o : Mode') (g : Tel) (a : Expr) : E (Expr × Nat) := do
  let (n,a) := unmark a
  let p ← infer d o false g a
  let l ← sortLevel p.ty
  match n with
  | none => return (p.out,l)
  | some n =>
    unless former n (← compute p.out) do throw "only a type can be shared"
    return (mark n p.out,l)

partial def call (d : Yuta.Typing.Table) (o : Mode') (active : Bool) (g : Tel) (f x : Expr) : E Got := do
  let p ← infer d o active g f
  let .pi _ b a e ← compute p.ty | throw "expected pi"
  let (xs,u) ← args d o active g [] [⟨b,a⟩] [x]
  let [x'] := xs | throw "arity"
  return ⟨.app p.out x',subst [x'] e,fun i => p.use i + u i⟩

partial def args (d : Yuta.Typing.Table) (o : Mode') (active : Bool) (g : Tel) : List Expr → List Binder → List Expr → E (List Expr × Uses)
  | seen,[],[] => return (seen.reverse,zero)
  | seen,b::bs,x::xs => do
    let p ← infer d o (active && b.mode.consumes) g x
    let a := subst seen b.ty
    same p.ty (unmark a).2
    keeps d o.slip (free g) a p.out
    let (ys,rest) ← args d o active g (p.out::seen) bs xs
    return (ys,fun i => b.scale (p.use i) + rest i)
  | _,_,_ => throw "arity"
end

def small (d : Yuta.Typing.Table) (o : Mode') (g : Tel) (a : Expr) (why : String) : E Expr := do
  let (a,l) ← sort d o g a
  unless l == 0 do throw why
  return a

/-- A family is closed: what it needs of a Spec is a parameter. -/
def accept (d : Yuta.Typing.Table) (o : Mode') (f : Decl) : E Unit := do
  if f.name == self || (d.find f.name).isSome then throw "name is taken"
  unless uniform f.params f.shape do throw "a parameter changes"
  unless Yuta.Term.familyScoped f.name f.shape do throw "unbound variable"
  if let some s := f.share then unless s.all (· < f.params) do throw "sharing names a parameter"
  let mut params : Tel := []
  for (a,i) in f.shape.indices.zipIdx do
    let (a,l) ← sort d o params a
    unless i < f.params || l == 0 do throw "an index lives above Type"
    params := {binding := .index a}::params
  -- `S` may only name a parameter that is a type. For a family of types there is
  -- nothing to ask before it has its arguments; a mark on the parameter says it.
  if let some S := f.share then for i in S do
    unless (f.shape.indices[i]?.map (fun a => former 0 (unmark a).2)).getD false do throw "sharing names a parameter that is not a type"
  let base := params.drop (f.shape.indices.length - f.params)
  let ix := f.shape.indices.map Binder.index
  for row in f.shape.rows do
    let mut g := base
    for (x,i) in (row.fields.drop f.params).zipIdx f.params do
      let b := x.binding self
      match x with
      | .stored b => discard <| small d o g b.ty "a field lives above Type"
      | .child _ xs => discard <| args d o false g [] ix xs
      let d' := {f with name := self}::d
      validate d' o (free g) b
      if f.share.isSome && b.mode != .index then
        let given : Free := fun v => if v < i && i-1-v < f.params && (f.share.getD []).contains (i-1-v) then some 0 else free g v
        unless copies d' o.slip limit given (← compute (unmark b.ty).2) do throw "opaque resource in data"
      g := {binding := b}::g
    discard <| args d o false g [] ix row.result

/-- A variable that stands in the context of a module. Its mode asks nothing of
its type: whoever puts a term here puts it at every mention. -/
def assume (d : Yuta.Typing.Table) (o : Mode') (g : Tel) (b : Binder) (body : Option Expr) : E Ent := do
  let (a,_) ← sort d o g b.ty
  let some t := body | return {binding := ⟨b.mode,a⟩}
  let p ← infer d o b.mode.consumes g t
  same p.ty (unmark a).2
  keeps d o.slip (free g) a p.out
  if b.mode.consumes then
    for (x,i) in g.zipIdx do
      let u := p.use i
      unless u.get 0 == 0 || (x.binding.mode.weight.get 0 == .many && Fits x.binding.mode u) do throw "capture"
  return {binding := ⟨b.mode,a⟩,body := some p.out,term := some t}
end OneContextTrial
