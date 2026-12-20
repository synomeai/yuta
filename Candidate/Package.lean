import Candidate.Check

/-! A derived dependent package boundary. Neither arbitrary first-class
    Sigma terms nor projection of a package to machine code is assumed. -/
namespace Yuta.Pilot.Package
open Expr Checker

structure Schema where
  first : Binder
  second : Binder
  domain : Code
  family : Code

def Schema.ctx (s : Schema) (g : Ctx) :=
  (s.second,raw s.family)::(s.first,raw s.domain)::g

def Schema.annotation (s : Schema) :=
  Expr.sigma s.first s.second (raw s.domain) (raw s.family)

structure Fields (g : Ctx) (s : Schema) (x y : Expr) (p q : Bag) : Prop where
  schema : Well (s.ctx g)
  left : Has g x (raw s.domain) p
  leftUse : safe s.first.usage p
  leftCap : Supply g s.first x
  right : Has g y (instantiate (raw s.family) x) q
  rightUse : safe s.second.usage q
  rightCap : Supply g s.second y

def Accepted (s : Schema) (x y : Expr) :=
  ∃ p q, Fields [] s x y p q ∧ Complete [] (p ++ q)

def openBoth (body x y : Expr) :=
  instantiate (subst (upSub (single x)) body) y

variable {s : Schema} {g : Ctx} {x y body t : Expr} {p q d : Bag}

-- Substitute the first component below the second binder, then use ordinary
-- beta for the second component at its now-specialized type.
theorem split (pair : Fields g s x y p q)
    (h : Has (s.ctx g) body t (inside s.second (inside s.first d))) :
    Has g (openBoth body x y) (openBoth t x y) (d ++ p ++ q) := by
  have w := h.sub (SubOK.lift (b := s.second) (a := raw s.family)
    (plug pair.left pair.leftUse pair.leftCap))
  rw [extend_inside] at w
  have z := beta w pair.right pair.rightUse pair.rightCap
  rw [replace_inside pair.leftUse] at z
  exact z.perm (List.perm_append_comm.append_right _)

def form (fuel : Nat) (s : Schema) : Except Error (Cert (Well (s.ctx []))) := do
  let u ← asSort (← infer fuel [] .nil s.domain)
  let a ← allowed fuel [] s.first (raw s.domain) u.val
  have wf := Well.bind .nil u.property a.down
  let v ← asSort (← infer fuel _ wf s.family)
  let b ← allowed fuel _ s.second (raw s.family) v.val
  return ⟨.bind wf v.property b.down⟩

def field (fuel : Nat) (b : Binder) (a : Expr) (x : Code) :
    Except Error (Cert (Has [] (raw x) a [] ∧ Supply [] b (raw x))) := do
  let v ← infer fuel [] .nil x
  if h : v.ty = a ∧ v.uses = [] then
    let sup ← supply fuel [] b (raw x)
    return ⟨⟨by rw [← h.1,← h.2]; exact v.sound,sup.down⟩⟩
  else throw .mismatch

def pack (fuel : Nat) (s : Schema) (x y : Code) :
    Except Error (Cert (Accepted s (raw x) (raw y))) := do
  let ok ← form fuel s
  let l ← field fuel s.first (raw s.domain) x
  let r ← field fuel s.second (instantiate (raw s.family) (raw x)) y
  return ⟨⟨[],[],⟨ok.down,l.down.1,fun _ => rfl,l.down.2,r.down.1,fun _ => rfl,r.down.2⟩,.refl _⟩⟩

-- Eliminate a known closed package. The client is checked before its
-- abstract slots are instantiated. It cannot assume the concrete witness.
def consume (fuel : Nat) (s : Schema) (x y body : Code) :
    Result {ty // Accept [] (openBoth (raw body) (raw x) (raw y)) ty} := do
  let ok ← form fuel s
  let use ← infer fuel (s.ctx []) ok.down body
  if h : use.uses.Perm (inside s.second (inside s.first [])) then
    let l ← field fuel s.first (raw s.domain) x
    let r ← field fuel s.second (instantiate (raw s.family) (raw x)) y
    have fields : Fields [] s (raw x) (raw y) [] [] :=
      ⟨ok.down,l.down.1,fun _ => rfl,l.down.2,r.down.1,fun _ => rfl,r.down.2⟩
    return ⟨openBoth use.ty (raw x) (raw y),
      .nil,[],split fields (use.sound.perm h),.refl _⟩
  else throw .usage

end Yuta.Pilot.Package
