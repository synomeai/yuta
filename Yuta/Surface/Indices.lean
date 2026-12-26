import Yuta.Surface.Types

/-! One step of index refinement. The two sides must be in the same scope
before using a binding. A comparison of heads alone needs no such assumption. -/
namespace Surface
open UK2 UK2.Expr

inductive IndexStep where
  | bind (i : Nat) (value : Expr)
  | fields (family : String) (tag : Nat) (pairs : List (Expr × Expr))
  | clash (family : String) (tag : Nat)
  | wait
  deriving Inhabited

def indexStep (x y : Expr) : IndexStep :=
  match x,y with
  | .intro d i xs,.intro e j ys =>
    if d == e && i == j && xs.length == ys.length then .fields d i (xs.zip ys) else .clash d i
  -- A substitution changing its own right side would be cyclic.
  | .var i,t => if replace x t 0 t == t && x != t then .bind i t else .wait
  | _,_ => .wait

/-- The same columns for the motive and all reachable branches. A test
expands column c in place. A missing row gives its subject back. -/
structure Indices where
  parts : List Expr
  rows : List (Option (List Expr))
  tests : List (Nat × String × Nat) := []
  -- Column, equality family, and (for a repeated index) the first column.
  asks : List (Nat × String × Option Nat) := []
  deriving Inhabited

def inPlace (xs : List α) (c : Nat) (ys : List α) : List α := xs.take c ++ ys ++ xs.drop (c+1)

/-- Compute in the motive exactly while *every* surviving row can step.
Other eliminations (notably recursive calls) can require additional rows. -/
partial def Indices.plan (w : World) (p : Indices) (c : Nat) : Indices := Id.run do
  let some x := p.parts[c]? | return p
  if let .intro d i xs := x then
    if (w.env.families.lookup d).any (·.2.indices.isEmpty) then
      let next := p.rows.mapM fun row => do
        let some r := row | return none
        match indexStep (← r[c]?) x with
        | .fields _ _ ps => return some (inPlace r c (ps.map Prod.fst))
        | .clash .. => return none
        | _ => none
      if let some rows := next then
        return plan w {p with parts := inPlace p.parts c xs, rows, tests := p.tests ++ [(c,d,i)]} c
  return plan w p (c+1)

def indicesOf (f : Family) (ix : List Expr) (others : List (List Expr) := [])
    (scope : Option Scope := none) : M Indices := do
  let rows ← (f.rows.map (·.result) ++ others).mapM fun r => some <$> r.mapM normal
  let p := Indices.plan (← get) ⟨ix,rows,[],[]⟩ 0
  let some s := scope | return p
  let asks ← p.parts.zipIdx.filterMapM fun (x,i) => do
    let earlier := (p.parts.take i).idxOf? x
    unless (x matches .intro ..) || earlier.isSome do return none
    let .fam d [] ← typeOf s x | return none
    if isEq d then return none
    return some (i,(← eqFamily (.fam d [])).1,earlier)
  return {p with asks}

/-- Capture-avoiding refinement of the names available in a branch. A live
value is still the original argument, even when its index is known. -/
def Indices.refine (p : Indices) (s : Scope) (j n : Nat) (fields : List Expr) (e : Expr) : Expr :=
  (p.parts.zip (p.rows[j]?.join.getD [])).foldl (fun e (x,y) =>
    match indexStep (lift n x) (subst fields y) with
    | .bind i t => if s.law || (s.ctx[i-n]?).any (·.mode == .index) then replace (.var i) t 0 e else e
    | _ => e) e

/-- A reported binding solves this equation in one substitution. -/
theorem indexStep_bind {x y i t} (h : indexStep x y = .bind i t) :
    replace (.var i) t 0 x = replace (.var i) t 0 y := by
  unfold indexStep at h
  split at h
  · split at h <;> contradiction
  · split at h
    · rename_i ok
      cases h
      rw [show replace _ _ 0 _ = _ from eq_of_beq (Bool.and_eq_true_iff.mp ok).1]
      simp [replace,sameHead,UK3.lift_zero]
    · contradiction
  · contradiction

/-- No interpretation preserving constructors can resolve a clash, even
if it evaluates arbitrary calls or instantiates variables. -/
theorem indexStep_clash {x y d i} (h : indexStep x y = .clash d i)
    (f : Expr → Expr) (ctor : ∀ k j xs, f (.intro k j xs) = .intro k j (xs.map f)) :
    f x ≠ f y := by
  unfold indexStep at h
  split at h
  · split at h
    · contradiction
    · rename_i bad
      rw [ctor,ctor]
      simp only [Ne,Expr.intro.injEq]
      rintro ⟨rfl,rfl,e⟩
      exact bad (by simpa using congrArg List.length e)
  · split at h <;> contradiction
  · contradiction

/-- Equal constructor heads reduce equality to the entire list of fields. -/
theorem indexStep_fields {x y d i ps} (h : indexStep x y = .fields d i ps)
    (f : Expr → Expr) (ctor : ∀ k j xs, f (.intro k j xs) = .intro k j (xs.map f)) :
    f x = f y ↔ ∀ p ∈ ps, f p.1 = f p.2 := by
  unfold indexStep at h
  split at h
  · split at h
    · rename_i ok
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨rfl,rfl⟩,len⟩ := ok
      cases h
      rw [ctor,ctor]
      simp only [Expr.intro.injEq,true_and]
      clear ctor
      rename_i xs ys
      induction xs generalizing ys with
      | nil => cases ys <;> simp_all
      | cons x xs ih =>
        cases ys with
        | nil => contradiction
        | cons y ys => simp_all [List.zip]
    · contradiction
  · split at h <;> contradiction
  · contradiction

#print axioms indexStep_bind
#print axioms indexStep_clash
#print axioms indexStep_fields
end Surface
