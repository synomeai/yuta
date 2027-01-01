import Yuta.Surface_Types

/-! One step of index refinement. The two sides must be in the same scope
before using a binding. A comparison of heads alone needs no such assumption. -/
namespace Surface
open Yuta.Term Yuta.Term.Expr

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

def inPlace (xs : List α) (c : Nat) (ys : List α) : List α := xs.take c ++ ys ++ xs.drop (c+1)

structure IndexTest where
  column : Nat
  family : String
  tag : Nat
  fields : List Expr
  deriving Inhabited

/-- Outer none means the test is stuck. Inner none means a proven mismatch.
Only the latter permits omitting a constructor. Neither supplies a recursive
result at a child. The two rows need not share a scope: compare heads only. -/
def IndexTest.step (t : IndexTest) (row : List Expr) : Option (Option (List Expr)) := do
  match indexStep (← row[t.column]?) (.intro t.family t.tag t.fields) with
  | .fields _ _ ps => return some (inPlace row t.column (ps.map Prod.fst))
  | .clash .. => return none
  | _ => none

structure IndexAsk where
  column : Nat
  equation : String
  earlier : Option Nat
  clash : Bool
  deriving Inhabited

/-- The same columns for the motive and all reachable branches. A test
expands column c in place. A missing row gives its subject back. -/
structure Indices where
  parts : List Expr
  rows : List (Option (List Expr))
  tests : List IndexTest := []
  asks : List IndexAsk := []
  deriving Inhabited

/-- Compute in the motive exactly while every surviving constructor can step.
Children are consumers of the resulting motive, not additional constructors. -/
partial def Indices.plan (w : World) (p : Indices) (c : Nat) : Indices := Id.run do
  let some x := p.parts[c]? | return p
  if let .intro d i xs := x then
    if (w.env.families.lookup d).any (·.2.indices.isEmpty) then
      let test : IndexTest := ⟨c,d,i,xs⟩
      let next := p.rows.mapM fun row => match row with
        | none => some none
        | some r => test.step r
      if let some rows := next then
        return plan w {p with parts := inPlace p.parts c xs, rows, tests := p.tests ++ [test]} c
  return plan w p (c+1)

def indicesOf (f : Family) (ix : List Expr) (scope : Option Scope := none) : M Indices := do
  let rows ← f.rows.mapM fun r => some <$> r.result.mapM normal
  let p := Indices.plan (← get) ⟨ix,rows,[],[]⟩ 0
  let some s := scope | return p
  -- An unsplit index that conflicts with a constructor needs an equation
  -- even with a catch-all arm. Keep that choice independent of the patterns.
  -- Project the flags through the same column expansions as the motive.
  let clashes := ix.zipIdx.map fun (x,i) => (x matches .intro ..) && rows.any fun r =>
    (r.bind (·[i]?)).any fun y => indexStep x y matches .clash ..
  let clashes := p.tests.foldl (fun cs t =>
    inPlace cs t.column (t.fields.map fun _ => false)) clashes
  let asks ← p.parts.zipIdx.filterMapM fun (x,i) => do
    let earlier := if x matches .intro .. then none else (p.parts.take i).idxOf? x
    unless (x matches .intro ..) || earlier.isSome do return none
    let .fam d [] ← typeOf s x | return none
    if isEq d then return none
    return some (⟨i,(← eqFamily (.fam d [])).1,earlier,clashes[i]?.getD false⟩ : IndexAsk)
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
      simp [replace,sameHead,Yuta.Metatheory.lift_zero]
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
