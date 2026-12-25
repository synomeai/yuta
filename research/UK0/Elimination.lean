import research.InductiveReview
import YutaUsage.Mode

/- The semantic eliminator. Original children in the motive are indices.
   Lean's function space is unrestricted; the separate routing theorem
   below accounts for transfers, not arbitrary uses inside a method. -/
namespace UK0
open InductiveReview YutaRun.Direct
variable {d : Decl} {A B : Type}

abbrev Route (d : Decl) := (j : Tag d) → Kid d j → Bool
def all (b : Bool) : Route d := fun _ _ => b

-- A dependent result is provided only for the positions selected.
abbrev Methods (p : Route d) (M : Tree d A → Sort u) :=
  ∀ (j : Tag d) (a : Data d j → A) (k : Kid d j → Tree d A),
    (∀ i, p j i = true → M (k i)) → M (.roll j a k)

def eliminate (p : Route d) (M : Tree d A → Sort u) (bs : Methods p M) :
    ∀ t, M t
  | .roll j a k => bs j a k fun i _ => eliminate p M bs (k i)

theorem equation (p : Route d) (M : Tree d A → Sort u) (bs : Methods p M)
    (j : Tag d) (a : Data d j → A) (k : Kid d j → Tree d A) :
    eliminate p M bs (.roll j a k) =
      bs j a k (fun i _ => eliminate p M bs (k i)) := rfl

theorem uniquely (p : Route d) (M : Tree d A → Sort u) (bs : Methods p M)
    (f : ∀ t, M t)
    (h : ∀ j a k, f (.roll j a k) = bs j a k (fun i _ => f (k i))) :
    f = eliminate p M bs := by
  funext t
  induction t with
  | roll j a k ih =>
    rw [h,equation]
    exact congrArg (bs j a k) (by funext i _; exact ih i)

theorem asCase (op : ∀ j, (Data d j → A) → (Kid d j → Tree d A) → B) :
    inspect op = eliminate (all false) (fun _ => B) (fun j a k _ => op j a k) := by
  funext t; cases t; rfl

theorem asFold (alg : Algebra d A B) :
    fold alg = eliminate (all true) (fun _ => B)
      (fun j a _ recs => alg j a (fun i => recs i rfl)) := by
  apply uniquely
  intros; rfl

theorem asInduction (P : Tree d A → Prop)
    (step : ∀ j a k, (∀ i, P (k i)) → P (.roll j a k)) : ∀ x, P x :=
  eliminate (all true) P (fun j a k h => step j a k (fun i => h i rfl))

-- Count traversals in a strict semantics, including otherwise ignored
-- recursive results. The preceding extensional theorems imply no cost law.
def visits (p : Route d) : Tree d A → Nat
  | .roll j _ k => 1 + ((List.finRange (row d j).length).map fun i =>
    if h : (row d j).get i = .child then
      if p j ⟨i,h⟩ then visits p (k ⟨i,h⟩) else 0
    else 0).sum

open YutaUsage

-- An index is always available to the type checker. Only the branch or
-- the recursive invocation gets permission to consume the original.
def direct (down : Bool) : Mode := if down then .index else .pass .linear
def descent (down : Bool) : Mode := if down then .pass .linear else .index

theorem partition (down : Bool) :
    (direct down).weight + (descent down).weight = (1 : D) ∧
    (direct down).live = !(descent down).live := by
  cases down <;> constructor <;> rfl

theorem onlyRoutes (give recurse : Bool) :
    Fits (.pass .linear) ((descent give).weight + (descent recurse).weight) ↔
      give = !recurse := by
  cases give <;> cases recurse <;> decide

-- Both a discarded obligation and a single erased linear use have
-- runtime demand zero. The erasure projection cannot decide acceptance.
theorem erasedDistinct :
    (Mode.pass .erased).weight.get 1 = Mode.index.weight.get 1 ∧
    Fits (.pass .erased) (Mode.pass .erased).weight ∧
    ¬ Fits (.pass .erased) Mode.index.weight := by decide
end UK0
#print axioms UK0.uniquely
#print axioms UK0.asFold
#print axioms UK0.asCase
#print axioms UK0.asInduction
#print axioms UK0.onlyRoutes
#print axioms UK0.erasedDistinct
