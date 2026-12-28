import research.PrinciplesRulesLeast
import research.PrinciplesDeriveTrace
import Yuta.Surface.Observation

/-! Equality under all future link contexts on both sides. The representation
itself supports binary composition, without retaining an uncompressed peer. -/
namespace Yuta.Foundation.Link
open Surface UK2

structure Request where
  fills : List (Option String)
  rename : String → String
  act : Expr → Expr

def joinK (r : Request) (x y : Kernel) :=
  x.link y r.fills r.rename r.act

structure View where
  lookup : String → Expr
  observed : Expr → Expr → Prop

def read (x : Kernel) : View := ⟨fun k => x.look k 0,x.Observed⟩

inductive Test where
  | left (r : Request) (y : Kernel)
  | right (r : Request) (x : Kernel)

def applyTest (x : Kernel) : Test → Option Kernel
  | .left r y => joinK r x y
  | .right r y => joinK r y x

def sys : System Kernel Test View := ⟨read,fun x a y => applyTest x a = some y⟩
abbrev Key := Small sys
abbrev key := save sys

theorem single {x y : Kernel} (e : key x = key y) (a : Test) :
    (applyTest x a).map key = (applyTest y a).map key := by
  have h := (saved sys).mp e
  cases l : applyTest x a with
  | none =>
    cases m : applyTest y a with
    | none => rfl
    | some z =>
      obtain ⟨w,p,_⟩ := (stable sys).back h a z m
      exact absurd (show applyTest x a = some w from p) (by simp [l])
  | some z =>
    obtain ⟨w,p,q⟩ := (stable sys).go h a z l
    rw [show applyTest y a = some w from p]
    exact congrArg some ((saved sys).mpr q)

theorem both (r : Request) {x y u v : Kernel} (l : key x = key u) (h : key y = key v) :
    (joinK r x y).map key = (joinK r u v).map key :=
  (single l (.left r y)).trans (single h (.right r u))

def compose (r : Request) : Key → Key → Option Key :=
  Quotient.lift₂ (fun x y => (joinK r x y).map key)
    (fun _ _ _ _ h k => both r ((saved sys).mpr h) ((saved sys).mpr k))

structure Supports {C : Type} (f : Kernel → C) (v : C → View)
    (op : Request → C → C → Option C) : Prop where
  now : ∀ x, v (f x) = read x
  link : ∀ r x y, op r (f x) (f y) = (joinK r x y).map f

theorem sufficient : Supports key (reduced sys).view compose :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

/-- Every competing binary implementation must distinguish these classes. -/
theorem necessary {C : Type} {f : Kernel → C} {v op}
    (p : Supports f v op) {x y} (e : f x = f y) : key x = key y := by
  let reply : C → Test → Option C := fun c a => match a with
    | .left r z => op r c (f z)
    | .right r z => op r (f z) c
  have rep (z : Kernel) (a : Test) : reply (f z) a = (applyTest z a).map f := by
    cases a <;> apply p.link
  let model : System C Test View := ⟨v,fun c a d => reply c a = some d⟩
  have exactModel : Exact sys f model := by
    refine ⟨p.now,?_⟩
    intro z a c
    change reply (f z) a = some c ↔ ∃ y, applyTest z a = some y ∧ f y = c
    rw [rep,Option.map_eq_some_iff]
  exact lower sys exactModel e

theorem current {x y} (p : key x = key y) :
    (∀ k n, x.look k n = y.look k n) ∧ ∀ t n, x.Observed t n ↔ y.Observed t n := by
  have eq : read x = read y := (stable sys).see ((saved sys).mp p)
  exact ⟨fun k => (Four.lookup_iff x y k).mp (congrArg (fun w => w.lookup k) eq),
    fun t n => Iff.of_eq (congrArg (fun w => w.observed t n) eq)⟩
end Yuta.Foundation.Link
