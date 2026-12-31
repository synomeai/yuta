import research.ResourceOrigin.History
namespace Yuta.HistoryAlgebra.CheckedExamples
open Yuta.Term Yuta.Metatheory Yuta.Admission YutaUsage Yuta.Origin Yuta.Origin.Real Yuta.Closure.Separation
open Surface.Machine (Generates)
def mode : Bool → Fin 3 → Grant
 | false, 0 => .index
 | false, 1 => .erased
 | false, 2 => .ghostReuse
 | true, 0 => .linear
 | true, 1 => .mixed
 | true, 2 => .reuse
def bill (l : Bool) (i : Fin 3) := amount (mode l i) .index 0
def code {A : Type} (o : Surface.Machine.Emission.Ops A) (live : List Bool) (l : Bool) :=
  o.pair l false (if l then (if live[0]? == some true then o.var 0 else o.empty) else o.empty) o.empty
theorem checked {A : Type} (o : Surface.Machine.Emission.Ops A) (live : List Bool) (l : Bool) (i : Fin 3) :
    TermOK d s (useTwice (mode l i) .index) (ty (mode l i) .index) (amount (mode l i) .index) ∧
    Generates o d.sig s live (useTwice (mode l i) .index) (code o live l) := by
  have ne : ∀ a j, mode a j ≠ .copied := by decide
  refine ⟨pairOK _ _ (ne l i) (by decide),?_⟩
  have h := Generates.pack (o := o) (d := d.sig) (s := s) (l := live)
    (a := ty (mode l i) .index) (b := mode l i) (c := .index)
    (A := .univ 1) (B := .univ 1) (x := .var 0) (y := .var 0)
    (.refl _) .slot .slot
  have eq : ∀ a j, (mode a j).live = a := by decide
  rw [eq] at h
  exact h
theorem distinct : ∀ l k i j, bill l i = bill k j → l = k ∧ i = j := by
  have h : ∀ l k i j, (∀ b : Fin 2, (bill l i).get b = (bill k j).get b) → l = k ∧ i = j := by decide
  intro l k i j e
  exact h l k i j (by rw [e]; exact fun _ => rfl)
#print axioms checked
#print axioms distinct

theorem lower {A Z : Type} (o : Surface.Machine.Emission.Ops A) (live : List Bool)
    (extra : Expr → Z) (test : A → Z → Grant → Prop)
    (law : ∀ t a u c, TermOK d s t a u → Generates o d.sig s live t c →
      ∀ b, Fits b (u 0) ↔ test c (extra t) b) (l : Bool) :
    Function.Injective (fun i => extra (useTwice (mode l i) .index)) := by
  intro i j eq
  have f (k : Fin 3) (b : Grant) : Fits b (bill l k) ↔
      test (code o live l) (extra (useTwice (mode l k) .index)) b :=
    law _ _ _ _ (checked o live l k).1 (checked o live l k).2 b
  change extra (useTwice (mode l i) .index) = extra (useTwice (mode l j) .index) at eq
  exact (distinct l l i j ((preciseAll _ _).mp fun b => by rw [f,f,eq])).2
#print axioms lower

def encode (x : D) : Bool × Fin 3 :=
  match x.get 0, x.get 1 with
  | .none, _ => (false,0)
  | .once, .none => (false,1)
  | .many, .none => (false,2)
  | .once, _ => (true,0)
  | .many, .once => (true,1)
  | .many, .many => (true,2)
theorem recover (x : D) : bill (encode x).1 (encode x).2 = x := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Grade.ext <;> intro i <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
theorem bit (x : D) : (encode x).1 = true ↔ x.get 1 ≠ 0 := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
#print axioms recover
#print axioms bit

end Yuta.HistoryAlgebra.CheckedExamples
