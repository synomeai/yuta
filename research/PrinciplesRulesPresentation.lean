import research.PrinciplesRulesLeast

namespace Yuta.Foundation
variable {X A O : Type}

/-- With tagged arguments the two interfaces fit in one relation. -/
def graph (s : System X A O) (x : X) : O ⊕ (A × X) → Prop
  | .inl o => s.view x = o
  | .inr (a,y) => s.step x a y

theorem graphFaithful : Function.Injective (@graph X A O) := by
  rintro ⟨v,t⟩ ⟨w,u⟩ e
  have a : v = w := by
    funext x
    have h := congrFun (congrFun e x) (.inl (w x))
    exact Eq.mpr h rfl
  have b : t = u := by
    funext x i y
    exact congrFun (congrFun e x) (.inr (i,y))
  rw [a,b]

/-- No transition-only or observation-only choice works for all systems.
In this family an empty label set of enabled actions is observable. -/
def cell (o enabled : Bool) : System Unit Unit Bool :=
  ⟨fun _ => o,fun _ _ _ => enabled = true⟩

theorem separated :
    (cell true true).step = (cell false true).step ∧
    (cell true true).view () ≠ (cell false true).view () ∧
    (cell true true).view = (cell true false).view ∧
    (∃ y, (cell true true).step () () y) ∧ ¬ (∃ y, (cell true false).step () () y) :=
  ⟨rfl,by decide,rfl,⟨(),rfl⟩,by rintro ⟨_,h⟩; cases h⟩

/-- A one-way interface can put the entire observation on the terminal
transition. Even the separation into view and step is a design choice. -/
def enriched (s : System X A O) (x : X) (q : Option A) (out : O ⊕ X) : Prop :=
  match q,out with
  | none,.inl o => s.view x = o
  | some a,.inr y => s.step x a y
  | _,_ => False

theorem oneRelation : Function.Injective (@enriched X A O) := by
  intro s t e
  apply graphFaithful
  funext x q
  cases q with
  | inl o => exact congrFun (congrFun (congrFun e x) none) (.inl o)
  | inr p => exact congrFun (congrFun (congrFun e x) (some p.1)) (.inr p.2)

/-- A nontrivial class of systems cannot be reconstructed from no data. -/
theorem noConstant :
    ¬ ∃ read : Unit → System Unit Unit Bool, ∀ o a, read () = cell o a := by
  rintro ⟨read,h⟩
  exact separated.2.1 (congrArg (fun s => s.view ()) ((h true true).symm.trans (h false true)))

end Yuta.Foundation
