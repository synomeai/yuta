import Candidate.Evidence

namespace Yuta.Pilot.Lookup
open Checker Expr

-- A declaration type lives outside the binder itself and all newer entries.
def shift (i : Nat) : Ren := fun j => j + (i+1)

theorem slotGet {g : Ctx} {i : Nat} {b : Binder} {a : Expr}
    (h : g[i]? = some (b,a)) : Slot g i b (rename (shift i) a) := by
  induction g generalizing i with
  | nil => simp at h
  | cons p g ih =>
    cases i with
    | zero =>
      simp at h
      subst p
      exact .here
    | succ i =>
      simp at h
      have s := Slot.there (p := p) (ih h)
      rw [rename_rename] at s
      exact s

def entryOnce (g : Ctx) (i : Nat) : Result { p : Binder × Expr // Slot g i p.1 p.2 } :=
  match h : g[i]? with
  | none => .error .unbound
  | some (b,a) => .ok ⟨(b,rename (shift i) a),slotGet h⟩

theorem entryOnce_eq (g : Ctx) (i : Nat) : entryOnce g i = entry g i := by
  induction g generalizing i with
  | nil => simp [entryOnce, entry]
  | cons p g ih =>
    obtain ⟨b,a⟩ := p
    cases i with
    | zero => rfl
    | succ i =>
      rw [entry, ← ih]
      unfold entryOnce
      simp only [List.getElem?_cons_succ]
      split <;> split <;> simp_all [bind, Except.bind, pure, Except.pure, rename_rename]
      change _ ∧ rename (Nat.succ ∘ shift i) _ = _
      grind

end Yuta.Pilot.Lookup
