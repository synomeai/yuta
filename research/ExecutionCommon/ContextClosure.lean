import Yuta.Kernel.Dependencies

/-! Minimal *annotation-closed* subcontexts at any observation.
Rows use original de Bruijn indices. No renaming by projection is implicit. -/
namespace ContextClosure
open Yuta.Term Yuta.Metatheory Yuta.Typing

abbrev Row := Nat → Bool

def bits (r : Row) : Nat → Nat
  | 0 => 0
  | n+1 => bits r n ||| (if r n then 2^n else 0)

theorem bit (r : Row) (n i : Nat) :
    (bits r n).testBit i = true ↔ i < n ∧ r i = true := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true, ih]
    cases h : r n <;> simp [Nat.testBit_two_pow] <;> grind

def close (g : Ctx) (r : Row) := dependencies g (bits r g.length)

theorem least (g : Ctx) (r : Row) (i : Nat) :
    i ∈ close g r ↔ ∀ p, Covers g (bits r g.length) p → p i :=
  Yuta.Typing.dependencies_iff ..

theorem into {g : Ctx} {r : Row} {m : Nat}
    (h : ∀ i, i < g.length → r i = true → m.testBit i = true) :
    close g r ⊆ dependencies g m :=
  dependencies_mono fun j l b => h j l ((bit ..).mp b).2

theorem mono (g : Ctx) {r s : Row} (h : ∀ i, r i = true → s i = true) :
    close g r ⊆ close g s :=
  into fun i l b => (bit ..).mpr ⟨l,h i b⟩

-- Closing each branch independently is exact, even for overlapping inputs.
theorem union (g : Ctx) (r s : Row) (i : Nat) :
    i ∈ close g (fun j => r j || s j) ↔ i ∈ close g r ∨ i ∈ close g s :=
  dependencies_union g (bits r g.length) (bits s g.length) (bits (fun j => r j || s j) g.length)
    (fun j l => by simp [bit,l]) i

theorem stages (g : Ctx) {ret use : Row} {t : Expr} (a : Expr)
    (v : ∀ i, ret i = true → use i = true)
    (u : ∀ i, use i = true → (footprint t).testBit i = true) :
    close g ret ⊆ close g use ∧
    close g use ⊆ dependencies g (footprint t ||| footprint a) :=
  ⟨mono g v, into fun i _ e => by simp [Nat.testBit_or,u i e]⟩

-- Keeping a root can require an index with no dynamic use.
example : let g : Ctx := [⟨.index,.var 0⟩,⟨.index,.univ 0⟩]
          close g (fun i => i == 0) = [0,1] := by decide

-- Current kernel only
theorem projectedLength (g : Ctx) (r : Row) :
    (close g r).length = (shrinkCtx g (bits r g.length)).1.length :=
  dependencies_length ..

open Yuta.Admission

theorem checked {D : Fams} {S : Scope} {t a : Expr} (j : CheckedTerm D S t a)
    {ret use : Row} (v : ∀ i, ret i = true → use i = true)
    (u : ∀ i, use i = true → (footprint (S.at_ t)).testBit i = true) :
    close S.ctx ret ⊆ close S.ctx use ∧ close S.ctx use ⊆ j.required :=
  stages S.ctx (S.at_ a) v u

end ContextClosure
