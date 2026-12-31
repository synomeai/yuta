import research.Closure.Principle
import research.ExpressionSlot
import Yuta.Kernel.Terms

namespace Yuta.Closure
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Mode)

inductive Fact where
  | step : Expr → Expr → Fact
  | path : Expr → Expr → Fact
  | meet : Expr → Expr → Fact
  | ty : Yuta.Typing.Sig → Ctx → Expr → Expr → Fact
  | args : Yuta.Typing.Sig → Ctx → List Expr → Ctx → List Expr → Fact
  | casesOK : Yuta.Typing.Sig → Ctx → Nat → List Expr → String → List Expr → Expr → Cases → Fact
  | use : Fams → Scope → Bool → Expr → Uses → Fact
  | pass : Fams → Scope → Bool → List Mode → List Expr → Uses → Fact
  | bills : Fams → Scope → Bool → Nat → String → Cases → Bills → Fact
  | ok : Fams → Scope → Expr → Expr → Uses → Fact

abbrev Family := Fact → Prop
variable (P : Family) (d : Yuta.Typing.Sig) (g : Ctx)
def Kind (a : Expr) := ∃ l, P (.ty d g a (.univ l))
def Copy (a : Expr) := ∃ n, P (.path a n) ∧ copies d (marks g) n = true
def Ask (b : Binder) :=
  (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true → Copy P d g b.ty
def Give (m : Mode) (x : Expr) := m = .copied → Copy P d g x
def Fill (need : List Nat) (xs : List Expr) :=
  ∀ i ∈ need, ∀ x, xs[i]? = some x → Copy P d g x

variable {P Q : Family}
def Le (P Q : Family) := ∀ x, P x → Q x
namespace Le
variable (h : Le P Q)
include h
theorem kind {d g a} : Kind P d g a → Kind Q d g a := by
  rintro ⟨l,e⟩; exact ⟨l,h _ e⟩
theorem copy {d g a} : Copy P d g a → Copy Q d g a := by
  rintro ⟨n,e,f⟩; exact ⟨n,h _ e,f⟩
theorem ask {d g b} (a : Ask P d g b) : Ask Q d g b := fun e => copy h (a e)
theorem give {d g m x} (a : Give P d g m x) : Give Q d g m x := fun e => copy h (a e)
theorem fill {d g ns xs} (a : Fill P d g ns xs) : Fill Q d g ns xs :=
  fun i e x f => copy h (a i e x f)
end Le
end Yuta.Closure
