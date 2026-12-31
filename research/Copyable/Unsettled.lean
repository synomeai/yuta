import Yuta.Kernel.Walk

/-! Comparison with the former judgment. Only the decision procedure needs
a normal form. The reduction lemmas themselves live in Copies. -/
namespace Yuta.Admission.Unsettled
open Yuta.Term Yuta.Metatheory Expr
open Yuta.Typing (Sig)
open Yuta.Metatheory.Compute (settled)

def Old.Copyable (d : Sig) (free : Nat → Bool) (a : Expr) :=
  ∃ n, Star a n ∧ settled n = true ∧ copies d free n = true

theorem forget {d free a} : Old.Copyable d free a → Copyable d free a :=
  fun ⟨n,p,_,c⟩ => ⟨n,p,c⟩

theorem same {d free a} (sn : SN a) : Copyable d free a ↔ Old.Copyable d free a :=
  ⟨fun h => ⟨_,(Yuta.Decision.Total.reaches sn).1,(Yuta.Decision.Total.reaches sn).2,(copiesNF sn).mpr h⟩,forget⟩

open Discarded in
/-- A function that may be called many times passes immediately. Its domain
can be Ω, whose only parallel reduct is itself. -/
theorem differ : ∃ d free a, Copyable d free a ∧ ¬ Old.Copyable d free a := by
  have fixed : ∀ {t}, Par omega t → t = omega := by
    intro t p
    have dupN : settled dup = true := by simp [dup,settled,Yuta.Term.step]
    cases p with
    | app l r => rw [← Compute.stable l dupN,← Compute.stable r dupN]; rfl
    | beta l r =>
      rw [← Compute.stable l (by simp [settled,Yuta.Term.step]),← Compute.stable r dupN]
      exact Option.some.inj spin
  have stuck : ∀ {t n}, Star t n → t = omega → n = omega := by
    intro t n p
    induction p with
    | refl => exact id
    | cons p _ ih => rintro rfl; exact ih (fixed p)
  refine ⟨{},fun _ => false,.pi .many .index omega (.univ 0),⟨_,.refl,by rw [copies]⟩,?_⟩
  rintro ⟨_,p,s,_⟩
  obtain ⟨_,_,rfl,l,_⟩ := p.pi
  rw [stuck l rfl] at s
  simp [settled,omega,dup,Yuta.Term.step] at s

#print axioms copiesPar
#print axioms copiesStar
#print axioms same
#print axioms differ
#print axioms copyR
#print axioms Yuta.Admission.Copyable.sub
end Yuta.Admission.Unsettled
