import Yuta.Kernel.OneContext.Walk

/-! Comparison with the former judgment. Only the decision procedure needs
a normal form. The reduction lemmas themselves live in Copies. -/
namespace OneContext.Unsettled
open UK2 UK3 Expr
open Param (Sig)

abbrev Copyable := OneContext.Copyable

def Old.Copyable (d : Sig) (free : Nat → Bool) (a : Expr) :=
  ∃ n, Star a n ∧ UK2.normal true n = true ∧ copies d free n = true

theorem copiesPar {d free t u} (h : copies d free t = true) (p : Par t u) : copies d free u = true :=
  OneContext.copiesPar h p

theorem copiesStar {d free t u} (h : copies d free t = true) (p : Star t u) : copies d free u = true :=
  OneContext.copiesStar h p

theorem forget {d free a} : Old.Copyable d free a → Copyable d free a :=
  fun ⟨n,p,_,c⟩ => ⟨n,p,c⟩

theorem same {d free a} (sn : SN a) : Copyable d free a ↔ Old.Copyable d free a :=
  ⟨fun h => ⟨_,(M1.Total.reaches sn).1,(M1.Total.reaches sn).2,(copiesNF sn).mpr h⟩,forget⟩

abbrev copyR {d free a} (sn : SN a) : Decidable (Copyable d free a) := OneContext.copyR sn

open Discarded in
/-- A function that may be called many times passes immediately. Its domain
can be Ω, whose only parallel reduct is itself. -/
theorem differ : ∃ d free a, Copyable d free a ∧ ¬ Old.Copyable d free a := by
  have fixed : ∀ {t}, Par omega t → t = omega := by
    intro t p
    have dupN : UK2.normal true dup = true := by simp [dup,UK2.normal,UK2.step]
    cases p with
    | app l r => rw [← Par.stable l dupN,← Par.stable r dupN]; rfl
    | beta l r =>
      rw [← Par.stable (allowGlobals := true) l (by simp [UK2.normal,UK2.step]),← Par.stable r dupN]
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
  simp [UK2.normal,omega,dup,UK2.step] at s

#print axioms copiesPar
#print axioms copiesStar
#print axioms same
#print axioms differ
#print axioms copyR
#print axioms OneContext.Copyable.sub
end OneContext.Unsettled
