import Yuta.Kernel_Validity
import Yuta.Kernel_EnvironmentNormalization

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

abbrev TypeOf (d : Env) (g : Ctx) := Yuta.Typing.HasSort (TypesWith Listed (asSig d) g)

inductive Definitions (base : Env) : List Entry → Prop where
  | empty : Definitions base []
  | define {es : List Entry} {e : Entry} {body : Expr} :
      Definitions base es → Delta.Fresh es e.name → e.source = .definition body →
      TypeOf {base with globals := es} [] e.binding.ty →
      TypesWith Listed (asSig {base with globals := es}) [] body e.binding.ty →
      SharingEvidence (Shareable base.data) e.binding →
      (∃ u, Spends {base with globals := es} [] body u ∧ CapturesOnlyReusable es u) →
      Definitions base (e::es)

structure ValidEnv (d : Env) : Prop where
  scope : LocalDeclarations d
  families : Registered d.families
  registry : Registry d.families d.data
  globals : Definitions {d with globals := []} d.globals

theorem emptyValid : ValidEnv {} := ⟨by simp [LocalDeclarations],trivial,.empty,.empty⟩

variable {d : Env}

theorem auditRegistry (ok : d.audit true = .ok ()) : Registry d.families d.data := by
  refine (auditFold ok (fun e => Registry e.families e.data) .empty ?_).1
  intro e k b f out _ reg _ safe _
  cases b with
  | false => exact .opaque reg
  | true =>
    refine .data reg ?_
    intro binder mem paid
    obtain ⟨a,comp,shape⟩ := storedEvidence (safe rfl) mem paid
    obtain ⟨red,n⟩ := Compute.correct comp
    exact ⟨a,red,stableOfSettled n,(shareShape_iff _ _).mp shape⟩

theorem auditDefinitions (ok : d.audit true = .ok ()) :
    Definitions {d with globals := []} d.globals := by
  refine Delta.fold (d := d) (Delta.familyPrefix ok)
    (fun es _ => Definitions {d with globals := []} es) .empty ?_
  intro es ds e body prev src check fresh _ _ _
  obtain ⟨_,_,⟨_,i,j,u⟩,val,read⟩ := Delta.extendRead check
  obtain ⟨_,p,same,cap⟩ := read body src
  exact .define prev fresh src ⟨i,(sound _ _ j).conv (level u)⟩ (convert (sound _ _ p) same)
    (validatedEvidence val) ⟨_,counts _ _ p,cap⟩

private theorem localTel_iff (n : Nat) (g : Ctx) : scopedTel n g = true ↔ LocalTel n g := by
  induction g generalizing n with
  | nil => simp [scopedTel,LocalTel]
  | cons b bs ih => simp [scopedTel,LocalTel,Fixed,fixedAt,ih]

theorem scope_iff : d.scoped = true ↔ LocalDeclarations d := by
  simp only [Env.scoped,LocalDeclarations,Bool.and_eq_true,List.all_eq_true,familyScoped,
    rowClosed,localTel_iff,fixedAt,Fixed,beq_iff_eq]

theorem auditSound (ok : d.audit true = .ok ()) : ValidEnv d :=
  ⟨scope_iff.mp (Env.auditScoped ok),auditRegistered ok,auditRegistry ok,auditDefinitions ok⟩

#print axioms auditSound
end Yuta.Decision.Total
