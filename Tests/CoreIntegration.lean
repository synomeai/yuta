import YutaCore.Integration
import Tests.CoreUsage
import Tests.CoreFormation

namespace YutaCore.IntegrationTests
open YutaUsage
open UsageTests

private theorem casesTwo : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
private theorem onlySlot (i : Fin 1) : i = 0 := by omega

-- Replace a linear value with a call using an erased linear argument.
def call : Sub 1 2 := fun _ => applied
def callPlan : Plan.Images 1 2 := fun _ => plan

theorem slot : Accepted (one lin) (.var 0) (.univ 0) (.var 0) := by
  refine ⟨(Typed.var 0).inContext (oneWF _),.bind .nil trivial ?_,trivial,trivial,.var,?_⟩
  · simp [Allows,lin,PassMode.many]
  · intro i; rw [onlySlot i]; exact singleUse

theorem callOK : Admissible (one lin) env call callPlan (.var 0) := by
  refine ⟨⟨oneWF _,sinkOk.typed.context,?_⟩,sinkOk.context,fun _ => sinkOk.source,?_,
    fun _ _ => sinkOk.usage,?_⟩
  · intro i; rw [onlySlot i]; exact sinkOk.typed.derives
  · intro i c
    rcases (casesTwo i) with rfl|rfl <;>
      rcases (casesTwo c) with rfl|rfl <;> decide
  · rw [← Plan.replaceDemand]; exact sinkOk.budget

example : Accepted env applied (.univ 0) plan := slot.substitute callOK
example : plan.demand = act (Plan.columns callPlan) (Plan.var (0 : Fin 1)).demand :=
  (slot.integrated callOK sinkOk).2.1

-- Substitute under both binders of split. No final acceptance oracle.
def pairImage : Plan.Images 1 0 := fun _ => .pack .index lin .missing .missing
example : Accepted .nil Tests.repack sigTy
    (.split .index lin (.pack .index lin .missing .missing) (.pack .index lin .missing (.var 0))) := by
  have w : Admissible pairEnv .nil (fun _ => Tests.packed) pairImage repackPlan := by
    refine ⟨⟨repackOk.typed.context,.nil,?_⟩,.nil,?_,fun i => Fin.elim0 i,
      fun _ _ => .pack .refl .skip .univ,fun i => Fin.elim0 i⟩
    · intro i; rw [onlySlot i]; exact ⟨_,Tests.packedTyped,Path.refl.join⟩
    · simp [Tests.packed,Tests.sigTy,Tests.lin,Valid,Allows,PassMode.many]
  exact repackOk.substitute w

-- An index is allowed to mention a term with no consuming derivation.
def idx := Ctx.bind .nil .index (.pi .once lin (.univ 0) (.univ 1))
def indexed : Term 1 := .pack
  (.sigma .index lin (.pi .once lin (.univ 0) (.univ 1)) (.univ 1)) (.var 0) (.univ 0)
def skipped : Plan 1 := .pack .index lin .missing .missing
def unusedPlans : Plan.Images 1 0 := fun _ => .missing
example : Uses .nil true (sub (fun _ => dropArg) indexed) (skipped.replace unusedPlans) := by
  have a : Uses idx true indexed skipped := .pack .refl .skip .univ
  apply a.substitute
  · intro i; rw [onlySlot i]
    exact ⟨_,.lam .univ .refl .univ,Path.refl.join⟩
  · exact fun i => Fin.elim0 i
  · intro i nz; exact False.elim (nz rfl)
example : ¬ Uses .nil true dropArg p := dropRejected

-- A typed image and a passing final count still allow a hidden capture.
def keep : Plan.Images 1 1 := Plan.var
example : TypedSub (one shared) (one lin) Term.var := by
  refine ⟨oneWF _,oneWF _,?_⟩
  intro i; rw [onlySlot i]; exact ⟨_,.var _,Path.refl.join⟩
example : Uses (one shared) true (closure .many) (.lam .index (.var 1)) :=
  .lam .var zeroUse (fun _ i => by rw [onlySlot i]; exact .inl rfl)
example : Budget (one lin) (act (Plan.columns keep) (Plan.lam .index (.var 1)).demand) := by
  intro i; rw [onlySlot i]; decide
example : ¬ Upper (one shared) (one lin) (Plan.columns keep) := by
  intro u
  have bad := u 0 0
  revert bad
  decide

-- Distinct slots pass. A separate map to the same physical key fails.
def slots := Ctx.bind (one lin) lin (.univ 0)
def both : Demand 2 := fun _ => 1
def aliasMap : Mat D 1 2 := fun _ _ => 1
example : Budget slots both := by
  intro i; rcases (casesTwo i) with rfl|rfl <;> decide
example : ¬ Budget (one lin) (act aliasMap both) := by
  intro b
  have bad := b 0
  revert bad
  decide

end YutaCore.IntegrationTests
