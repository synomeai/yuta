import Yuta.Kernel.ResourceSteps
import Yuta.Kernel.Registered
import Yuta.Kernel.CanonicalHeads
import Yuta.Kernel.ComputeEnds
import Yuta.Kernel.SigAction

/-! Identity, composition, budgets, and the four uses of the one action:
local substitution, filling holes, unfolding definitions, linking. -/
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D Q Mode Fits Rig rank)

variable {d e f : Env} {θ η : SigMap}

/-! Morphisms and substitutions compose -/

theorem SigMap.actComp (η θ : SigMap) (t : Expr) : (η.comp θ).act t = η.act (θ.act t) := by
  induction t using Expr.rec
    (motive_2 := fun xs => xs.map (η.comp θ).act = (xs.map θ.act).map η.act) with
  | _ => simp_all [SigMap.act,SigMap.comp]

/-- `(η,r)` after `(θ,s)`: the images of variables go through both. -/
theorem SigMap.stages (cl : η.Closed) (s r : Sub) (t : Expr) :
    run r (η.act (run s (θ.act t))) = run (run r ∘ η.act ∘ s) ((η.comp θ).act t) := by
  rw [actRun cl,runRun,actComp]

theorem SigMap.compRow (η θ : SigMap) (r : Row) : (η.comp θ).row r = η.row (θ.row r) := by
  have eq : (η.comp θ).act = η.act ∘ θ.act := funext (actComp η θ)
  have fld : (η.comp θ).field = η.field ∘ θ.field := by
    funext x
    cases x <;> simp [SigMap.field,SigMap.binder,eq]
  simp [SigMap.row,eq,fld]

/-! Both halves of the action at once -/

/-! Budgets -/

def endpoint (m : Mode → D) (frame : Ctx) : Uses := fun i => ((frame[i]?).map fun b => m b.mode).getD 0

/-! Normal forms are not preserved -/

theorem stuckOpens : ∃ (θ : SigMap) (t : Expr), θ.Closed ∧ (∃ u, computeAt 9 t = .ok u ∧ u = t) ∧
    step (θ.act t) ≠ none := by
  refine ⟨{glob := fun _ => .lam .many .index (.univ 0) (.var 0)},.app (.global "f") (.univ 0),?_,?_,?_⟩
  · intro _ _; simp [up]
  · exact ⟨_,rfl,rfl⟩
  · simp [SigMap.act,step]

#print axioms stuckOpens

theorem kept {u : Uses} {xs : List (Entry × Nat)} {v}
    (ok : (forIn xs PUnit.unit fun (x : Entry × Nat) _ => do
      let r := u x.2
      if (r.get 0 != 0) = true then do
        unless (x.1.binding.mode.weight.get 0 == .many) = true do throw "global capture"
        x.1.binding.close true r
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit) : E PUnit) = .ok v) :
    ∀ x ∈ xs, ((u x.2).get 0 = 0 ∨ x.1.binding.mode.weight.get 0 = .many) ∧
      (x.1.binding.mode.weight.get 1 = 0 → (u x.2).get 1 = 0) := by
  have low : ∀ a b : Q, rank a ≤ rank b → b = 0 → a = 0 := by intro a b; cases a <;> cases b <;> decide
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons,bindOK] at ok
    obtain ⟨r,head,tail⟩ := ok
    by_cases z : (u x.2).get 0 = 0
    · simp [z] at head
      cases head
      exact List.forall_mem_cons.mpr ⟨⟨.inl z,fun _ => low _ _ ((u x.2).ordered 0 1 (by decide)) z⟩,ih tail⟩
    · by_cases m : x.1.binding.mode.weight.get 0 = .many
      · have : (∃ s, r = .yield s) ∧ Fits x.1.binding.mode (u x.2) := by
          simp only [bne_iff_ne,ne_eq,z,not_false_eq_true,ite_true,m,beq_self_eq_true,bindOK,pureOK] at head
          obtain ⟨_,fits,eq⟩ := head
          exact ⟨⟨_,eq.symm⟩,closed fits⟩
        obtain ⟨⟨_,rfl⟩,fits⟩ := this
        exact List.forall_mem_cons.mpr ⟨⟨.inr m,low _ _ (fits 1).2⟩,ih tail⟩
      · simp [z,m,throw] at head
        contradiction

/-- At run time `u` reads no global that is absent at run time. -/
def Ghost (frame : Ctx) (u : Uses) :=
  ∀ i b, frame[i]? = some b → b.mode.weight.get 1 = 0 → (u i).get 1 = 0

theorem captureUpper {g : Ctx} {u : Uses} (h : Capture g u) : Usage.Upper g u := by
  intro i b found
  rcases h i b found with m | z
  · rw [m]; cases (u i).get 0 <;> decide
  · rw [z]; exact Nat.zero_le _

/-! Programs filled after checking -/

end Yuta.Metatheory
