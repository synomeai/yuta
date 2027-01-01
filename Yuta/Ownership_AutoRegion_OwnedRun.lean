import Yuta.Ownership_AutoRegion_CertifiedMinimum
import Yuta.Surface_Witness

/-! Ownership evidence for the actual surface result, including parsed CLI
arguments. The closing condition refers to the world after input checking. -/
namespace Surface
open Yuta.Term AutoRegion.Joint.Closure.IssuedRun

/-- The printed data comes from the very heap covered by the certificate.
An open scope may contain neutral values and makes no heap claim. -/
theorem World.RunResult.owned {α : Type} {w : World} {key inputs text} {read : α → Err Syn}
    (ok : w.RunResult key inputs read text) :
    ∃ world scope call ty view result,
      w.prepareRun key inputs read = .ok (world, scope, call, ty) ∧
      world.env.kernel.NormalView call ty view ∧
      world.readView ty view = some result ∧
      {world with readers := some scope, shapes := []}.print [] result = text ∧
      let d := world.env.kernel
      ∀ h : d.isClosed, ∃ c : d.Call call, d.compileCall call ty = some c ∧
        let whole := d.isClosed_iff.mp h
        Certified c whole ∧
        let r := runClosed c whole
        heapView d.families r.value.2 limit r.value.1 = .ok view ∧
        r.value.2.size ≤ r.peak ∧
        ∀ capacity, r.peak ≤ capacity ↔ ∀ n, r.sizes n → n ≤ capacity := by
  obtain ⟨world,scope,call,ty,view,result,prepared,⟨_,seen⟩,normal,decoded,printed⟩ := ok
  refine ⟨world,scope,call,ty,view,result,prepared,normal,decoded,printed,?_⟩
  intro d h
  unfold Kernel.runView Kernel.runViewUsing at seen
  rw [dite_eq_left h] at seen
  split at seen
  · contradiction
  rename_i c hit
  exact ⟨c,hit,certifiedMinimum c _,seen,returned_le_peak c _,(runClosed c _).fits⟩

#print axioms World.RunResult.owned
end Surface
