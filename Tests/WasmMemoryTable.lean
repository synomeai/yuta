import Yuta.Surface_PoolDecide
import Tests.WasmMemoryCoverage
import Yuta.Surface_WasmMemory_Composition
import Yuta.Surface_WasmMemory_Branches

open Surface.Wasm Memory Memory.Path Pool LinearIR LinearIR.Rows LinearIR.Rows.Multi
namespace Coverage

def worker (w : Workers) (i : Nat) (sig : Signature) (env : Nat → Multi.Env := fun _ => []) :
    Except String (Evidence (∃ cert a,
      localPlan (w.types i) i (w.body i) sig = .ok cert ∧ (w.ctx i).plan = cert.plan ∧
      Populated (w.types i) (w.body i) sig ∧
      Facts.bindRow {} (w.params i) sig.args = .ok a ∧
      attach (w.params i) sig.args [] = some a.roots ∧
      Multi.Program w.abi (w.types i) (env i) a [] (tasks ((w.body i).code,(w.body i).last)))) := do
  let recd ← checkWorker w i sig env
  return ⟨by
    obtain ⟨cert,a,ok,plan,pop,bind,attach,prog⟩ := recd.down
    exact ⟨cert,a,ok,plan,populated_of_check pop,bind,attach,prog⟩⟩

def checkedWorkers (w : Workers) (env : Nat → Multi.Env := fun _ => []) :
    Except String (Evidence (w.CheckedFor env)) := do
  let table ← allAt w.fns.toList (fun i sg => ∀ sig, sg = some sig →
    ∃ cert a, localPlan (w.types i) i (w.body i) sig = .ok cert ∧
      (w.ctx i).plan = cert.plan ∧ Populated (w.types i) (w.body i) sig ∧
      Facts.bindRow {} (w.params i) sig.args = .ok a ∧
      attach (w.params i) sig.args [] = some a.roots ∧
      Multi.Program w.abi (w.types i) (env i) a [] (tasks ((w.body i).code,(w.body i).last)))
    fun i sg _ => do
      match (dependent := true) sg with
      | none => return ⟨by simp⟩
      | some sig =>
        let ok ← worker w i sig env
        return ⟨by intro sg eq; cases eq; exact ok.down⟩
  return ⟨⟨by
    intro i sig hit
    cases e : w.fns[i]? with
    | none => rw [e] at hit; contradiction
    | some sg => exact table.down i sg (by simpa using e) sig (by rwa [e] at hit)⟩⟩

end Coverage
