import Yuta.Surface_PoolWorker
import Yuta.Surface_WasmMemory_Exits
open Surface.Wasm Memory Memory.Path Pool LinearIR LinearIR.Rows
namespace Coverage
open LinearIR.Rows.Multi

def classify (ts : Types) (id : Nat) (f : Body) : Except String Unit := do
  let some sig := ts.fns[id]?.join | throw "no ownership candidate"
  let _ ← (localPlan ts id f sig).mapError fun r => s!"localPlan {repr r}"
  let a ← checked (Facts.bindRow {} (List.range f.params) sig.args)
  let _ ← synth (targets ts) ts (inputs ts) (budget f) a.val [] (tasks (f.code,f.last))
  return ()

end Coverage
