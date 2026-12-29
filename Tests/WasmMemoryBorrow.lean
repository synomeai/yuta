import Yuta.Surface.PoolBorrow
import Yuta.Surface.WasmMemory.Forward
import Tests.WasmMemoryCoverage
import Yuta.Surface.WasmMemory.BorrowTable

open Surface.Wasm Memory Memory.Path LinearIR LinearIR.Rows.Multi Borrow Coverage
namespace BorrowCoverage
def allOrdinary (shapes : IR.Shapes) (fs : Array Body) (infos : Array IR.Info) :
    Except String (Evidence (Borrow.Table.CheckedAll
      ⟨fun i => fs[i]?.getD default,fun i => infos[i]?.getD {},{}⟩
      ⟨shapes,infos.map (·.sig)⟩)) := do
  let ok ← allAt infos.toList (fun j info => Borrow.Checked ⟨shapes,infos.map (·.sig)⟩
    info.sig (fs[j]?.getD default))
    fun j info _ => body ⟨shapes,infos.map (·.sig)⟩ info (fs[j]?.getD default)
  return ⟨by
    intro j sig hit
    change (infos.map (·.sig))[j]? = some sig at hit
    rw [Array.getElem?_map] at hit
    obtain ⟨info,e,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ok.down j info (by simpa using e)⟩


end BorrowCoverage
