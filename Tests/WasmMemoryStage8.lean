import Tests.WasmMemoryBorrow
import Tests.WasmMemoryWorkers
import Tests.WasmMemorySharedCall
import Yuta.Surface.WasmMemory.BorrowReturn
import Yuta.Surface.WasmMemory.BorrowProgress

open Surface.Wasm Memory Memory.Path LinearIR LinearIR.Rows.Multi
namespace MemoryStage8

-- No instruction may exhaust a positive budget merely by selecting fuel.
example (h : Heap) (v : Value) : Workers.cost (TailWorkers.twice h v) = 6 := rfl
example (h : Heap) (v : Value) {ns spent}
    (input : TailWorkers.table.Input 0 h (TailWorkers.args 0 v) TailWorkers.sig ns spent []) :
    ∃ out, ∃ e : TailWorkers.table.Eval TailWorkers.unpack (.enter 0 h (TailWorkers.args 0 v)) out,
      Workers.cost e ≤ 3 ∧ (out = .error .fuel → Workers.cost e = 3) ∧
      TailWorkers.table.ReturnedTo h ns spent [] TailWorkers.sig.result out :=
  Workers.progress TailWorkers.checked TailWorkers.valid input 3

example : ¬ Workers.Allowed .unsupported := fun a => a.2 rfl
#guard !(BorrowCoverage.forwarding SharedCall.table SharedCall.env).isOk
#guard (BorrowCoverage.forwarding SharedCall.table (fun _ => [(0,"L")])).isOk

-- Two uses of a closure carrying a box, in ordinary IR. Its body does
-- real arithmetic and is not the projection-only unpack routine.
def box := IR.Kind.data "Box" true
def closureSig : IR.Sig := {
  role := .closure, args := [.clo "F",.num], captures := [box], result := [.num] }
def closure : Body := ⟨2,1,5,[
  .set 2 (.load (.var 0) 8),.set 3 (.tag (.var 2)),.set 4 (.bin .add (.var 3) (.var 1))],
  .give [.var 4]⟩
def caller : Body := ⟨0,2,4,[
  .set 0 (.make [.const 0,.const 42] (some "Box")),
  .set 1 (.make [.const 0,.var 0] none),
  .callPtr [2] (.var 1) [.const 3],
  .callPtr [3] (.var 1) [.const 7]],.give [.var 2,.var 3]⟩
def infos : Array IR.Info := #[
  {sig := closureSig,locals := [(0,.clo "F"),(1,.num),(2,box),(3,.num),(4,.num)]},
  {sig := {result := [.num,.num]},locals := [(0,box),(1,.clo "F"),(2,.num),(3,.num)],
   calls := [(.var 1,closureSig)]}]
def shapes : IR.Shapes := [("Box",[[.num]])]
def schema : Borrow.Schema := ⟨shapes,infos.map (·.sig)⟩
def tab : Borrow.Table :=
  ⟨fun i => #[closure,caller][i]?.getD default,fun i => infos[i]?.getD {},{}⟩

theorem valid : tab.CheckedAll schema :=
  Coverage.of_check (BorrowCoverage.allOrdinary shapes #[closure,caller] infos) (by decide +kernel)

example (n : Nat) : Borrow.Contract schema (tab.execute n) := Borrow.ordinary_safe valid n

#guard !(BorrowCoverage.body schema infos[0]! {closure with code :=
  [.set 2 (.load (.var 0) 16),.set 3 (.tag (.var 2)),.set 4 (.bin .add (.var 3) (.var 1))]}).isOk
#guard !(BorrowCoverage.body schema infos[1]! {caller with code :=
  [.set 1 (.make [.const 0,.const 42] none)]}).isOk
#guard Borrow.complete schema ["Box"]
#guard !Borrow.complete {schema with shapes := [("Box",[[.data "D" false]])]} ["Box"]

-- An old argument may occur twice, but the identical non-tail edge
-- must keep the ordinary function index.
def ctx : Pool.Context := ⟨{fns := #[some ⟨[some "Box",some "Box"],[]⟩]},.borrow,some 1⟩
#guard ((Pool.target ctx 0 [.var 0,.var 0] true).run {}).1 == 1
#guard ((Pool.target ctx 0 [.var 0,.var 0] false).run {}).1 == 0
example (h : Heap) (x : Cell) (lt : x.ptr < h.entry) : Linear h.entry [x,x] :=
  Borrow.Old.linear (h := h) (by simp [Borrow.Old,lt])

-- Width alone allows the bit pattern 8. There is no shared box with
-- that address in the empty ledger.
example : Datum (layout []) 8 [] .num (8,0) [] :=
  ⟨[],by simp,by simp,by simp,.num,by simp [CurrentAt],by decide⟩
example : ¬ Borrow.Typed schema 8 [] (.data "Box" false) (8,0) := by
  rintro ⟨g,_⟩
  change Borrow.Graph schema 8 [] (.data "Box" false) 8 at g
  generalize eq : (8 : Nat) = n at g
  cases g with
  | imm lt => omega
  | node m => contradiction

end MemoryStage8
