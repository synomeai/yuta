import Yuta.Surface_WasmMemory_Field

namespace MemoryPathTests
open Surface.Wasm Surface.Wasm.Memory Surface.Wasm.Memory.Path

def info : IR.Info := {cells := [(0,"T",0,2)],matchesData := [(1,"T")],fields := [(2,1,0,0)]}
def ts : Pool.Types := {defs := [("T",[[none]])],info}
def f : Body := ⟨0,1,3,[.set 0 (.make [.const 0,.const 42] (some "T")),
  .set 1 (.tag (.var 0))],
  .switch (.var 1) [([.set 2 (.load (.var 0) 8)],.give [.var 2])]⟩
def sig : Pool.Signature := ⟨[],[none]⟩
def ctx : Path.Context := {info,plan := ⟨[⟨1,0,[2]⟩]⟩, invoke := fun h _ => .ok (h,[])}
def start : State := {heap := initial 1 0 [2] (fun _ => word 0)}
def okState (m : RunM State) : State := match m with | .ok s => s | _ => start
def madeBox := okState (build start 0 [0,42] {})
def parked := okState (openTag madeBox 1 0 [2])
def selected := Path.arm info parked (.var 1) 0
def done_ := bind selected 2 42 0

#guard match Pool.localPlan ts 0 f sig with
  | .ok cert => widths cert.plan 1 0 == [2] && cert.logs.length == 1
  | _ => false

-- A complete path, including the payload access after tag.
example : Run ctx f start done_ (.give [(42,0)]) := by
  refine ⟨.give [.var 2],?_,.give⟩
  change Steps ctx start
    [.ins (.set 0 (.make [.const 0,.const 42] (some "T"))),
     .ins (.set 1 (.tag (.var 0))),.last f.last] done_ _
  refine .cons (.set (t := madeBox) rfl) (.cons (.set (t := parked) rfl) ?_)
  change Steps ctx parked [.last (.switch (.var 1)
    [([.set 2 (.load (.var 0) 8)],.give [.var 2])])] done_ _
  refine .cons (.endCase (b := ([.set 2 (.load (.var 0) 8)],.give [.var 2])) rfl) ?_
  change Steps ctx selected [.ins (.set 2 (.load (.var 0) 8)),.last (.give [.var 2])] done_ _
  exact .cons (.set (t := done_) rfl) .nil

#guard match call ctx selected [] ⟨0,[],false⟩ none with
  | .ok s => s.tickets.isEmpty &&
    match setExp ctx s 2 (.load (.var 0) 8) with
    | .error (.violation .freedRead) => true
    | _ => false
  | _ => false

#guard match build selected 3 [0,9] {} with
  | .ok s => s.val 3 == s.val 0 &&
    match read s 2 0 1 with | .violation .stale => true | _ => false
  | _ => false

#guard match Pool.validate [[.put 0,.openCell ⟨1,0,[2]⟩],[.put 0,.openCell ⟨1,0,[3]⟩]] with
  | .error .layout => true
  | _ => false

end MemoryPathTests
