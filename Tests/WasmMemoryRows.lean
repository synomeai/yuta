import Tests.WasmMemoryCoverage
import Yuta.Surface_WasmMemory_Branches
import Yuta.Surface_IRCheck

open Surface.Wasm Memory Memory.Path Pool LinearIR
namespace SwapChildren
open LinearIR.Rows

def leaf := IR.Kind.data "L" true
def pair := IR.Kind.data "P" true
def rebuild : List Ins := [
  .set 2 (.load (.var 0) 16), .set 3 (.load (.var 0) 8),
  .set 4 (.make [.const 1,.var 2,.var 3] (some "P"))]
def body : Fn := ⟨1,1,6,[.set 1 (.tag (.var 0)),
  .switch (.var 1) [([],[.const 0]),(rebuild,[.var 4])] [5]],[.var 5]⟩
def ts : Types := {defs := [("P",[[],[some "L",some "L"]]),("L",[[none]])], info := {
  sig := {args := [pair],result := [pair]}
  locals := [(0,pair),(1,.num),(2,leaf),(3,leaf),(4,pair),(5,pair)]
  cells := [(4,"P",1,3)],matchesData := [(1,"P")],fields := [(2,1,1,1),(3,1,1,0)]
  joins := [(5,pair)]}}
#guard (IR.Check.program [("P",[[],[leaf,leaf]]),("L",[[.num]])] #[ts.info] #[body]).isOk
def f := body.plain
def sig : Signature := ⟨[some "P"],[some "P"]⟩
def cert : Certificate := match localPlan ts 0 f sig with
  | .ok d => d
  | .error _ => ⟨[],⟨[]⟩,by simp,by simp,by simp⟩
theorem accepted : localPlan ts 0 f sig = .ok cert := by rfl

def a : Facts := {roots := [(0,.cell "P")],log := [.put 0]}
theorem typed : Multi.Program {} ts [] a [] (tasks (f.code,f.last)) :=
  Coverage.of_check (Coverage.synth {} ts [] 20 a [] _) rfl

example {c : Path.Context} {api : Interface} {s : State} {ns : Bank} {fault : Fault}
    (plan : c.plan = cert.plan) (info : c.info = ts.info) (calls : CallEffects api c.invoke)
    (entry : Good s.heap) (clean : s.tickets = []) (back : Backed s.heap ns)
    (reg : c.plan.sizes ⊆ s.heap.sizes) (regCalls : api.required ⊆ s.heap.sizes) (constants : BoundedConstants ts.defs s.heap.start)
    (words : Bounds s) (input : Forest ts.defs (view s) a ns) :
    ¬ Fails c f s (.violation fault) := by
  refine Multi.safe_body (D := layout ts.defs) (ss := []) (Γ := []) (abi := {}) accepted plan info (populated_of_check (n := 10) (by decide +kernel))
    (.empty calls) entry clean back reg regCalls constants words (a := a) rfl typed input
    (by simp) (by simp) (by simp [Multi.Locals])

end SwapChildren
