import Tests.WasmMemoryTable
import Yuta.Surface_WasmMemory_Workers
import Yuta.Surface_WasmMemory_Branches

open Surface.Wasm Memory Memory.Path Pool LinearIR LinearIR.Rows LinearIR.Rows.Multi
namespace TailWorkers

-- Zero repeats locally, one enters the other worker, two returns the root.
def fn (j : Nat) : Body :=
  ⟨2,1,2,[],.switch (.var 0) [
    ([],.again [.const 1,.var 1]),
    ([],.call j [.const 2,.var 1]),
    ([],.give [.var 1])]⟩
def sig : Signature := ⟨[none,some "L"],[some "L"]⟩
def table : Workers := {
  defs := [("L",[[],[none]])], fns := #[some sig,some sig], captures := #[]
  body := fun i => fn (if i = 0 then 1 else 0)
  ctx := fun _ => ⟨{},⟨[]⟩,Workers.unused,{}⟩
  abi := {} }
def cert (i : Nat) : Certificate := match localPlan (table.types i) i (table.body i) sig with
  | .ok d => d
  | .error _ => ⟨[],⟨[]⟩,by simp,by simp,by simp⟩
def a : Facts := {roots := [(1,.cell "L")],log := [.put 1]}

theorem checked : table.Checked := by
  constructor
  intro i decl hit
  match i with
  | 0 | 1 =>
    change some sig = some decl at hit
    cases hit
    refine ⟨cert 0,a,rfl,rfl,populated_of_check (n := 5) rfl,rfl,rfl,?_⟩
    exact Coverage.of_check (Coverage.synth _ _ _ 8 _ _ _) rfl
  | n+2 => simp [table] at hit

def args (k : Nat) (v : Value) : List Value := [(k,0),v]

def unpack : UnpackTable := ⟨#[],#[]⟩
theorem valid : unpack.Valid table.abi :=
  Coverage.of_check (Coverage.checkedUnpack _ _) rfl

noncomputable def twice (h : Heap) (v : Value) :
    Workers.Eval table unpack (.enter 0 h (args 0 v)) (.ok (h,[v])) := by
  refine .enter (.step (.endCase (b := ([],.again [.const 1,.var 1])) rfl) (.again .again ?_))
  refine .enter (.step (.endCase (b := ([],.call 1 [.const 2,.var 1])) rfl) (.tail .tail rfl ?_))
  exact .enter (.step (.endCase (b := ([],.give [.var 1])) rfl) (.give .give))

example {ns xs} (h : Heap) (v : Value) (entry : table.Input 0 h (args 0 v) sig ns xs []) :
    Reply table.defs h ns xs [] sig.result h [v] :=
  (Workers.direct checked valid entry (twice h v)).2 _ _ rfl

-- This selector is independent of the still pending tag. It uses a bin
-- result, and the nested constant switch can discard the pending row.
def pending : Body := ⟨1,1,4,[
  .set 1 (.tag (.var 0)),.set 2 (.bin .add (.const 0) (.const 1)),
  .switch (.var 2) [([],[.const 1]),([],[.const 0])] [3]],
  .switch (.const 0) [([],.give [.var 3])]⟩
def ts : Types := {
  defs := [("L",[[none]])], fns := #[some ⟨[some "L"],[none]⟩],
  info := {matchesData := [(1,"L")],joins := [(3,.num)]}}
#guard (Coverage.classify ts 0 pending).isOk

end TailWorkers
