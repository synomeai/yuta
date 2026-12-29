import Tests.WasmMemoryCoverage
import Yuta.Surface.WasmMemory.Workers
import Yuta.Surface.WasmMemory.Branches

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
  abi := {}
  api := ⟨⟨fun _ _ => [],fun _ _ => [],fun _ _ _ => False⟩,fun _ _ => False,fun ns _ _ => ns⟩ }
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

theorem twice (h : Heap) (v : Value) :
    Workers.Chain table 0 h (args 0 v) 1 h (args 2 v) := by
  have loop : Workers.Chain table 0 h (args 0 v) 0 h (args 1 v) :=
    .again (s := table.start 0 h (args 0 v)) .nil
      ⟨.again [.const 1,.var 1],.cons (.endCase (b := ([],.again [.const 1,.var 1])) rfl) .nil,.again⟩
  exact .tail (s := table.start 0 h (args 1 v)) (req := ⟨1,args 2 v,false⟩) loop
    ⟨.call 1 [.const 2,.var 1],.cons (.endCase (b := ([],.call 1 [.const 2,.var 1])) rfl) .nil,.tail⟩

example (h : Heap) (v : Value) (entry : table.Entry 0 h (args 0 v) sig.result) :
    ∃ ns, Backed h ns ∧ Outgoing (table.types 1) {heap := h} ns sig.result [v] := by
  have last : Run (table.ctx 1) (table.body 1) (table.start 1 h (args 2 v))
      (table.start 1 h (args 2 v)) (.give [v]) :=
    ⟨.give [.var 1],.cons (.endCase (b := ([],.give [.var 1])) rfl) .nil,.give⟩
  exact ((Workers.safe_closed checked rfl (fun _ => rfl) entry (twice h v)).2 _ _ last).2.2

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
