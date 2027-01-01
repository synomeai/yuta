import Yuta.Surface_Pool
import Yuta.Surface_IRCheck
import Yuta.Surface_WasmMemory_Uniform
open Surface.Wasm
namespace CrossSite
def shared := IR.Kind.data "T" false
def own := IR.Kind.data "T" true
def shapes : IR.Shapes := [("T",[[],[.num]])]
def info : IR.Info := {
  sig := {args := [shared,.num], result := [own,.num]}
  locals := [(0,shared),(1,.num),(2,shared),(3,.num),(4,.num)]
  cells := [(2,"T",1,2)], joins := [(2,shared)]
  matchesData := [(3,"T"),(4,"T")] }
def readTag := Ins.set 3 (.tag (.var 2))
def f : Fn := ⟨2,2,5,[
  .switch (.var 1) [
    ([.set 2 (.make [.const 1,.const 42] (some "T")),readTag],[]),
    ([.switch (.const 0) [([],[.var 0])] [2],readTag],[])] [],
  .set 4 (.tag (.var 0))],[.const 0,.var 4]⟩
def ts : Pool.Types := {info, defs := [("T",[[],[none]])]}
#guard Deep.Check.locals f.plain
#guard (IR.Check.program shapes #[info] #[f]).isOk
#guard Pool.ownership info |>.isSome
def cert := Pool.localPlan ts 0 f.plain ⟨[none,none],[some "T",none]⟩
#guard match cert with | .error .join => true | _ => false
end CrossSite

-- JoinShared after lowering, with the two generated type keys abbreviated.
namespace JoinIR
open Pool
def f : Body := ⟨4,1,15,[],.switch (.var 0) [
  ([],.give [.const 0]),
  ([.set 4 (.bin .sub (.var 0) (.const 1)),
    .switch (.var 2) [
      ([.set 5 (.make [.const 1,.var 4,.var 4] (some "D"))],[.var 5]),
      ([],[.var 1])] [7],
    .set 8 (.tag (.var 7))],
    .switch (.var 8) [
      ([],.again [.var 4,.var 1,.var 2,.var 4]),
      ([.set 12 (.make [.const 1,.var 4] (some "Box"))],.give [.var 12])])]⟩
def sig : Signature := ⟨[none,none,none,none],[some "Box"]⟩
def ts : Types := {
  defs := [("D",[[],[none,none]]),("Box",[[],[none]])],
  fns := #[none,some sig], info := {
    cells := [(5,"D",1,3),(12,"Box",1,2)],
    matchesData := [(8,"D")], joins := [(7,.data "D" false)]}}
#guard match localPlan ts 1 f sig with | .error .join => true | _ => false
end JoinIR

namespace EmptySwitch
open Pool CrossSite
def body : Body := ⟨2,0,4,[],.switch (.var 1) [
  ([.set 2 (.make [.const 1,.const 42] (some "T")),readTag],.give []),
  ([.switch (.const 0) [([],[.var 0])] [2],readTag], .switch (.var 1) [])]⟩
#guard match localPlan ts 0 body ⟨[none,none],[]⟩ with
  | .ok c => Memory.Path.widths c.plan 3 2 == [0,2]
  | _ => false

-- There is a checked prefix to the shared read, but no terminating log for it.
open Memory.Path
def sig : Signature := ⟨[none,none],[]⟩
def cert : Certificate := match localPlan ts 0 body sig with
  | .ok c => c
  | .error _ => ⟨[],⟨[]⟩,by simp,by simp,by simp⟩
theorem accepted : localPlan ts 0 body sig = .ok cert := by rfl
theorem missing : ¬ UniformSites ts body sig cert.plan := by
  intro uniform
  let suffix := Last.switch (.var 1) []
  let sw := Ins.switch (.const 0) [([],[.var 0])] [2]
  let rest := [Task.ins readTag,.last suffix]
  have a : At ts body sig {} (tasks (body.code,body.last)) := .start rfl
  have b : At ts body sig {} (.ins sw::rest) :=
    At.endCase (j := 1) (block := ([sw,readTag],suffix)) a rfl rfl
  have c : At ts body sig {} (.join [2] [.var 0]::rest) :=
    At.choose (j := 0) (code := []) (ys := [.var 0]) b rfl rfl
  have z : At ts body sig {} rest := .join c rfl
  have h := uniform {} 3 2 _ z rfl
  change [0,2] = [] at h; contradiction

example : ¬ Populated ts body sig := fun h => missing (uniform_sites accepted h)
end EmptySwitch
