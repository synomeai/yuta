import Tests.WasmMemoryStage9
open Surface.Wasm Memory Memory.Path LinearIR LinearIR.Rows.Multi MemoryStage9

namespace MemoryGate
open PoolCheck

-- The second arm has no continuation to log. The ordinary checker
-- accepts this body, but its worker fails the population check.
def emptyArm : Body := {src[1]! with last := .switch (.const 0) [([],.give [.var 0]),([],.switch (.const 0) [])]}
def badLayouts : IR.Shapes := [("B",[[],[.data "D" false]]),("D",[[]])]
def good := IR.Kind.data "C" true
def batch : Input := {
  fs := #[src[0]!,emptyArm,{src[0]! with last := .call 3 [.var 0]},emptyArm,
    {src[0]! with last := .call 5 [.var 0]},src[1]!]
  infos := #[infos[0]!,infos[1]!,infos[0]!,infos[1]!,
    {sig := {api with args := [good], result := [good]},locals := [(0,good)]},
    {sig := {idSig with args := [good], result := [good]},locals := [(0,good)]}]
  exports := [("a",0),("b",2),("c",4)]
  layouts := ("C",[[]])::badLayouts }

#guard match select batch with
  | .ok s => s.removed.toList.map Prod.fst == [1,3] &&
      s.report.originals == #[0,1,2,3,4,5,5] && s.report.bodies[0]? == src[0]? &&
      s.report.bodies[4]?.any (·.last == .call 6 [.var 0]) && s.verdict.accepted
  | _ => false

#guard match select source with
  | .ok s => included s #[false,false] 0 && !included s #[false,true] 0
  | _ => false

def v := inspect source report
#guard v.accepted
#guard !(inspect source {report with guarded := report.guarded+1}).accepted
#guard !(inspect source {report with plans := #[none,none,none]}).accepted
#guard !(inspect source {report with originals := #[0,1,0]}).accepted
#guard !(inspect {source with exports := []} report).accepted
#guard (inspect {source with layouts := badLayouts} report).accepted
#guard !validates m v ⟨(· == 0),false⟩
#guard !validates m {v with globalError := some "invalid"} .all
#guard !validates m {v with errors := #[none,none,some "worker"]} ⟨fun _ => false,false⟩
#guard validates m {v with errors := #[none,some "unused",none]} ⟨(· != 1),false⟩
-- One indirect edge reaches every closure, even with a cycle.
#guard propagate #[[1],[3],[0],[2]] #[none,some "bad",none] == #[some 1,some 1,some 1,some 1]
#guard (exclusions report infos #[false,true] none v.errors) ==
  #[none,some "direct reuse",some "direct reuse"]

-- The indirect hub must be disallowed if even one closure is omitted.
def closureSig : IR.Sig := {idSig with role := .closure}
def closureModel : Mixed.Image := {m with D := {D with signatures := #[api,closureSig,idSig]}}
#guard validates closureModel v ⟨(· != 1),false⟩
#guard !validates closureModel v ⟨(· != 1),true⟩
def indirectReport : Pool.Report :=
  {report with bodies := #[{src[0]! with last := .callPtr (.var 0) []},src[1]!,src[1]!]}
def indirectInfos : Array IR.Info := #[infos[0]!,{sig := closureSig,tables := [(0,1,2)]}]
#guard (exclusions indirectReport indirectInfos #[] none v.errors)[1]? == some (some "rows or tables")
#guard (propagate (callers indirectReport indirectInfos) #[none,some "bad",none])[0]? == some (some 1)
#guard !Mixed.check ⟨fun _ => true,false⟩ m 0 4 true [.last (.callPtr (.var 0) [])]
#guard !Mixed.check ⟨fun _ => true,false⟩ m 0 4 true
  [.ins (.callPtr [] (.var 0) []),.last (.give [])]
#guard globalIssue source report {m with w := {w with fns := #[]}} == some "signature count"
#guard globalIssue source report {m with keys := ["unknown"]} == some "result layouts"
#guard globalIssue source report {m with p := {m.p with infos := #[{sig := api,unpack := true}]}} ==
  some "invalid unpack"

-- Rejection travels against the call direction, also when the first
-- pass has already visited the callers.
def chain (n : Nat) : Input := {
  fs := #[src[0]!] ++ (Array.ofFn fun i : Fin n =>
    {src[1]! with last := .call (i.val+2) [.var 0]}) ++
    #[{src[1]! with last := .give [.const 0]}]
  infos := #[infos[0]!] ++ Array.replicate (n+1) infos[1]!
  exports, layouts := D.shapes }

#guard match select (chain 32) with
  | .ok s => s.report.rejected == 33 && s.report.bodies.size == 34 &&
    s.verdict.accepted && included s #[] 0
  | _ => false

#guard closedKeys [("A",[[.data "B" true]]),("B",[[.data "A" true]]),
  ("C",[[.data "D" true]]),("D",[[.data "C" true,.data "A" false]]),
  ("E",[[.data "missing" true]])] == ["A","B"]

#guard (Coverage.rootNames (List.range 128)).isOk
#guard !(Coverage.rootNames ((List.range 128) ++ [17])).isOk

end MemoryGate
