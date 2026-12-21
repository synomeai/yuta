import YutaLang.Open
import YutaRun.Machine
namespace RequirementCases
open YutaLang

def checkSelection (ids : List String) : E String := do
  let blocks ← parse (include_str "RequirementCodec.yuta")
  let pkg ← load 64 blocks "Codec"
  let out ← assemble 64 pkg ids
  let some (.pair enc (.pair dec .absent)) := YutaRun.emit out.plan | throw "layout"
  let code := YutaRun.Code.app (.app dec .absent) (.app (.app enc .absent) (.slot 0))
  for (a,b) in [(0,255),(42,42),(19,0)] do
    let input := YutaRun.Value.pair (.atom .left a) (.atom .right b)
    let .pair (.atom .left x) (.atom .right y) ← YutaRun.eval 128 [input] code | throw "origins"
    unless x == a && y == b do throw "content"
  return "accepted"

def choices := [["Impl.Save","Impl.Read","Proof.Both"],
  ["Impl.SaveRev","Impl.ReadRev","Proof.Rev"],
  ["Impl.Save","Impl.ReadRev","Proof.Mixed"],
  ["Impl.SaveRev","Impl.Read","Proof.MixedRev"],
  ["Impl.Save","Impl.ReadRev","Proof.Both"],
  ["Impl.Save","Impl.Read"]]
def classify (ids : List String) :=
  match checkSelection ids with
  | .ok s => s
  | .error s => if s.contains "Fault.mismatch" then "mismatch" else s

#guard choices.map classify == ["accepted","accepted","mismatch","mismatch",
  "Proof.Both needs Impl.Read","expected exactly one provider for inverse"]
end RequirementCases
