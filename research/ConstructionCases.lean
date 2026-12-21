import YutaLang.Open
import YutaRun.Machine

namespace ConstructionCases
open YutaLang

def test : YutaLang.E String := do
  let bs ← [include_str "../Examples/B0/Flip.yuta", include_str "../Examples/B0/Restore.yuta",
    include_str "../Examples/B0/Twice.yuta", include_str "../Examples/B0/RoundTrip.yuta",
    include_str "CSRoutes.yuta"].mapM YutaLang.parse
  for (names,mention,reads) in [(["Impl.Twice","Proof.RoundTrip"],true,true),
      (["Impl.Skip","Proof.SkipLaw"],false,false), (["Impl.IndexOnly","Proof.IndexLaw"],true,false)] do
    let client ← prepareOpen 32 bs.flatten "Flip" "Restore" names
    let some i := (List.finRange client.input.tel.n).find? (fun i => (client.input.tel.slots i).name == "flip")
      | throw "missing flip"
    let some o := (List.finRange client.output.tel.n).find? (fun i => (client.output.tel.slots i).name == "run")
      | throw "missing run"
    unless YutaLink.mentions (client.mapping.term o) i == mention &&
        (client.mapping.plan o).reads i == reads do throw s!"unexpected dependency {names}"
    for (file,name) in [(include_str "../Examples/B0/Direct.yuta","Direct"),
        (include_str "../Examples/B0/Rebuild.yuta","Rebuild")] do
      let [.provider d,.provider h] ← parse file | throw "provider"
      let out ← client.bind 32 [d,h] ["Impl." ++ name, "Proof." ++ name ++ "Law"]
      let some (.pair op .absent) := YutaRun.emit out.plan | throw "emission"
      let code := YutaRun.Code.app (.app op .absent) (.slot 0)
      for (a,b) in [(11,23),(0,255),(37,37)] do
        let inp := YutaRun.Value.pair (.atom .left a) (.atom .right b)
        let .pair (.atom .left l) (.atom .right r) ← YutaRun.eval 128 [inp] code | throw "origin"
        unless l == a && r == b do throw "bytes"
  match prepareOpen 32 bs.flatten "Flip" "Restore" ["Impl.Once","Proof.Wrong"] with
  | .ok _ => throw "invalid proof accepted"
  | .error e => return e

#guard (test.toOption.map (fun e => e.contains "Fault.mismatch")) == some true
end ConstructionCases
