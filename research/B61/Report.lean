import research.B61.Auto
import YutaLang.Obligations
import Lean.Data.Json
import YutaLang.Replay

namespace B61.Auto
open YutaLang YutaLang.Derivation YutaLang.Rows YutaLang.Laws YutaLang.Symbolic
open Std.Internal.Parsec Std.Internal.Parsec.String
open Lean (Json toJson)

def observe (p : UK35.Bridge.Project) (g : Goal) : E Node := do
  let text ← Replay.run p g.fn (showNode g.input)
  (ws *> nodeP <* eof).run text

def analyze (spec impl : String) : E Json := do
  let s ← readSpec spec
  let gs ← goals s
  let f ← (ws *> implP s <* eof).run impl
  let project ← UK35.Bridge.compile f
  let p := project.source
  let ops ← p.interpret Equation.derive
  let names := p.families.flatMap Family.names ++ f.exports
  let mut pending : List Requirement := []
  let mut mixed := []
  let mut trials := 0
  let mut lines : List (String × String) := []
  let mut splits := 0
  let mut leaves := 0
  let mut direct := 0
  for sig in s.sigs do
    let sub := gs.filter (·.fn == sig.fn)
    coverage s sig sub p.families
    let some op := ops.lookup sig.fn | throw "missing operation"
    let dom ← key s.owner p.families sig.input
    let cod ← key s.owner p.families sig.output
    for g in sub do
      let r ← derive op g
      splits := splits + r.log.splits
      leaves := leaves + r.log.modes.length
      if r.log.pending.isEmpty then
        let b::bs := r.log.modes | throw "empty replay"
        if r.log.splits == 0 then direct := direct+1
        if bs.all (· == b) then
          let line := (if b then "whole " else "fields ") ++ showNode g.input ++ ";"
          lines := (g.law,line)::lines
        else mixed := (g.law ++ " " ++ showNode g.input)::mixed
      for h in r.log.pending do
        let ctx ← variables names dom h.goal.input
        let r : Requirement := ⟨h,dom,cod,ctx⟩
        if let some xs := r.enumerate (64-trials) then
          for (part,_) in xs do
            trials := trials + 1
            match observe project part with
            | .error e => pending := ⟨⟨part,.budget ("execution unavailable: " ++ e),none⟩,dom,cod,[]⟩::pending
            | .ok v =>
              unless v == part.output do
                pending := ⟨⟨part,.mismatch,some v⟩,dom,cod,[]⟩::pending
        else pending := r :: pending
  let mut proof : Option String := none
  if pending.isEmpty && mixed.isEmpty && trials == 0 then
    let mut text := "Proof Derived : Spec." ++ s.owner ++ " for Impl." ++ f.impl ++ " {\n"
    for l in s.laws do
      text := text ++ "  fn " ++ l.name ++ " {\n"
      for (name,line) in lines.reverse do
        if name == l.name then text := text ++ "    " ++ line ++ "\n"
      text := text ++ "  }\n"
    text := text ++ "}\n"
    let _ ← (UK35.Bridge.verify spec impl (some text)).mapError fun e => "legacy replay failed: " ++ e
    proof := some text
  let status := if pending.any (·.source.reason == "ground mismatch") then "counterexample"
                else if !pending.isEmpty then "pending"
                else if trials > 0 then "finite-review"
                else if !mixed.isEmpty then "value-only"
                else "rechecked"
  return Json.mkObj [("status",toJson status),("laws",toJson s.laws.length),
    ("goals",toJson gs.length),("withoutExtraSplit",toJson direct),
    ("finiteTrials",toJson trials),("checkedLeaves",toJson leaves),("splits",toJson splits),
    ("mixed",toJson mixed.reverse),("residuals",toJson (pending.reverse.map Requirement.json)),
    ("proof",toJson proof)]

end B61.Auto

def main (args : List String) : IO UInt32 := do
  let [s,i] := args | IO.eprintln "usage: evidence-review SPEC IMPL"; return 2
  match B61.Auto.analyze (← IO.FS.readFile s) (← IO.FS.readFile i) with
  | .ok report =>
    IO.println report.compress
    if (report.getObjVal? "proof").toOption == some .null then return 3
    return 0
  | .error e => IO.eprintln e; return 1
