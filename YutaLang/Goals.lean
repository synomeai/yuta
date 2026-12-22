import YutaLang.Symbolic
import Lean.Data.Json

/-! B4.1. One explicit expression hole in an equational case arm.
Draft syntax and diagnostics never enter the normal parser or kernel. -/
namespace YutaLang.Goals
open Rows Laws Symbolic Std.Internal.Parsec Std.Internal.Parsec.String
open Lean (Json toJson)

-- '?' cannot occur in a normal identifier. Only RHS expressions use this parser.
private partial def draftP : Parser Node := do
  if (← peek?) == some '?' then
    skipString "?"
    let name ← nameP
    if name == "_" then fail "expected a named hole"
    return .call ("?" ++ name) []
  let name ← nameP
  return .call name (← args draftP)

private structure Site where
  defn : Definition
  arm : Arm
  goal : Goal
  dom : Key
  cod : Key
  fields : List (String × Key)

-- The context comes from the constructor argument type. The corresponding
-- law supplies a symbolic equation, including any guard specialization.
private partial def focus (hole : String) (k : Key) (body target : Node) : E (Key × Node) := do
  let .call name xs := body
  if name == hole then return (k,target)
  let .call other ys := target
  unless name == other && xs.length == ys.length do
    throw s!"expected {showNode target} around {hole}, found {showNode body}"
  let i := k.root.ctors.idxOf name
  if h : i < k.root.decl.shape.rows.length then
    let ks ← k.fields ⟨i,h⟩
    unless ks.length == xs.length do throw s!"{name}: wrong arity"
    for (field,(x,y)) in ks.zip (xs.zip ys) do
      if occurrences hole x > 0 then return ← focus hole field x y
  throw s!"{hole}: not a constructor argument"

private def locate (f : File) (gs : List Goal) (hole : String) : E Site := do
  let fs ← f.types.foldlM (fun fs dt => do return fs ++ [← declareIn fs dt]) []
  let names := fs.flatMap Family.names ++ f.signatures.map (·.fn)
  let mut site := none
  for d in f.definitions do
    let some sig := f.signatures.find? (·.fn == d.fn) | throw s!"undeclared {d.fn}"
    let .branches .inspect arms := d.body | throw "goals requires case definitions"
    let laws := gs.filter (·.fn == d.fn)
    unless arms.length == laws.length do throw s!"{d.fn}: branch count differs from obligations"
    for (arm,g) in arms.zip laws do
      if occurrences hole arm.body > 0 then
        let a ← key f.spec fs sig.input
        let b ← key f.spec fs sig.output
        site := some (Site.mk d arm g a b (← variables names a g.input))
  let some s := site | throw "expected one named hole in a case result"
  return s

-- One possible witness for a whole-input use. Replace just one occurrence,
-- even when a ground constructor appears repeatedly in the result.
private partial def reuseOnce (src arg : Node) (t : Node) : Option Node := Id.run do
  if t == src then return some arg
  let .call c xs := t
  for x in xs, i in [:xs.length] do
    if let some y := reuseOnce src arg x then return some (.call c (xs.set i y))
  return none

-- Check a private completion to rule out broken surrounding arms, wrong
-- field consumption and inconsistent equations. No code or certificate
-- leaves this function. A caller must still submit the actual Impl and Proof.
private def probe (f : File) (gs : List Goal) (hole : String) (witness : Node) : E Unit := do
  let defs ← f.definitions.mapM fun d => do
    let .branches .inspect arms := d.body | throw "expected case"
    let mut filled := []
    for (arm,g) in arms.zip (gs.filter (·.fn == d.fn)) do
      let a := {arm with body := replace (.call hole []) witness arm.body}
      let whole := occurrences d.arg a.body > 0
      (replay g d.arg ⟨whole,g.input⟩ a).mapError fun e => s!"{d.fn}/{g.law}: {e}"
      filled := a :: filled
    return {d with body := .branches .inspect filled.reverse}
  let _ ← compileProject 256 {f with definitions := defs}
  return ()

private def contextJson (vars : List (String × Key)) (body : Node) : Json :=
  toJson (vars.map fun (name,k) =>
    let used := occurrences name body
    Json.mkObj [("name",toJson name),("type",toJson k.label),("mode",toJson "linear"),
      ("used",toJson used),("required",toJson (1-used))])

def inspect (spec src path : String) : E Json := do
  let [pre,post] := src.splitOn "?" | throw "expected exactly one ?name in a case result"
  let name ← nameP.run post
  let hole := "?" ++ name
  let lines := pre.splitOn "\n"
  let line := lines.length
  let col := (lines.getLast?.getD "").length + 1
  let s ← readSpec spec
  let gs ← goals s
  let f ← (ws *> implWith draftP s <* eof).run src
  let site ← locate f gs hole
  let g := site.goal
  let body := site.arm.body
  let arg := site.defn.arg
  let (expected,rhs) ← focus hole site.cod body g.output
  let mut alternatives := []
  let mut failures := []
  let mut candidates := [(false,rhs)]
  if occurrences arg body > 0 then candidates := [(true,rhs)]
  else if let some term := reuseOnce g.input (.call arg []) rhs then
    candidates := candidates ++ [(true,term)]
  for (whole,witness) in candidates do
    match probe f gs hole witness with
    | .error e => failures := e :: failures
    | .ok _ =>
      let vars := if whole then [(arg,site.dom)] else site.fields
      let view := if whole then "whole" else "fields"
      alternatives := Json.mkObj [("binding",toJson view),("context",contextJson vars body)] :: alternatives
  if alternatives.isEmpty then
    throw s!"{site.defn.fn}/{g.law}: {String.intercalate " | " failures.reverse}"
  return Json.mkObj [
    ("status",toJson "pending"), ("hole",toJson hole), ("file",toJson path),
    ("line",toJson line), ("column",toJson col), ("endColumn",toJson (col + hole.length)),
    ("spec",toJson f.spec), ("impl",toJson f.impl), ("function",toJson site.defn.fn),
    ("expected",toJson expected.label), ("alternatives",toJson alternatives.reverse),
    ("argument",toJson arg), ("pattern",toJson (showNode (.call site.arm.name site.arm.patterns))),
    ("law",toJson g.law), ("input",toJson (showNode g.input)),
    ("requiredResult",toJson (showNode rhs)), ("output",toJson (showNode g.output)),
    ("pendingProofs",toJson (s.laws.map (·.name)))]

def cli (args : List String) : IO UInt32 := do
  let [spec,impl] := args | IO.eprintln "usage: yuta goals SPEC IMPL"; return 2
  try
    match inspect (← IO.FS.readFile spec) (← IO.FS.readFile impl) impl with
    | .error e => IO.eprintln s!"{impl}: {e}"; return 1
    | .ok report => IO.println report.compress; return 3
  catch e =>
    IO.eprintln e
    return 1

end YutaLang.Goals
