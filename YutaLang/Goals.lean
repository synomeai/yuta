import YutaLang.Symbolic
import Lean.Data.Json
import YutaLang.Relation

/-! B4.2. Joint expression holes in equational case arms.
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
  original : Goal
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

private def contextJson (vars : List (String × Key)) (body : Node) : Json :=
  toJson (vars.map fun (name,k) =>
    let used := occurrences name body
    Json.mkObj [("name",toJson name),("type",toJson k.label),("mode",toJson "linear"),
      ("used",toJson used),("required",toJson (1-used))])

private structure Slot where
  name : String
  line : Nat
  col : Nat

private def slots (src : String) : E (List Slot) := do
  let mut result := []
  let mut line := 1
  let mut col := 1
  let parts := src.splitOn "?"
  for part in parts, i in [:parts.length] do
    if i > 0 then
      let name ← nameP.run part
      result := Slot.mk ("?" ++ name) line col :: result
      col := col + 1
    let lines := part.splitOn "\n"
    line := line + (lines.length - 1)
    col := (if lines.length > 1 then 1 else col) + (lines.getLast?.getD "").length
  if result.isEmpty then throw "expected a named hole in a case result"
  unique "hole (shared occurrences are unsupported)" (result.map Slot.name)
  return result.reverse

private abbrev Assignment := List (String × Node)

-- Only the input variable disappears under Laws.replay. A linear input
-- can replace at most one occurrence, including inside a nested constructor.
private partial def reuse (src arg t : Node) : List Node := Id.run do
  if t == src then return [arg]
  let .call c xs := t
  let mut out := []
  for x in xs, i in [:xs.length] do
    for y in reuse src arg x do
      out := Node.call c (xs.set i y) :: out
  return out.reverse

private structure Row where
  terms : Assignment
  body : Node
  binding : String
  vars : List (String × Key)

private def checkRow (s : Site) (terms : Assignment) : E Row := do
  let body := terms.foldl (fun t p => replace (.call p.1 []) p.2 t) s.arm.body
  let arg := s.defn.arg
  let whole := occurrences arg body > 0
  replay s.goal arg whole {s.arm with body}
  let vars := if whole then [(arg,s.dom)] else s.fields
  for (name,_) in vars do
    unless occurrences name body == 1 do throw s!"{name}: expected one use"
  return ⟨terms,body,if whole then "whole" else "fields",vars⟩

private def rowJson (r : Row) (body : Node) : Json :=
  Json.mkObj [("binding",toJson r.binding), ("context",contextJson r.vars body),
    ("terms",Json.mkObj (r.terms.map fun (n,t) => (n,toJson (showNode t)))),
    ("uses",Json.mkObj (r.terms.map fun (n,t) =>
      (n,toJson (r.vars.filterMap fun (v,_) => if occurrences v t > 0 then some v else none))))]

structure Pins where
  terms : Assignment := []
  bindings : List (String × String) := []

private def analyze (fs : List Family) (s : Site) (holes : List Slot) (pins : Pins) :
    E (Arm × Json × List (String × Json)) := do
  let g := s.goal
  let body := s.arm.body
  let arg := s.defn.arg
  let targets ← holes.mapM fun h => focus h.name s.cod body g.output
  let base := (holes.zip targets).map fun (h,_,t) => (h.name,t)
  let mut candidates := [base]
  if occurrences arg body == 0 then
    for (n,t) in base, i in [:base.length] do
      for u in reuse g.input (.call arg []) t do
        candidates := base.set i (n,u) :: candidates
  let mut rows := []
  let mut failure := "no matching completion"
  for terms in candidates.reverse do
    match checkRow s terms with
    | .ok r => rows := r :: rows
    | .error e => failure := e
  if rows.isEmpty then throw failure
  let tests := pins.terms.filterMap fun (n,t) =>
    if base.lookup n |>.isSome then some (fun r : Row => r.terms.lookup n == some t) else none
  let bindings := pins.bindings.filterMap fun (n,b) =>
    if base.lookup n |>.isSome then some (fun r : Row => r.binding == b) else none
  let live := Relation.restrict rows.reverse (tests ++ bindings)
  let first::_ := live | throw s!"conflicting assignments for {base.map Prod.fst}"
  -- Never discard a row on a checker error (including fuel exhaustion)
  -- and then report a different row as forced.
  for r in live do checkResult 256 fs r.vars s.cod r.body
  -- Hidden fields are symbolic law variables, not names available to a hole.
  let displayTarget := fun t => (showNode t).replace "#" ""
  let mut reports := []
  for h in holes, (k,t) in targets do
    let values := (live.filterMap fun r => (r.terms.lookup h.name).map showNode).eraseDups
    let state := if (pins.terms.lookup h.name).isSome then "assigned"
      else if values.length == 1 then "forced" else "deferred"
    reports := Json.mkObj [("hole",toJson h.name), ("line",toJson h.line),
      ("column",toJson h.col), ("endColumn",toJson (h.col + h.name.length)),
      ("expected",toJson k.label), ("requiredResult",toJson (displayTarget t)),
      ("state",toJson state), ("candidates",toJson values)] :: reports
  let info := [("function",toJson s.defn.fn), ("argument",toJson arg),
    ("pattern",toJson (showNode (.call s.arm.name s.arm.patterns))),
    ("law",toJson g.law), ("input",toJson (showNode s.original.input)), ("output",toJson (showNode s.original.output))]
  -- Preserve the B4.1 single-slot fields. Context here counts all unfilled
  -- positions together; each row also attributes uses to individual holes.
  let legacy := match holes,targets with
    | [h],[(k,t)] =>
      let alts := (live.map fun r => r.binding).eraseDups.map fun b =>
        let vars := if b == "whole" then [(arg,s.dom)] else s.fields
        Json.mkObj [("binding",toJson b),("context",contextJson vars body)]
      [("hole",toJson h.name), ("line",toJson h.line), ("column",toJson h.col),
       ("endColumn",toJson (h.col + h.name.length)), ("expected",toJson k.label),
       ("requiredResult",toJson (displayTarget t)), ("alternatives",toJson alts)] ++ info
    | _,_ => []
  let group := Json.mkObj ([("holes",toJson reports.reverse),
    ("rows",toJson (live.map fun r => rowJson r body))] ++ info)
  return ({s.arm with body := first.body},group,legacy)

def inspect (spec src path : String) (pins : Pins := {}) : E Json := do
  let holes ← slots src
  unique "assignment" (pins.terms.map Prod.fst)
  unique "binding" (pins.bindings.map Prod.fst)
  for name in pins.terms.map Prod.fst ++ pins.bindings.map Prod.fst do
    unless holes.any (·.name == name) do throw s!"unknown hole {name}"
  let s ← readSpec spec
  let gs ← goals s
  let f ← (ws *> implWith draftP s <* eof).run src
  unless f.internalSigs.isEmpty do throw "internal declarations unsupported in this mode"
  let fs ← f.types.foldlM (fun fs dt => do return fs ++ [← declareIn fs dt]) []
  let names := fs.flatMap Family.names ++ f.signatures.map (·.fn)
  let mut groups := []
  let mut legacy := []
  let mut defs := []
  let mut seen := 0
  for d in f.definitions do
    let some sig := f.signatures.find? (·.fn == d.fn) | throw s!"undeclared {d.fn}"
    let .branches .inspect arms := d.body | throw "goals requires case definitions"
    let laws := gs.filter (·.fn == d.fn)
    unless arms.length == laws.length do throw s!"{d.fn}: branch count differs from obligations"
    let a ← key f.spec fs sig.input
    let b ← key f.spec fs sig.output
    let mut filled := []
    for (arm,original,g,_) in ← align names d.arg arms (laws.map (·,())) do
      let localHoles := holes.filter fun h => occurrences h.name arm.body > 0
      if localHoles.isEmpty then
        replay g d.arg (occurrences d.arg arm.body > 0) arm
        filled := arm :: filled
      else
        let typed ← variables names a original.input
        let site := Site.mk d arm g original a b (g.vars.zip (typed.map Prod.snd))
        let (sample,group,old) ← (analyze fs site localHoles pins).mapError
          fun e => s!"{d.fn}/{g.law}: {e}"
        seen := seen + localHoles.length
        if holes.length == 1 then legacy := old
        groups := group :: groups
        filled := sample :: filled
    defs := {d with body := .branches .inspect filled.reverse} :: defs
  unless seen == holes.length do throw "expected holes only in case results"
  let _ ← compileProject 256 {f with definitions := defs.reverse}
  return Json.mkObj ([("status",toJson "pending"), ("file",toJson path),
    ("spec",toJson f.spec), ("impl",toJson f.impl), ("groups",toJson groups.reverse),
    ("pendingProofs",toJson (s.laws.map (·.name)))] ++ legacy)

def parsePins : List String → E Pins
  | [] => pure {}
  | "--set"::name::term::rest => do
    let t ← (ws *> nodeP <* eof).run term
    let p ← parsePins rest
    return {p with terms := (name,t) :: p.terms}
  | "--binding"::name::b::rest => do
    unless b == "whole" || b == "fields" do throw "invalid binding"
    let p ← parsePins rest
    return {p with bindings := (name,b) :: p.bindings}
  | _ => throw "expected --set ?name TERM or --binding ?name whole|fields"

def cli (args : List String) : IO UInt32 := do
  let spec::impl::rest := args | IO.eprintln "usage: yuta goals SPEC IMPL [--set ?name TERM | --binding ?name whole|fields]..."; return 2
  let .ok pins := parsePins rest | IO.eprintln "expected --set ?name TERM or --binding ?name whole|fields"; return 2
  try
    match inspect (← IO.FS.readFile spec) (← IO.FS.readFile impl) impl pins with
    | .error e => IO.eprintln s!"{impl}: {e}"; return 1
    | .ok report => IO.println report.compress; return 3
  catch e =>
    IO.eprintln e
    return 1

end YutaLang.Goals
