import YutaLang.Symbolic
import Lean.Data.Json

namespace YutaLang.Laws
open Rows Derivation Symbolic
open Lean (Json toJson)

def Requirement.json (r : Requirement) : Json :=
  let g := r.source.goal
  let (kind,focus) := match r.source.cause with
    | .budget _ => ("budget",Json.null)
    | .inspect x k => ("needs-constructor",Json.mkObj [("name",toJson x),("type",toJson k.label)])
    | .mismatch => (if g.vars.isEmpty then "counterexample" else "symbolic-mismatch",Json.null)
  Json.mkObj [
    ("kind",toJson kind),("focus",focus),
    ("operation",toJson g.fn),("law",toJson g.law),
    ("reason",toJson r.source.reason),("domain",toJson r.dom.label),
    ("codomain",toJson r.cod.label),("input",toJson (showNode g.input)),
    ("expected",toJson (showNode g.output)),
    ("actual",toJson (r.source.actual.map showNode)),
    ("variables",Json.mkObj (r.context.map fun (x,k) => (x,toJson k.label)))]

-- A bounded product for negative diagnostics only.
def Requirement.enumerate (r : Requirement) (limit : Nat) : Option (List (Goal × Bindings)) := do
  let .mismatch := r.source.cause | none
  guard (!r.context.isEmpty)
  let mut xs : List (Goal × Bindings) := [(r.source.goal,[])]
  for (x,k) in r.context do
    guard (!k.root.ctors.isEmpty && k.root.decl.shape.rows.all List.isEmpty)
    guard (xs.length * k.root.ctors.length ≤ limit)
    xs := xs.flatMap fun (g,env) => k.root.ctors.map fun c =>
      (specialize g x c,(x,.call c [])::env)
  guard (xs.all (·.1.vars.isEmpty))
  return xs

-- Only a failed derivation reaches this path. A matching finite run
-- cannot close an open judgment. Retain its typed context unless we find
-- a concrete witness. Bound extra diagnostic work across all operations.
private def witness (r : Requirement) : StateM Nat Requirement := do
  let some xs := r.enumerate (← get) | return r
  let some out := r.source.actual | return r
  for (g,env) in xs do
    modify (· - 1)
    let v := subst env out
    if v != g.output then
      return ⟨⟨g,.mismatch,some v⟩,r.dom,r.cod,[]⟩
  return r

def diagnostics (spec impl : String) (remaining : List Requirement) : Json × UInt32 :=
  let rs := (remaining.mapM witness).run 64 |>.1
  let refuted := rs.any fun r => match r.source.cause with
    | .mismatch => r.source.goal.vars.isEmpty
    | _ => false
  let status := if refuted then "counterexample" else "pending"
  (Json.mkObj [("status",toJson status),("spec",toJson spec),("impl",toJson impl),
    ("residuals",toJson (rs.map Requirement.json))], if refuted then 1 else 3)

end YutaLang.Laws
