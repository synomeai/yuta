import Yuta.Surface_Link

/-! The bootstrap fixtures contain expanded closed expressions and use the
original family names. Validate their tables without renaming those labels. -/
namespace Tests.ClosedCode
open Surface Yuta.Term

def table (d : Yuta.Term.Env) : E Kernel := do
  let mut k : Kernel := {log := .nil, module := .empty}
  for (name,share,f) in d.families.reverse do
    let some next := k.family name ⟨name,0,if share then some [] else none,f⟩ [] {name}
      | throw s!"invalid family {name}"
    k := next
  return k

def code (d : Kernel) (t : Expr) : E Machine.Code := do
  let .yes v := Yuta.Admission.WalkWith.walkBoth (D := d.fams) d.log.tabled.table.2.ready .empty t
    | throw "not a checked closed term"
  return v.payload.get.code []

def eval (d : Kernel) (t : Expr) : E Machine.Value := do
  Machine.evalAt limit [] (← code d t)

end Tests.ClosedCode
