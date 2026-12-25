import research.Parameters.Unfold
import research.UK2.Expansion

/-! The declarations made so far. They are one checked column, so there is no
other way to add one than to have it accepted (`Param.push_iff`), and nothing is
checked again later. The lists repeat what the elaborator looks up. -/
namespace Surface
open UK2
open YutaUsage (Mode)

/-- The mode of information. -/
def reuse : Mode := .pass .reuse

structure Env extends UK2.Env where
  column : Param.Checked := ⟨{},.nil⟩
  /-- Newest first: each declaration, with what there was before it. -/
  past : List (Param.Item × Param.Checked × UK2.Env) := []

instance : Inhabited Env := ⟨{}⟩
instance : Coe Env UK2.Env := ⟨Env.toEnv⟩

def table (d : UK2.Env) : Param.Item → UK2.Env
  | .data f => {d with
      families := (f.name,f.share.isSome,f.shape)::d.families
      data := if f.share.isSome then f.name::d.data else d.data}
  | .const s => {d with globals :=
      ⟨s.name,s.binding,match s.body with | some t => .definition t | none => .external⟩::d.globals}

def Env.push (d : Env) (i : Param.Item) : Option Env := do
  let column ← d.column.push i
  return {toEnv := table d.toEnv i, column, past := (i,d.column,d.toEnv)::d.past}

/-- Why a declaration was refused. This only words the message: the type is read
again, and if nothing is wrong with it, the values are not used as declared. -/
def Env.reason (d : Env) (a : Expr) (body : Option Expr) : String :=
  let types : E Unit := do
    discard <| sortLevel (← infer d limit false [] a).ty
    if let some t := body then same (← infer d limit false [] t).ty a
  match types with
  | .error m => m
  | .ok _ => "binder usage"

/-- Add a constant. Without a body it is unknown. With mode `index` its body
consumes nothing, and no term that runs can use the name. -/
def Env.constant (d : Env) (name : String) (mode : Mode) (ty : Expr) (body : Option Expr := none) : E Env := do
  if d.globals.any (·.name == name) then throw "duplicate global"
  let some e := d.push (.const {name, binding := ⟨mode,ty⟩, body}) | throw (d.reason ty body)
  return e

/-- Add a family. `data` says that its values may be copied. -/
def Env.family (d : Env) (name : String) (data : Bool) (f : Family) : E Env := do
  if (d.families.lookup name).isSome then throw "duplicate family"
  let add := fun (share : Bool) => d.push (.data ⟨name,0,if share then some [] else none,f⟩)
  match add data with
  | some e => return e
  | none =>
    if data && (add false).isSome then throw "opaque resource in data"
    match UK2.declare d name f with
    | .error m => throw m
    | .ok _ => throw "this family is not well formed"

/-- A closed term that may run once, with every body in its place. `Built.safe` in
`research/Parameters/Unfold.lean` says what this establishes. -/
def Env.closed (d : Env) (t ty : Expr) : Option Expr :=
  match Param.requestR d.column.2.declared.2 ⟨[],ty⟩ t with
  | .isTrue _ => some (d.column.1.view.act t)
  | .isFalse _ => none

/-- Change some declarations, and check them and every later one again. -/
def Env.revise (d : Env) (change : Param.Item → Param.Item) : Option Env :=
  -- What is older than the first change stays as it was accepted.
  match d.past.reverse.findIdx? fun (i,_) => change i != i with
  | none => some d
  | some n =>
    let count := d.past.length-n
    match d.past.drop (count-1) with
    | (_,column,old)::past => ((d.past.take count).reverse.map fun (i,_) => change i).foldlM Env.push {toEnv := old, column, past}
    | [] => some d

end Surface
