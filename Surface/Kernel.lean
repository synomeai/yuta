import research.Parameters.Unfold
import research.Parameters.Linking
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
  column : Param.Column
  /-- How the column was made. Every older column is still in it. -/
  log : Param.History column

instance : EmptyCollection Env := ⟨{column := {}, log := .nil}⟩

instance : Inhabited Env := ⟨{}⟩
instance : Coe Env UK2.Env := ⟨Env.toEnv⟩

def table (d : UK2.Env) : Param.Item → UK2.Env
  | .data f => {d with
      families := (f.name,f.share.isSome,f.shape)::d.families
      data := if f.share.isSome then f.name::d.data else d.data}
  | .const s => {d with globals :=
      ⟨s.name,s.binding,match s.body with | some t => .definition t | none => .external⟩::d.globals}

/-- Add a declaration that is known to be accepted. -/
def Env.accept (d : Env) (i : Param.Item) (ok : Param.ItemOK d.column i) : Env :=
  {toEnv := table d.toEnv i, column := d.column.push i, log := .push d.log i ok}

def Env.push (d : Env) (i : Param.Item) : Option Env :=
  have h := d.log.built.declared
  match Param.itemR h.1 h.2 i with
  | .isTrue ok => some (d.accept i ok)
  | .isFalse _ => none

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
  match Param.requestR d.log.built.ready ⟨[],ty⟩ t with
  | .isTrue _ => some (d.column.view.act t)
  | .isFalse _ => none

/-- Change some declarations, and check them and every later one again. What is
older than the first change stays as it was accepted. -/
def Env.revise (d : Env) (change : Param.Item → Param.Item) : Option Env :=
  let rec items : {c : Param.Column} → Param.History c → List Param.Item
    | _,.nil => []
    | _,.push h i _ => i::items h
  let old := items d.log
  let count := (old.reverse.dropWhile fun i => change i == i).length
  let rec back : Nat → {c : Param.Column} → Param.History c → Env
    | 0,c,h => {toEnv := (items h).foldr (fun i e => table e i) {}, column := c, log := h}
    | _,_,.nil => {}
    | n+1,_,.push h _ _ => back n h
  if count == 0 then some d else ((old.take count).reverse.map change).foldlM Env.push (back count d.log)

end Surface
