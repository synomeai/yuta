import research.tests.OneContext
import Yuta.Kernel.DataRenaming
import research.ParameterizedRenaming

/-! The verified checker of one context against the unverified one, on every
column that the example programs make, as it is and with one place changed.

The table comes first, as in the theorems: a family is closed, so nothing that
it uses stands in the module. -/
namespace VerifiedContext
open Yuta.Term Yuta.Term.Expr
open Yuta.Typing (Column Decl)
open KernelCases (Stop)
open YutaUsage (Grant)
open OneContextTest (State)
open Yuta.Admission (Fams Tabled Module)
open OneContextTrial (unmark)

/-- In the unverified checker a mark is written on a type. -/
partial def strip (t : Expr) : Expr := match (unmark t).2 with
  | .pi k b a t => .pi k b (strip a) (strip t)
  | .lam k b a t => .lam k b (strip a) (strip t)
  | .app f x => .app (strip f) (strip x)
  | .sigma b c a t => .sigma b c (strip a) (strip t)
  | .pack x y z => .pack (strip x) (strip y) (strip z)
  | .split x m t => .split (strip x) (strip m) (strip t)
  | .fam k xs => .fam k (xs.map strip)
  | .intro k j xs => .intro k j (xs.map strip)
  | .elim k p m bs x => .elim k p (strip m) (bs.map strip) (strip x)
  | t => t

def stripField : Field → Field
  | .stored b => .stored {b with ty := strip b.ty}
  | .child m ix => .child m (ix.map strip)

/-- What an item is in the new context. -/
inductive New where
  | data (f : Decl) (need : List Nat)
  | item (i : Yuta.Admission.Item)
deriving instance Repr for Yuta.Admission.Item, New

def translate (s : State) (c : Column) (i : Yuta.Typing.Item) : Except String New := do
  unless OneContextTest.closedItem i do throw "unbound variable"
  let here := fun t => strip (s.act s.here 0 t)
  match i with
  | .data f =>
    let f := Yuta.Typing.SigMap.decl c.view f
    if s.hidden.contains f.name then
      return .item ⟨if f.share.isSome then .copied else .index,here (f.shape.indices.foldr (Expr.pi .many .index) (.univ 0)),none⟩
    let g := (s.lift f).2
    let need := (g.shape.indices.take g.params).zipIdx.filterMap fun (a,i) => if (unmark a).1.isSome then some i else none
    return .data {g with shape := ⟨g.shape.indices.map strip,g.shape.rows.map fun r => ⟨r.fields.map stripField,r.result.map strip⟩⟩} need
  | .const v =>
    let m ← match v.share with
      | none => pure v.binding.mode
      | some _ => if v.binding.mode == .index then pure Grant.copied else throw "a mark on a mode that is counted"
    return .item ⟨m,here v.binding.ty,v.body.map here⟩

structure Known where
  fams : Fams
  ok : Tabled fams

def Known.data (t : Known) (f : Decl) (need : List Nat) : Option Known :=
  match Yuta.Admission.dataR t.ok.table.1 f need with
  | .isTrue h => some ⟨_,.push t.ok h⟩
  | .isFalse _ => none

def Known.item (t : Known) (m : Module t.fams) (i : Yuta.Admission.Item) : Option (Module t.fams) := m.push t.ok.table.2.ready i

def verdict (t : Known) (m : Module t.fams) : Except String New → Stop
  | .error e => some e
  | .ok (.data f need) => if (t.data f need).isSome then none else some "family"
  | .ok (.item i) => if (t.item m i).isSome then none else some "entry"

def kindOf (s : State) (c : Column) : Yuta.Typing.Item → String
  | .data f => if s.hidden.contains f.name then "hidden type" else if (s.lift (Yuta.Typing.SigMap.decl c.view f)).1.isEmpty then "family" else "family over variables"
  | .const v => if v.body.isSome then (if v.binding.mode == .index then "law" else "definition") else (if v.binding.mode == .index then "open law" else "hole")

structure Step where
  item : Yuta.Typing.Item
  column : Column
  state : State
  /-- The table that a family at this place is checked in. -/
  table : Known
  pool : Array Expr

def compare (ref : IO.Ref KernelCases.Tallies) (gen : IO.Ref StdGen) (label : String) (is : List Yuta.Typing.Item) (n : Nat) : IO Unit := do
  let cut := is.flatMap fun i => (OneContextTest.terms i).flatMap OneContextTest.takenApart
  let hidden := is.filterMap fun | .data f => if f.shape.rows.isEmpty && !cut.contains f.name then some f.name else none | _ => none
  let mut x : Step := {item := .data default, column := {}, state := {hidden}, table := ⟨_,.nil⟩, pool := #[.univ 0]}
  let mut steps : Array Step := #[]
  for i in is do
    steps := steps.push {x with item := i}
    let .ok new := translate x.state x.column i | IO.println s!"{label}: not translated: {OneContextTest.said (translate x.state x.column i)}"; return
    if let .data f need := new then
      let some t := x.table.data f need | IO.println s!"{label}: REJECTED {(repr f).pretty.take 3000} {need}"; return
      x := {x with table := t}
    let .ok s := x.state.push x.column i (options := {}) | IO.println s!"{label}: the unverified checker rejects {(repr i).pretty.take 3000}"; return
    if let .data f := i then
      if f.shape.indices.isEmpty then x := {x with pool := x.pool.push (.fam f.name [])}
      for (r,j) in f.shape.rows.zipIdx do if r.fields.isEmpty then x := {x with pool := x.pool.push (.intro f.name j [])}
    x := {x with state := s, column := x.column.push i}
  let whole := x.table
  let mut m : Module whole.fams := .empty
  for y in steps do
    let kind := kindOf y.state y.column y.item
    -- A family is checked in the table before it, an entry in the whole table.
    let new := fun (m : Module whole.fams) (i : Yuta.Typing.Item) => match translate y.state y.column i with
      | .ok (.data f need) => verdict y.table .empty (.ok (.data f need))
      | r => verdict whole m r
    let old := fun i => OneContextTest.said (y.state.push y.column i (options := {}))
    let m0 := m
    let _ ← KernelCases.judge ref kind true (fun _ => old y.item) (fun _ => new m0 y.item) fun _ => s!"{label}\n{(repr y.item).pretty.take 3000}"
    let names := y.state.vars.map (·.name) |>.filter fun k => !hidden.contains k
    let parts := (OneContextTest.terms y.item).flatMap KernelCases.subterms
    for _ in List.range (if parts.length ≤ 400 then n else 0) do
      let j ← KernelCases.spin gen (OneContextTest.change (y.pool ++ parts.toArray) names y.item)
      if j != y.item then
        let _ ← KernelCases.judge ref (kind ++ "*") false (fun _ => old j) (fun _ => new m0 j) fun _ => s!"{label}\n{(repr j).pretty.take 3000}"
    if let .ok (.item i) := translate y.state y.column y.item then
      let some m' := whole.item m i | return
      m := m'

def main (args : List String) : IO Unit := do
  let n :: seed :: dirs := args | throw (IO.userError "usage: verified-context CHANGES SEED DIR ...")
  let ref ← IO.mkRef ([] : KernelCases.Tallies)
  let gen ← IO.mkRef (mkStdGen seed.toNat!)
  let mut seen : List (List Yuta.Typing.Item) := []
  for dir in dirs do
    let files : Array String := ((← System.FilePath.readDir dir).map (·.path.toString)).qsort fun a b => decide (a < b)
    let mods ← files.toList.mapM fun (p : String) => do return ((← IO.FS.readFile p,p) : String × String)
    let .ok ms := mods.mapM fun ((s,p) : String × String) => Surface.parse p s | IO.println s!"{dir}: not parsed"; continue
    let .ok envs := OneContextTest.environments ms.flatten | IO.println s!"{dir}: stopped before the kernel"; continue
    for (name,is) in envs do
      if seen.contains is then continue
      seen := is::seen
      compare ref gen s!"{dir} {name}" is n.toNat!
  IO.println s!"environments {seen.length}, families 0, over variables 0 (at most 0 parameters), hidden types 0"
  for (k,t) in (← ref.get).reverse do IO.println s!"{k}: {t.show}"
end VerifiedContext

def main := VerifiedContext.main
