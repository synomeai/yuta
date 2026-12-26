import research.OneContext.Tables
import research.UK2.Expansion

/-! The declarations made so far. They are a checked table of families and a
checked module over it, so there is no other way to add one than to have it
accepted (`OneContext.push_iff`, `OneContext.dataR`), and nothing is checked
again later. The lists repeat what the elaborator looks up.

The elaborator writes names. In the kernel a hole, a law, an unknown type and a
definition are all entries of one context, and a family is closed: the entries
that it needs are its first parameters. -/
namespace Surface
open UK2 UK2.Expr
open YutaUsage (Mode Calls)
open OneContext (Fams Item)

/-- The mode of information. -/
def reuse : Mode := .pass .reuse

/-- A declaration, as the elaborator writes it. -/
inductive Made where
  /-- `hole` says that nothing is known of the type, not even that it has no values. -/
  | data (name : String) (share hole : Bool) (shape : Family)
  | const (name : String) (binding : Binder) (body : Option Expr)
  deriving BEq

instance : Inhabited Made := ⟨.const "" (.index (.univ 0)) none⟩

/-- The entries that a family has as parameters, oldest first, and their types
over the ones before them. -/
structure Needs where
  names : List String := []
  types : List Expr := []
  deriving Inhabited

structure Kernel where
  fams : Fams := {sig := {}}
  log : OneContext.Log fams
  module : OneContext.Module fams
  /-- Where an entry stands, counted from the oldest. -/
  level : Std.HashMap String Nat := {}
  /-- The bodies of the definitions, with every older body in its place. -/
  bodies : Std.HashMap String Expr := {}
  /-- The types of the entries without a body, in the same form. -/
  open_ : Std.HashMap String Expr := {}
  needs : Std.HashMap String Needs := {}

namespace Kernel
instance : Inhabited Kernel := ⟨{log := .nil, module := .empty}⟩

/-- Names with a body give way to the body. -/
def view (d : Kernel) : UK3.SigMap := {glob := fun k => (d.bodies.get? k).getD (.global k)}

partial def names (d : Kernel) (t : Expr) (out : List String) : List String :=
  let many := fun (xs : List Expr) out => xs.foldl (fun out x => d.names x out) out
  let one := fun k (out : List String) => if out.contains k then out else k::out
  let fam := fun k out => if d.open_.contains k then one k out else ((d.needs.get? k).map (·.names)).getD [] |>.foldl (fun out k => one k out) out
  match t with
  | .global k => one k out
  | .univ _ | .var _ => out
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => many [a,t] out
  | .pack s x y | .split s x y => many [s,x,y] out
  | .fam k xs | .intro k _ xs => many xs (fam k out)
  | .elim k _ m bs x => many (m::x::bs) (fam k out)

/-- The entries that these terms need, and those that their types need. -/
partial def close (d : Kernel) (ts : List Expr) : List String :=
  let rec go (todo seen : List String) : List String := match todo with
    | [] => seen
    | k::ks => if seen.contains k then go ks seen else match d.open_.get? k with
      | some a => go (d.names a [] ++ ks) (k::seen)
      | none => go ks seen
  let at_ := fun k => (d.level.get? k).getD 0
  (go (ts.foldl (fun out t => d.names t out) []) []).mergeSort fun a b => at_ a ≤ at_ b

/-- A term of the elaborator as the kernel writes it, under `n` binders. `look`
finds the variable of a name. -/
partial def write (d : Kernel) (look : String → Nat → Expr) (n : Nat) (t : Expr) : Expr :=
  let go := d.write look
  match t with
  | .global k => look k n
  | .univ _ | .var _ => t
  | .pi k b a t => .pi k b (go n a) (go (n+1) t)
  | .lam k b a t => .lam k b (go n a) (go (n+1) t)
  | .app f x => .app (go n f) (go n x)
  | .sigma b c a t => .sigma b c (go n a) (go (n+1) t)
  | .pack x y z => .pack (go n x) (go n y) (go n z)
  | .split x m t => .split (go n x) (go (n+1) m) (go (n+2) t)
  | .fam k xs => if d.open_.contains k then apps (look k n) (xs.map (go n)) else .fam k (more k ++ xs.map (go n))
  | .intro k j xs => .intro k j (more k ++ xs.map (go n))
  | .elim k p m bs x =>
    let ps := more k
    let types := ((d.needs.get? k).map (·.types)).getD []
    -- A motive and a branch get the parameters again, and do not use them.
    let idle := fun (c : Calls) (t : Expr) => types.zipIdx.foldr (fun (a,i) t => .lam c .index (subst (ps.take i).reverse a) (lift 1 t)) t
    .elim k (p.map (List.replicate ps.length false ++ ·)) (idle .many (go n m)) (bs.map (idle .once ∘ go n)) (go n x)
where
  more (k : String) : List Expr := (((d.needs.get? k).map (·.names)).getD []).map (look · n)

def entry (d : Kernel) (t : Expr) : Expr :=
  let n := d.module.items.length
  d.write (fun k i => match d.level.get? k with | some l => .var (i+(n-1-l)) | none => .global k) 0 t

def typeOfHole (f : Family) : Expr := f.indices.foldr (.pi .many .index) (.univ 0)

/-- The closed form of a family, with its bodies in place, and which of its
parameters must be types whose values can be copied. -/
def closed (d : Kernel) (name : String) (share : Bool) (f : Family) : Needs × Param.Decl × List Nat :=
  let terms := f.indices ++ f.rows.flatMap fun r => r.fields.flatMap (fun | .stored b => [b.ty] | .child _ ix => ix) ++ r.result
  let ks := d.close terms
  let n := ks.length
  let look := fun (ks : List String) k i => match ks.idxOf? k with | some j => .var (i+(ks.length-1-j)) | none => .global k
  let types := ks.zipIdx.map fun (k,i) => d.write (look (ks.take i)) 0 ((d.open_.get? k).getD (.univ 0))
  let d := {d with needs := d.needs.insert name ⟨ks,types⟩}
  let go := d.write (look ks)
  let fields := fun (r : Row) => types.map (Field.stored ∘ Binder.index) ++ r.fields.zipIdx.map fun
    | (.stored b,i) => .stored {b with ty := go i b.ty}
    | (.child m ix,i) => .child m (Param.paramVars n i ++ ix.map (go i))
  let rows := f.rows.map fun r => (⟨fields r,Param.paramVars n r.fields.length ++ r.result.map (go r.fields.length)⟩ : Row)
  let decl : Param.Decl := ⟨name,n,if share then some [] else none,⟨types ++ f.indices.zipIdx.map fun (a,i) => go i a,rows⟩⟩
  let copied := ks.zipIdx.filterMap fun (k,i) =>
    if (d.level.get? k).any fun l => d.module.scope.names[d.module.items.length-1-l]? == some .copied then some i else none
  (⟨ks,types⟩,decl,copied)

def extend (d : Kernel) (name : String) (i : Item) (f : Kernel → Kernel) : Option Kernel := do
  let m ← d.module.push d.log.tabled.table.2.ready i
  return f {d with module := m, level := d.level.insert name d.module.items.length}

def family (d : Kernel) (f : Param.Decl) (need : List Nat) (n : Needs) : Option Kernel :=
  let T := d.log.tabled.table
  match OneContext.dataR T.1 f need with
  | .isFalse _ => none
  | .isTrue ok =>
    let log := d.log.push f need ok
    have w : OneContext.Larger d.fams (d.fams.push f need) := (OneContext.Larger.refl _).more need ok.1.1.2.1
    some {d with fams := _, log, module := d.module.larger w T.1.known log.tabled.table.1.tidy, needs := d.needs.insert f.name n}

def push (d : Kernel) : Made → Option Kernel
  | .data k share hole f => do
    guard (familyScoped k f)
    let place := d.view
    let f : Family := ⟨f.indices.map place.act,f.rows.map place.row⟩
    if hole then
      let a := typeOfHole f
      d.extend k ⟨if share then .copied else .index,d.entry a,none⟩ fun d => {d with open_ := d.open_.insert k a}
    else
      let (n,g,need) := d.closed k share f
      d.family g need n
  | .const k b body => do
    guard (fixedAt 0 b.ty && body.all (fixedAt 0))
    d.extend k ⟨b.mode,d.entry b.ty,body.map d.entry⟩ fun d' => match body with
      | some t => {d' with bodies := d'.bodies.insert k (d.view.act t)}
      | none => {d' with open_ := d'.open_.insert k (d.view.act b.ty)}

/-- Whether a closed term may run once. `OneContext.Built.safe` says what this establishes. -/
def accepts (d : Kernel) (t ty : Expr) : Bool :=
  fixedAt 0 t && fixedAt 0 ty && match OneContext.termR d.log.tabled.table.2.ready d.module.known (d.entry t) (d.entry ty) with
    | .isTrue _ => true
    | .isFalse _ => false
end Kernel

structure Env extends UK2.Env where
  kernel : Kernel := default
  /-- How the declarations were made, newest first, and what there was before each. -/
  log : List (Made × UK2.Env × Kernel) := []

instance : Inhabited Env := ⟨{toEnv := {}}⟩
instance : Coe Env UK2.Env := ⟨Env.toEnv⟩

def table (d : UK2.Env) : Made → UK2.Env
  | .data name share _ f => {d with
      families := (name,share,f)::d.families
      data := if share then name::d.data else d.data}
  | .const name b body => {d with globals :=
      ⟨name,b,match body with | some t => .definition t | none => .external⟩::d.globals}

def Env.push (d : Env) (i : Made) : Option Env := do
  return {toEnv := table d.toEnv i, kernel := ← d.kernel.push i, log := (i,d.toEnv,d.kernel)::d.log}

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
  let some e := d.push (.const name ⟨mode,ty⟩ body) | throw (d.reason ty body)
  return e

/-- Add a family, or a `hole` for one. `data` says that its values may be copied. -/
def Env.family (d : Env) (name : String) (data : Bool) (f : Family) (hole := false) : E Env := do
  if (d.families.lookup name).isSome then throw "duplicate family"
  match d.push (.data name data hole f) with
  | some e => return e
  | none =>
    if data && (d.push (.data name false hole f)).isSome then throw "opaque resource in data"
    match UK2.declare d name f with
    | .error m => throw m
    | .ok _ => throw "this family is not well formed"

/-- A closed term that may run once, with every body in its place. -/
def Env.closed (d : Env) (t ty : Expr) : Option Expr :=
  if d.kernel.accepts t ty then some (d.kernel.view.act t) else none

/-- Change some declarations, and check them and every later one again. What is
older than the first change stays as it was accepted. -/
def Env.revise (d : Env) (change : Made → Made) : Option Env :=
  let old := d.log.reverse
  let same := (old.takeWhile fun (i,_) => change i == i).length
  match old.drop same with
  | [] => some d
  | (i,env,kernel)::later =>
    ((i::later.map (·.1)).map change).foldlM Env.push {toEnv := env, kernel, log := d.log.drop (d.log.length-same)}

end Surface
