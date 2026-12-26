import research.OneContext.Tables
import Surface.Machine
import research.UK2.Expansion
import Std.Data.HashMap

/-! The declarations made so far. They are a checked table of families and a
checked module over it, so there is no other way to add one than to have it
accepted (`OneContext.push_iff`, `OneContext.dataR`), and nothing is checked
again later. The lists repeat what the elaborator looks up.

The elaborator writes names. In the kernel a hole, a law, an unknown type and a
definition are all entries of one context, and a family is closed: the entries
that it needs are its first parameters, and `List[Page]` is `List` at `Page`. -/
namespace Surface
open UK2 UK2.Expr
open YutaUsage (Mode Calls)
open OneContext (Fams Item)

/-- The mode of information. -/
def reuse : Mode := .pass .reuse

/-- A table of closed families. -/
structure Table where
  fams : Fams := {sig := {}}
  log : OneContext.Log fams

instance : Inhabited Table := ⟨{log := .nil}⟩

/-- A family that the elaborator names is a closed family of the kernel at some
arguments: `List[Page]` is `List` at `Page`. -/
structure Alias where
  name : String
  /-- Closed terms of the elaborator, oldest first. -/
  args : List Expr
  /-- A table that has the family. -/
  table : Table

instance : BEq Alias := ⟨fun a b => a.name == b.name && a.args == b.args⟩

/-- A declaration, as the elaborator writes it. -/
inductive Made where
  /-- `hole` says that nothing is known of the type, not even that it has no values. -/
  | data (name : String) (share hole : Bool) (shape : Family) (known : Option Alias)
  | const (name : String) (binding : Binder) (body : Option Expr)
  deriving BEq

instance : Inhabited Made := ⟨.const "" (.index (.univ 0)) none⟩

/-- The closed family behind a name, and its first arguments. -/
structure Needs where
  name : String
  args : List Expr := []
  /-- The types of these arguments in the kernel, each over the ones before it. -/
  types : List Expr := []
  /-- The entries in the arguments. -/
  deps : List String := []
  deriving Inhabited

structure Kernel where
  fams : Fams := {sig := {}}
  log : OneContext.Log fams
  module : OneContext.Module fams
  /-- Where an entry stands, counted from the oldest. -/
  level : Std.HashMap String Nat := {}
  /-- The bodies of the definitions, with every older body in its place. -/
  bodies : Std.HashMap String (Thunk Expr) := {}
  /-- The types of the entries without a body, in the same form. -/
  open_ : Std.HashMap String Expr := {}
  needs : Std.HashMap String Needs := {}

namespace Kernel
instance : Inhabited Kernel := ⟨{log := .nil, module := .empty}⟩

/-- Names with a body give way to the body. -/
def view (d : Kernel) : UK3.SigMap := {glob := fun k => match d.bodies.get? k with | some t => t.get | none => .global k}

partial def names (d : Kernel) (t : Expr) (out : List String) : List String :=
  let many := fun (xs : List Expr) out => xs.foldl (fun out x => d.names x out) out
  let one := fun k (out : List String) => if out.contains k then out else k::out
  let fam := fun k out => if d.open_.contains k then one k out else ((d.needs.get? k).map (·.deps)).getD [] |>.foldl (fun out k => one k out) out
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
  | .fam k xs => if d.open_.contains k then apps (look k n) (xs.map (go n)) else .fam (name k) (more k n ++ xs.map (go n))
  | .intro k j xs => .intro (name k) j (more k n ++ xs.map (go n))
  | .elim k p m bs x =>
    let ps := more k n
    let types := ((d.needs.get? k).map (·.types)).getD []
    -- A motive and a branch get the parameters again, and do not use them.
    let idle := fun (c : Calls) (t : Expr) => types.zipIdx.foldr (fun (a,i) t => .lam c .index (subst (ps.take i).reverse a) (lift 1 t)) t
    .elim (name k) (p.map (List.replicate ps.length false ++ ·)) (idle .many (go n m)) (bs.map (idle .once ∘ go n)) (go n x)
where
  name (k : String) : String := ((d.needs.get? k).map (·.name)).getD k
  more (k : String) (n : Nat) : List Expr := (((d.needs.get? k).map (·.args)).getD []).map (d.write look n)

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
  let d := {d with needs := d.needs.insert name ⟨name,ks.map .global,types,ks⟩}
  let go := d.write (look ks)
  let fields := fun (r : Row) => types.map (Field.stored ∘ Binder.index) ++ r.fields.zipIdx.map fun
    | (.stored b,i) => .stored {b with ty := go i b.ty}
    | (.child m ix,i) => .child m (Param.paramVars n i ++ ix.map (go i))
  let rows := f.rows.map fun r => (⟨fields r,Param.paramVars n r.fields.length ++ r.result.map (go r.fields.length)⟩ : Row)
  let decl : Param.Decl := ⟨name,n,if share then some [] else none,⟨types ++ f.indices.zipIdx.map fun (a,i) => go i a,rows⟩⟩
  let copied := ks.zipIdx.filterMap fun (k,i) =>
    if (d.level.get? k).any fun l => d.module.scope.names[d.module.items.length-1-l]? == some .copied then some i else none
  (⟨name,ks.map .global,types,ks⟩,decl,copied)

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

/-- The same entries over a table that has the families of `T` as well. -/
def adopt (d : Kernel) (T : Table) : Option Kernel := do
  let u ← OneContext.union T.log d.log
  return {d with
    fams := u.fams, log := u.log
    module := d.module.larger u.left d.log.tabled.table.1.known u.log.tabled.table.1.tidy}

/-- Whether the family `g` at `args` is the family `f`. -/
def agrees (d : Kernel) (n : Needs) (g : Param.Decl) (share : Bool) (f : Family) : Bool :=
  let ps := (n.args.map (d.entry ∘ d.view.act)).reverse
  let at_ := fun (i : Nat) (t : Expr) => UK2.mapVars (fun b j =>
    if j < i then .var (j+b) else match ps[j-i]? with
      | some x => lift (i+b) x
      | none => .var (j-ps.length+b)) 0 t
  let same := fun (a b : Expr) => a == b || match compute a,compute b with
    | .ok x,.ok y => x == y
    | _,_ => false
  let all := fun (xs ys : List Expr) => xs.length == ys.length && (xs.zip ys).all fun (x,y) => same x y
  let look := fun k i => match d.level.get? k with | some l => .var (i+(d.module.items.length-1-l)) | none => .global k
  let go := d.write look
  g.params == n.args.length && (!share || g.share.isSome) &&
  all ((g.shape.indices.drop g.params).zipIdx.map fun (a,i) => at_ i a) (f.indices.zipIdx.map fun (a,i) => go i a) &&
  g.shape.rows.length == f.rows.length && (g.shape.rows.zip f.rows).all fun (r,s) =>
    let fields := r.fields.drop g.params
    fields.length == s.fields.length &&
    all (r.result.drop g.params |>.map (at_ fields.length)) (s.result.map (go s.fields.length)) &&
    (fields.zip s.fields).zipIdx.all fun
      | ((.stored a,.stored b),i) => a.mode == b.mode && same (at_ i a.ty) (go i b.ty)
      | ((.child m x,.child m' y),i) => m == m' && all (x.drop g.params |>.map (at_ i)) (y.map (go i))
      | _ => false

/-- Use a family of the table, if it says what the elaborator means. -/
def alias (d : Kernel) (k : String) (share : Bool) (f : Family) (a : Alias) : Option Kernel := do
  let d ← if (d.fams.sig.find a.name).isSome then some d else d.adopt a.table
  let g ← d.fams.sig.find a.name
  let n : Needs := ⟨a.name,a.args,g.shape.indices.take g.params,(a.args.foldl (fun out t => d.names t out) [])⟩
  let d := {d with needs := d.needs.insert k n}
  guard (d.agrees n g share f)
  return d

def push (d : Kernel) : Made → Option Kernel
  | .data k share hole f known => do
    guard (familyScoped k f)
    let place := d.view
    let f : Family := ⟨f.indices.map place.act,f.rows.map place.row⟩
    if hole then
      let a := typeOfHole f
      d.extend k ⟨if share then .copied else .index,d.entry a,none⟩ fun d => {d with open_ := d.open_.insert k a}
    else if let some d := known.bind (d.alias k share f) then return d
    else
      let (n,g,need) := d.closed k share f
      d.family g need n
  | .const k b body => do
    guard (fixedAt 0 b.ty && body.all (fixedAt 0))
    d.extend k ⟨b.mode,d.entry b.ty,body.map d.entry⟩ fun d' => match body with
      | some t => {d' with bodies := d'.bodies.insert k (.mk fun _ => d.view.act t)}
      | none => {d' with open_ := d'.open_.insert k (d.view.act b.ty)}

/-- The family `k` of `p` is called `name` here. -/
def learn (d p : Kernel) (k name : String) (rename : String → String) (act : Expr → Expr) : Kernel :=
  match p.needs.get? k with
  | some a => if d.needs.contains name then d else
    {d with needs := d.needs.insert name {a with args := a.args.map act, deps := a.deps.map rename}}
  | none => d

/-- Put the declarations of `p` after those of `d`. `fills` gives, newest first,
the names in `d` that fill the holes of `p`. Only the types of these are compared
with what the holes ask for (`OneContext.linkAll`); no declaration is checked
again. `rename` says what the names of `p` are called now. -/
def link (d p : Kernel) (fills : List (Option String)) (rename : String → String) (act : Expr → Expr) : Option Kernel := do
  let u ← OneContext.union d.log p.log
  let T := u.log.tabled.table
  let out := d.module.larger u.right d.log.tabled.table.1.known T.1.tidy
  let l ← OneContext.linkAll T.2 out p.module.items (p.module.built.grow u.left p.log.tabled.table.1.known T.1.tidy)
    (fills.map fun k => k.bind (d.level.get? ·))
  let n := p.module.items.length
  let m := l.out.items.length
  let place := fun (level : Nat) => m-1-l.ren.to (n-1-level)
  let old := {d with fams := u.fams, log := u.log, module := l.out}
  -- Oldest first, so that every body is in its place in the later ones.
  let names := (p.level.toList.filter fun (k,_) => p.bodies.contains k).mergeSort fun a b => a.2 ≤ b.2
  return names.foldl (fun d (k,i) => if d.level.contains (rename k) then d else
    {d with level := d.level.insert (rename k) (place i), bodies := d.bodies.insert (rename k) (.mk fun _ =>
      d.view.act (act (((p.bodies.get? k).map (·.get)).getD (.global k))))}) old

/-- Whether a closed term may run once. `OneContext.Built.safe` says what this establishes. -/
def accepts (d : Kernel) (t ty : Expr) : Bool :=
  fixedAt 0 t && fixedAt 0 ty && match OneContext.termR d.log.tabled.table.2.ready d.module.known (d.entry t) (d.entry ty) with
    | .isTrue _ => true
    | .isFalse _ => false

/-! ### Running

What runs is the accepted term over the accepted entries. -/

def families (d : Kernel) : UK2.Env := {families := d.fams.sig.fams.map fun f => (f.name,f.share.isSome,f.shape)}

def load (d : Kernel) (t : Expr) : E Machine.Value := Machine.load d.families d.module.items (d.entry t)
def answer (d : Kernel) (t : Expr) : E Expr := Machine.answer d.module.items (d.entry t)

/-- A computed term with the names of the elaborator, to print it. -/
partial def read (d : Kernel) (t : Expr) : E Expr :=
  go (d.needs.toList.map fun (k,n) => (k,n.name,Thunk.mk fun _ => n.args.mapM d.answer)) t
where go (table : List (String × String × Thunk (E (List Expr)))) (t : Expr) : E Expr := do
  let go := go table
  let name := fun (g : String) (ps : List Expr) => do
    match table.filter fun (_,h,_) => h == g with
    | [(k,_)] => return k
    | ks => for (k,_,args) in ks do
        if (← args.get) == ps then return k
      throw s!"{g} has no name here"
  let arity := fun g => ((d.fams.sig.find g).map (·.params)).getD 0
  match t with
  | .var _ | .global _ | .univ _ => return t
  | .pi k b a t => return .pi k b (← go a) (← go t)
  | .lam k b a t => return .lam k b (← go a) (← go t)
  | .sigma b c a t => return .sigma b c (← go a) (← go t)
  | .app f x => return .app (← go f) (← go x)
  | .pack a x y => return .pack (← go a) (← go x) (← go y)
  | .split x m t => return .split (← go x) (← go m) (← go t)
  | .fam g xs => return .fam (← name g (xs.take (arity g))) (← (xs.drop (arity g)).mapM go)
  | .intro g j xs => return .intro (← name g (xs.take (arity g))) j (← (xs.drop (arity g)).mapM go)
  | .elim g p m bs x => return .elim g p (← go m) (← bs.mapM go) (← go x)
end Kernel

structure Env extends UK2.Env where
  kernel : Kernel := default
  /-- How the declarations were made, newest first, and what there was before each. -/
  log : List (Made × UK2.Env × Kernel) := []

instance : Inhabited Env := ⟨{toEnv := {}}⟩
instance : Coe Env UK2.Env := ⟨Env.toEnv⟩

def table (d : UK2.Env) : Made → UK2.Env
  | .data name share _ f _ => {d with
      families := (name,share,f)::d.families
      data := if share then name::d.data else d.data}
  | .const name b body => {d with globals :=
      ⟨name,b,match body with | some t => .definition t | none => .external⟩::d.globals}

def Env.push (d : Env) (i : Made) : Option Env := do
  return {toEnv := table d.toEnv i, kernel := ← d.kernel.push i, log := (i,d.toEnv,d.kernel)::d.log}

/-- Repeat for the elaborator what the kernel gets by linking. -/
def Env.know (d : Env) (i : Made) : Env := {d with toEnv := table d.toEnv i, log := (i,d.toEnv,d.kernel)::d.log}

/-- Why a declaration was refused. This only words the message: the type is read
again, and if nothing is wrong with it, the values are not used as declared. -/
def Env.reason (d : Env) (a : Expr) (body : Option Expr) : String :=
  -- An unknown type is a variable in the kernel, so nothing takes its values apart.
  if (a::body.toList).any fun t => !UK3.avoids d.kernel.open_.contains t then "this depends on what fills a hidden type" else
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
def Env.family (d : Env) (name : String) (data : Bool) (f : Family) (hole := false) (known : Option Alias := none) : E Env := do
  if (d.families.lookup name).isSome then throw "duplicate family"
  match d.push (.data name data hole f known) with
  | some e => return e
  | none =>
    if data && (d.push (.data name false hole f known)).isSome then throw "opaque resource in data"
    match UK2.declare d name f with
    | .error m => throw m
    | .ok _ => throw "this family is not well formed"

/-- The equality of a type with `m` indices, for every such type. Its parameters
are the types of the indices, each over the ones before it, and the type. -/
def equality (m : Nat) : Param.Decl :=
  let vars := fun (n from_ : Nat) => (List.range n).reverse.map fun i => Expr.var (i+from_)
  -- `A₁ : Type`, `A₂ : A₁ → Type`, …, and the index `i_j : A_j i₁ … i_{j-1}`.
  let over := fun (j : Nat) (body : Expr) =>
    -- `Π (i₁ : A₁) … (i_j : A_j i₁ …). body`, under the first `j` parameters.
    (List.range j).foldr (fun i t => .pi .many .index (apps (.var (j-1)) (vars i 0)) t) body
  let params := (List.range (m+1)).map fun j => over j (.univ 0)
  let n := m+1
  let index := fun j => apps (.var (n-1)) (vars j 0)
  let types := (List.range m).map index ++ [apps (.var m) (vars m 0)]
  let last := apps (.var (m+1)) (vars m 1)
  ⟨s!"={m}",n,some [],⟨params ++ types ++ [last],
    [⟨(params ++ types).map (Field.stored ∘ Binder.index),Param.paramVars n (m+1) ++ vars m 1 ++ [.var 0,.var 0]⟩]⟩⟩

def equalities : Nat → Option Table
  | 0 => some default
  | m+1 => do
    let T ← equalities m
    match OneContext.dataR T.log.tabled.table.1 (equality m) [] with
    | .isTrue ok => some ⟨_,T.log.push (equality m) [] ok⟩
    | .isFalse _ => none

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
