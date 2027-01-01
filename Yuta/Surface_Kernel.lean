import Yuta.Kernel_Tables
import Yuta.Surface_Machine
import Yuta.Kernel_Expansion
import Std.Data.HashMap

/-! The declarations made so far. They are a checked table of families and a
checked module over it, so there is no other way to add one than to have it
accepted (`Yuta.Admission.push_iff`, `Yuta.Admission.dataR`), and nothing is checked
again later. The lists repeat what the elaborator looks up.

The elaborator writes names. In the kernel a hole, a law, an unknown type and a
definition are all entries of one context, and a family is closed: the entries
that it needs are its first parameters, and `List[Page]` is `List` at `Page`. -/
namespace Yuta.Term.Shared
def expanded (defs : List (String × Expr)) := run
  {glob := fun _ k => (defs.lookup k).getD (.global k)}
  (fun _ => expand defs) (by intro d t; cases t <;> rw [expand.eq_def] <;> rfl) 0

@[csimp] theorem expanded_eq : @expand = @expanded := by
  funext defs t; unfold expanded; rw [run_eq]

def renamed (θ : Yuta.Metatheory.SigMap) := run {
    glob := fun _ => θ.glob
    fam := fun _ k => .fam (θ.fam k)
    intro := fun _ k => .intro (θ.fam k)
    elim := fun _ k => .elim (θ.fam k)
  } (fun _ => θ.act) (by intro d t; cases t <;> rw [Yuta.Metatheory.SigMap.act] <;> rfl) 0

@[csimp] theorem renamed_eq : @Yuta.Metatheory.SigMap.act = @renamed := by
  funext θ t; unfold renamed; rw [run_eq]

def scope (n : Nat) (t : Expr) := equal (vars (restrictVars n) 0 t) t
@[csimp] theorem scope_eq : @fixedAt = @scope := by
  funext n t; unfold fixedAt scope; rw [vars_eq,equal_eq]

attribute [csimp] choose_eq
end Yuta.Term.Shared

namespace Surface
open Yuta.Term Yuta.Term.Expr
open YutaUsage (Grant Calls)
open Yuta.Admission (Fams Item)

/-- The mode of information. -/
def reuse : Grant := .reuse

/-- A table of closed families. -/
structure Table where
  fams : Fams := {sig := {}}
  log : Yuta.Admission.Log fams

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
  /-- Closed, with explicit families. The names in them are entries without a body. -/
  args : List Expr := []
  /-- The types of these arguments in the kernel, each over the ones before it. -/
  types : List Expr := []
  deriving Inhabited

/-- A motive and a branch get the first arguments again, and do not use them. -/
def Needs.idle (f : Needs) (c : Calls) (t : Expr) : Expr :=
  f.types.zipIdx.foldr (fun (a,i) t => .lam c .index (subst (f.args.take i).reverse a) (lift 1 t)) t

/-! ### From the elaborator to the kernel

Two things change: a name becomes what stands for it, and a family gets its
first arguments. -/

mutual
/-- Under `n` binders, `look k n` stands for the name `k`, and `needs k n` says
which family `k` means, with its first arguments there. A family that it does not
know is an unknown type, which is an entry. -/
def write (look : String → Nat → Expr) (needs : String → Nat → Option Needs) (n : Nat) : Expr → Expr
  | .global k => look k n
  | .univ l => .univ l
  | .var i => .var i
  | .pi k b a t => .pi k b (write look needs n a) (write look needs (n+1) t)
  | .lam k b a t => .lam k b (write look needs n a) (write look needs (n+1) t)
  | .app f x => .app (write look needs n f) (write look needs n x)
  | .sigma b c a t => .sigma b c (write look needs n a) (write look needs (n+1) t)
  | .pack x y z => .pack (write look needs n x) (write look needs n y) (write look needs n z)
  | .split x m t => .split (write look needs n x) (write look needs (n+1) m) (write look needs (n+2) t)
  | .fam k xs => match needs k n with
    | some f => .fam f.name (f.args ++ writeAll look needs n xs)
    | none => apps (look k n) (writeAll look needs n xs)
  | .intro k j xs => let f := (needs k n).getD {name := k}; .intro f.name j (f.args ++ writeAll look needs n xs)
  | .elim k p m bs x =>
    let f := (needs k n).getD {name := k}
    .elim f.name (p.map (List.replicate f.args.length false ++ ·)) (f.idle .many (write look needs n m))
      ((writeAll look needs n bs).map (f.idle .once)) (write look needs n x)
def writeAll (look : String → Nat → Expr) (needs : String → Nat → Option Needs) (n : Nat) : List Expr → List Expr
  | [] => []
  | x::xs => write look needs n x::writeAll look needs n xs
end


/-- Keep sharing when translating a normal form into the kernel's signature. -/
private theorem writeMap (look needs d xs) :
    xs.map (write look needs d) = writeAll look needs d xs := by
  induction xs <;> simp [writeAll, *]

private def written (look : String → Nat → Expr) (needs : String → Nat → Option Needs) :=
  Yuta.Term.Shared.run {
    glob := fun d k => look k d
    fam := fun d k xs => match needs k d with
      | some f => .fam f.name (f.args ++ xs)
      | none => apps (look k d) xs
    intro := fun d k i xs =>
      let f := (needs k d).getD {name := k}
      .intro f.name i (f.args ++ xs)
    elim := fun d k p m bs x =>
      let f := (needs k d).getD {name := k}
      .elim f.name (p.map (List.replicate f.args.length false ++ ·)) (f.idle .many m)
        (bs.map (f.idle .once)) x
    } (write look needs) (by
      intro d t
      cases t <;> rw [write] <;> simp only [Yuta.Term.Shared.Action.step,writeMap])

@[csimp] private theorem written_eq : @write = @written := by
  funext look needs d t; exact (Yuta.Term.Shared.run_eq ..).symm

/-- Put `look k n` for the names, and leave the families as they are. -/
def bindNames (look : String → Nat → Expr) (n : Nat) (t : Expr) : Expr := write look (fun k _ => some {name := k}) n t

/-- What a family needs when its first arguments are read with `look`. -/
def Needs.bind (look : String → Nat → Expr) (n : Nat) (f : Needs) : Needs :=
  if f.args.isEmpty then f else {f with args := f.args.map (bindNames look n)}

mutual
/-- The names in a term, once each. -/
def namesIn : Expr → List String → List String
  | .global k,out => if out.contains k then out else k::out
  | .univ _,out | .var _,out => out
  | .pi _ _ a t,out | .lam _ _ a t,out | .sigma _ _ a t,out | .app a t,out => namesIn t (namesIn a out)
  | .pack s x y,out | .split s x y,out => namesIn y (namesIn x (namesIn s out))
  | .fam _ xs,out | .intro _ _ xs,out => namesInAll xs out
  | .elim _ _ m bs x,out => namesInAll bs (namesIn x (namesIn m out))
def namesInAll : List Expr → List String → List String
  | [],out => out
  | x::xs,out => namesInAll xs (namesIn x out)
end

structure Kernel where
  fams : Fams := {sig := {}}
  log : Yuta.Admission.Log fams
  module : Yuta.Admission.Module fams
  /-- Where an entry stands, counted from the oldest. -/
  level : Std.HashMap String Nat := {}
  /-- The bodies of the definitions. -/
  bodies : Std.HashMap String Expr := {}
  /-- The types of the entries without a body, with every body in its place and with explicit families. -/
  open_ : Std.HashMap String Expr := {}
  needs : Std.HashMap String Needs := {}

namespace Kernel
instance : Inhabited Kernel := ⟨{log := .nil, module := .empty}⟩

/-- Names with a body give way to the body. A body names older entries only, so
the number of entries is enough. -/
def view (d : Kernel) : Yuta.Metatheory.SigMap := go d.level.size
where go : Nat → Yuta.Metatheory.SigMap
  | 0 => {}
  | n+1 => {glob := fun k => match d.bodies.get? k with | some t => (go n).act t | none => .global k}

/-- With explicit families, and the names as they are. -/
def explicit (d : Kernel) (t : Expr) : Expr := write (fun k _ => .global k) (fun k _ => d.needs.get? k) 0 t

/-- The entries without a body that these terms need, and those that the types of
these need, oldest first. -/
def close (d : Kernel) (ts : List Expr) : List String :=
  -- The names in `new` are not in `seen`, and their types were not read yet.
  let rec go : Nat → List String → List String → List String
    | 0,_,seen => seen
    | n+1,new,seen => if new.isEmpty then seen else
      let seen := new ++ seen
      go n ((namesInAll (new.filterMap (d.open_.get? ·)) []).filter fun k => d.open_.contains k && !seen.contains k) seen
  let at_ := fun k => (d.level.get? k).getD 0
  (go (d.open_.size+1) ((namesInAll ts []).filter d.open_.contains) []).mergeSort fun a b => at_ a ≤ at_ b

/-- The variable of a name, under `n` binders. -/
def look (d : Kernel) (k : String) (n : Nat) : Expr :=
  match d.level.get? k with
  | some l => .var (n+(d.module.items.length-1-l))
  | none => .global k

def writeAt (d : Kernel) (n : Nat) (t : Expr) : Expr := write d.look (fun k n => (d.needs.get? k).map (·.bind d.look n)) n t
def entry (d : Kernel) (t : Expr) : Expr := d.writeAt 0 t

def typeOfHole (f : Family) : Expr := f.indices.foldr (.pi .many .index) (.univ 0)

-- Closed family names use the two public call tags, independent of
-- the numeric representation of a usage grade.
instance : Hashable YutaUsage.Calls where
  hash
    | .many => 1
    | _ => 0

deriving instance Hashable for YutaUsage.Q, YutaUsage.Grant, Yuta.Term.Expr, Yuta.Term.Binder, Yuta.Term.Field, Yuta.Term.Row, Yuta.Term.Family

/-- The closed form of a family, with its bodies in place, and which of its
parameters must be types whose values can be copied. Two parts may see different
bodies behind one name, so the name in the table tells the content as well. -/
def closed (d : Kernel) (name : String) (share : Bool) (f : Family) : Needs × Yuta.Typing.Decl × List Nat :=
  let terms := f.indices ++ f.rows.flatMap fun r => r.fields.flatMap (fun | .stored b => [b.ty] | .child _ ix => ix) ++ r.result
  let ks := d.close (terms.map d.explicit)
  let n := ks.length
  let look := fun (ks : List String) k i => match ks.idxOf? k with | some j => .var (i+(ks.length-1-j)) | none => .global k
  let types := ks.zipIdx.map fun (k,i) => bindNames (look (ks.take i)) 0 ((d.open_.get? k).getD (.univ 0))
  let args := ks.map Expr.global
  let all := d.needs.insert name ⟨name,args,types⟩
  let go := write (look ks) fun k n => (all.get? k).map (·.bind (look ks) n)
  let fields := fun (r : Row) => types.map (Field.stored ∘ Binder.index) ++ r.fields.zipIdx.map fun
    | (.stored b,i) => .stored {b with ty := go i b.ty}
    | (.child m ix,i) => .child m (Yuta.Typing.paramVars n i ++ ix.map (go i))
  let rows := f.rows.map fun r => (⟨fields r,Yuta.Typing.paramVars n r.fields.length ++ r.result.map (go r.fields.length)⟩ : Row)
  let shape : Family := ⟨types ++ f.indices.zipIdx.map fun (a,i) => go i a,rows⟩
  let own := s!"{name}#{hash (n,share,shape)}"
  let decl : Yuta.Typing.Decl := ⟨own,n,if share then some [] else none,shape⟩
  let copied := ks.zipIdx.filterMap fun (k,i) =>
    if (d.level.get? k).any fun l => d.module.scope.names[d.module.items.length-1-l]? == some .copied then some i else none
  (⟨own,args,types⟩,decl,copied)

def extend (d : Kernel) (name : String) (i : Item) (f : Kernel → Kernel) : Option Kernel := do
  let m ← d.module.push d.log.tabled.table.2.ready i
  return f {d with module := m, level := d.level.insert name d.module.items.length}

def family (d : Kernel) (name : String) (f : Yuta.Typing.Decl) (need : List Nat) (n : Needs) : Option Kernel :=
  -- The table of another part may have it.
  if d.fams.sig.find f.name == some f && d.fams.need f.name == need then some {d with needs := d.needs.insert name n} else
  let T := d.log.tabled.table
  match Yuta.Admission.dataR T.1 f need with
  | .isFalse _ => none
  | .isTrue ok =>
    let log := d.log.push f need ok
    have w : Yuta.Admission.Larger d.fams (d.fams.push f need) := (Yuta.Admission.Larger.refl _).more need ok.1.1.2.1
    some {d with fams := _, log, module := d.module.larger w, needs := d.needs.insert name n}

/-- The same entries over a table that has the families of `T` as well. -/
def adopt (d : Kernel) (T : Table) : Option Kernel := do
  let u ← Yuta.Admission.union T.log d.log
  return {d with
    fams := u.fams, log := u.log
    module := d.module.larger u.left}

/-- Whether the family `g` at `args` is the family `f`. -/
def agrees (d : Kernel) (n : Needs) (g : Yuta.Typing.Decl) (share : Bool) (f : Family) : Bool :=
  let ps := (n.args.map (bindNames d.look 0)).reverse
  let at_ := fun (i : Nat) (t : Expr) => Yuta.Term.mapVars (fun b j =>
    if j < i then .var (j+b) else match ps[j-i]? with
      | some x => lift (i+b) x
      | none => .var (j-ps.length+b)) 0 t
  let same := fun (a b : Expr) => a == b || match compute a,compute b with
    | .ok x,.ok y => x == y
    | _,_ => false
  let all := fun (xs ys : List Expr) => xs.length == ys.length && (xs.zip ys).all fun (x,y) => same x y
  let go := d.writeAt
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
  let n : Needs := ⟨a.name,a.args.map (d.explicit ∘ d.view.act),g.shape.indices.take g.params⟩
  let d := {d with needs := d.needs.insert k n}
  guard (d.agrees n g share f)
  return d

/-- Whether `push` would use the family `a` of the table for `f`. -/
def uses (d : Kernel) (k : String) (share : Bool) (f : Family) (a : Alias) : Bool :=
  (d.alias k share ⟨f.indices.map d.view.act,f.rows.map d.view.row⟩ a).isSome

def push (d : Kernel) : Made → Option Kernel
  | .data k share hole f known => do
    guard (familyScoped k f)
    let place := d.view
    let f : Family := ⟨f.indices.map place.act,f.rows.map place.row⟩
    if hole then
      let a := typeOfHole f
      d.extend k ⟨if share then .copied else .index,d.entry a,none⟩ fun d => {d with open_ := d.open_.insert k (d.explicit a)}
    else if let some d := known.bind (d.alias k share f) then return d
    else
      let (n,g,need) := d.closed k share f
      d.family k g need n
  | .const k b body => do
    guard (fixedAt 0 b.ty && body.all (fixedAt 0))
    d.extend k ⟨b.mode,d.entry b.ty,body.map d.entry⟩ fun d' => match body with
      | some t => {d' with bodies := d'.bodies.insert k t}
      | none => {d' with open_ := d'.open_.insert k (d.explicit (d.view.act b.ty))}

/-- The family `k` of `p` is called `name` here, and the entry `x` is `rename x`. -/
def learn (d p : Kernel) (k name : String) (rename : String → String) : Kernel :=
  match p.needs.get? k with
  | some a => if d.needs.contains name then d else
    {d with needs := d.needs.insert name {a with args := a.args.map (Yuta.Metatheory.SigMap.act {glob := d.explicit ∘ d.view.glob ∘ rename})}}
  | none => d

/-- Put the declarations of `p` after those of `d`. `fills` gives, newest first,
the names in `d` that fill the holes of `p`. Only the types of these are compared
with what the holes ask for. The original slots and saved emissions of
the client are retained by `Yuta.Admission.linkStored`. `rename` says what the names of `p` are called now. -/
def link (d p : Kernel) (fills : List (Option String)) (rename : String → String) (act : Expr → Expr) : Option Kernel := do
  let u ← Yuta.Admission.union d.log p.log
  let T := u.log.tabled.table
  let out := d.module.larger u.right
  let client := p.module.larger u.left
  let l ← Yuta.Admission.linkStored T.2 out client (fills.map fun k => k.bind (d.level.get? ·))
  let n := p.module.items.length
  let m := l.out.items.length
  let place := fun (level : Nat) => m-1-l.ren.to (n-1-level)
  let old := {d with fams := u.fams, log := u.log, module := l.out}
  -- Oldest first, so that every body is in its place in the later ones.
  let names := (p.level.toList.filter fun (k,_) => p.bodies.contains k).mergeSort fun a b => a.2 ≤ b.2
  return names.foldl (fun d (k,i) => if d.level.contains (rename k) then d else
    let t := act ((p.bodies.get? k).getD (.global k))
    {d with level := d.level.insert (rename k) (place i), bodies := d.bodies.insert (rename k) t}) old

/-- Some family without constructors has an inhabitant over the remaining holes.
Only typing matters here, including for laws checked in index mode. -/
def ProvesEmpty (d : Kernel) : Prop :=
  ∃ key g xs t, d.fams.sig.find key = some g ∧ g.shape.rows = [] ∧
    _root_.Yuta.Typing.Types d.fams.sig (Yuta.Admission.scope d.module.items).ctx t (.fam key xs)

/-- Recover the evidence from the actual checked declaration. A function into
an empty family, or an assumption with no body, is not a certificate. -/
def emptyLaw? (d : Kernel) (name : String) : Option (PLift d.ProvesEmpty) := do
  let n ← d.level.get? name
  guard (n < d.module.items.length)
  match mem : d.module.items[d.module.items.length - 1 - n]? with
  | some ⟨m, .fam key xs, some t⟩ =>
    match found : d.fams.sig.find key with
    | some g =>
      if empty : g.shape.rows = [] then
        some ⟨by
          obtain ⟨x,ys,j⟩ := d.module.built.inhabitedFamily d.log.tabled.table.1.tidy (List.mem_of_getElem? mem)
          exact ⟨key,g,ys,x,found,empty,j⟩⟩
      else none
    | none => none
  | _ => none

/-- A link into any larger checked table still cannot close this part. -/
theorem ProvesEmpty.notWhole {p : Kernel} (bad : p.ProvesEmpty) {L : Fams}
    (log : Yuta.Admission.Log L) (larger : Yuta.Admission.Larger p.fams L)
    (l : Yuta.Admission.Linked L p.module.items) : ¬ Yuta.Admission.Whole l.out.items := by
  obtain ⟨key,g,xs,t,found,empty,j⟩ := bad
  obtain ⟨K,T⟩ := log.tabled.table
  exact fun w => l.conflict T K w (larger.find _ _ found) empty
    (Yuta.Admission.typesGrow larger j)

/-- Forget only the public spelling. The actual link determines a typed
map from the open assumptions, even when the result is still open. -/
theorem link_context {d p out : Kernel} {fills rename act}
    (made : d.link p fills rename act = some out) :
    ∃ u : Yuta.Admission.Union p.fams d.fams, ∃ l : Yuta.Admission.Linked u.fams p.module.items,
      Yuta.Admission.union d.log p.log = some u ∧
      out.fams = u.fams ∧ out.module.items = l.out.items := by
  unfold link at made
  obtain ⟨u,hu,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨l,_,made⟩ := Option.bind_eq_some_iff.mp made
  refine ⟨u,l,hu,?_⟩
  cases made
  apply List.foldlRecOn (motive := fun k : Kernel =>
    k.fams = u.fams ∧ k.module.items = l.out.items)
  · exact ⟨rfl,rfl⟩
  · rintro k h ⟨key,i⟩ _
    dsimp only
    constructor
    · split <;> exact h.1
    · by_cases b : k.level.contains (rename key) = true
      · rw [ite_eq_left b]; exact h.2
      · rw [ite_eq_right b]; exact h.2

theorem linkConflict {d p out : Kernel} {fills rename act} (bad : p.ProvesEmpty)
    (made : d.link p fills rename act = some out) : ¬ Yuta.Admission.Whole out.module.items := by
  obtain ⟨u,l,_,_,same⟩ := link_context made
  rw [same]
  exact bad.notWhole u.log u.left l

#print axioms emptyLaw?
#print axioms ProvesEmpty.notWhole
#print axioms linkConflict

/-- All public term queries check the scope of both expressions. Host calls
can also supply a translated annotation directly to prepareCall. -/
@[inline] def withInput {α : Type} (d : Kernel) (t ty : Expr) (use : Expr → Option α) : Option α :=
  if fixedAt 0 t && fixedAt 0 ty then use (d.entry ty) else none

/-- Translate the term and its annotation once. The caller chooses what
to keep from the checked judgment without requesting machine code. -/
@[inline] def withChecked {α : Type} (d : Kernel) (t ty : Expr)
    (keep : ∀ x a, Yuta.Admission.CheckedTerm d.fams d.module.scope x a → α) : Option α :=
  d.withInput t ty fun a =>
  let x := d.entry t
  match Yuta.Admission.termR d.log.tabled.table.2.ready d.module.known x a with
  | .isTrue j => some (keep x a j)
  | .isFalse _ => none

def accepts (d : Kernel) (t ty : Expr) : Bool :=
  (d.withChecked t ty fun _ _ _ => ()).isSome

theorem withChecked_iff {α : Type} (d : Kernel) (t ty : Expr)
    (keep : ∀ x a, Yuta.Admission.CheckedTerm d.fams d.module.scope x a → α) {r : α} :
    d.withChecked t ty keep = some r ↔ (fixedAt 0 t && fixedAt 0 ty) = true ∧
      ∃ j, keep (d.entry t) (d.entry ty) j = r := by
  unfold withChecked withInput
  cases fixedAt 0 t && fixedAt 0 ty <;> simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, reduceCtorEq]
  cases Yuta.Admission.termR d.log.tabled.table.2.ready d.module.known (d.entry t) (d.entry ty) with
  | isTrue j => exact ⟨fun e => ⟨j,Option.some.inj e⟩,fun ⟨_,e⟩ => congrArg some e⟩
  | isFalse bad => exact iff_of_false nofun fun ⟨j,_⟩ => bad j

theorem accepts_iff (d : Kernel) (t ty : Expr) :
    d.accepts t ty = true ↔ (fixedAt 0 t && fixedAt 0 ty) = true ∧
      Yuta.Admission.CheckedTerm d.fams d.module.scope (d.entry t) (d.entry ty) := by
  simp [accepts,Option.isSome_iff_exists,withChecked_iff]

/-- For normalization retain the term after context substitution. The
checking-only entry does not need to retain this result. -/
def checkedScope (d : Kernel) (t ty : Expr) : Option Expr :=
  d.withInput t ty fun a => Yuta.Admission.checkedOutput d.log.tabled.table.2.ready d.module.known (d.entry t) a

theorem checkedScope_iff (d : Kernel) (t ty : Expr) {x} :
    d.checkedScope t ty = some x ↔
      d.accepts t ty = true ∧ d.module.scope.at_ (d.entry t) = x := by
  rw [accepts_iff]
  unfold checkedScope withInput
  cases fixedAt 0 t && fixedAt 0 ty <;> simp [Yuta.Admission.checkedOutput_iff]

/-! ### Running

What runs is the accepted term over the accepted entries. -/

def families (d : Kernel) : Yuta.Term.Env := Machine.families d.fams.sig

-- A definition may refer to an earlier definition twice, even when its
-- syntax has no branching constructors. Keep that sharing during evaluation.
def normalize (d : Kernel) (x : Expr) : E Expr := compute (d.module.scope.at_ x)
private def sharedNormal (d : Kernel) (x : Expr) : E Expr := Shared.normal limit (d.module.scope.at_ x)

@[csimp] private theorem normalize_eq : @normalize = @sharedNormal := by
  funext d x
  exact (Shared.normal_eq ..).symm

/-- Normalize in the checked scope. Imported names without a body remain
distinct free variables, including when comparing the parameters of aliases. -/
def answer (d : Kernel) (t : Expr) : E Expr := d.normalize (d.entry t)

/-- A computed term with the names of the elaborator, to print it. -/
partial def read (d : Kernel) (t : Expr) : E Expr :=
  go (d.needs.toList.map fun (k,n) =>
    (k,n.name,Thunk.mk fun _ => n.args.mapM (d.normalize ∘ bindNames d.look 0))) 0 t
where go (table : List (String × String × Thunk (E (List Expr)))) (depth : Nat) (t : Expr) : E Expr := do
  let under := go table
  let go := under depth
  let name := fun (g : String) (ps : List Expr) => do
    match table.filter fun (_,h,_) => h == g with
    | [(k,_)] => return k
    | ks => for (k,_,args) in ks do
        -- Alias arguments refer to the outer context, even under local binders.
        if (← args.get).map (lift depth) == ps then return k
      throw s!"{g} has no name here"
  let arity := fun g => ((d.fams.sig.find g).map (·.params)).getD 0
  match t with
  | .var _ | .global _ | .univ _ => return t
  | .pi k b a t => return .pi k b (← go a) (← under (depth+1) t)
  | .lam k b a t => return .lam k b (← go a) (← under (depth+1) t)
  | .sigma b c a t => return .sigma b c (← go a) (← under (depth+1) t)
  | .app f x => return .app (← go f) (← go x)
  | .pack a x y => return .pack (← go a) (← go x) (← go y)
  | .split x m t => return .split (← go x) (← under (depth+1) m) (← under (depth+2) t)
  | .fam g xs => return .fam (← name g (xs.take (arity g))) (← (xs.drop (arity g)).mapM go)
  | .intro g j xs => return .intro (← name g (xs.take (arity g))) j (← (xs.drop (arity g)).mapM go)
  | .elim g p m bs x => return .elim g p (← go m) (← bs.mapM go) (← go x)
end Kernel

structure Env extends Yuta.Term.Env where
  kernel : Kernel := default
  /-- How the declarations were made, newest first, and what there was before each. -/
  log : List (Made × Yuta.Term.Env × Kernel) := []

instance : Inhabited Env := ⟨{toEnv := {}}⟩
instance : Coe Env Yuta.Term.Env := ⟨Env.toEnv⟩

def table (d : Yuta.Term.Env) : Made → Yuta.Term.Env
  | .data name share _ f _ => {d with
      families := (name,share,f)::d.families
      data := if share then name::d.data else d.data}
  | .const name b body => {d with globals :=
      ⟨name,b,match body with | some t => .definition t | none => .external⟩::d.globals}

def Env.push (d : Env) (i : Made) : Option Env := do
  return {toEnv := table d.toEnv i, kernel := ← d.kernel.push i, log := (i,d.toEnv,d.kernel)::d.log}

/-- Repeat for the elaborator what the kernel gets by linking. -/
def Env.know (d : Env) (i : Made) : Env := {d with toEnv := table d.toEnv i, log := (i,d.toEnv,d.kernel)::d.log}

/-- Why the kernel does not take a declaration. It answers only yes or no, so
this is found out afterwards. -/
inductive Reason where
  /-- It holds for some fillers of a hidden type and not for others. -/
  | hidden
  | otherType
  /-- It has the right type, but does not use its values as declared. -/
  | usage
  /-- A resource in a type whose values may be copied. -/
  | holdsResource
  | said (text : String)
  deriving BEq, Inhabited

def Reason.show : Reason → String
  | .hidden => "this depends on what fills a hidden type"
  | .otherType => "the value has another type than declared"
  | .usage => "not every value is used as declared"
  | .holdsResource => "opaque resource in data"
  | .said m => m

instance : MonadLift (Except String) (Except Reason) := ⟨Except.mapError .said⟩

/-- Types come first, in every part of the term. Only a term that has the right
type can fail to use its values as declared. Without a body there is nothing to
use, so the fault is in the type. -/
def Env.reason (d : Env) (a : Expr) (body : Option Expr) : Reason :=
  -- An unknown type is a variable in the kernel, so nothing takes its values apart.
  if (a::body.toList).any fun t => !Yuta.Metatheory.avoids d.kernel.open_.contains t then .hidden else
  let unfold := d.kernel.view.act
  let fits : E Bool := do
    let some t := body | do
      discard <| infer d.toEnv limit false [] (unfold a)
      throw "the kernel does not take this type"
    return (← compute (← infer d.toEnv limit false [] (unfold t)).ty) == (← compute (unfold a))
  match fits with
  | .error m => .said m
  | .ok false => .otherType
  | .ok true => .usage

/-- Trials that are discarded, or retried at another mode, do not need
the second traversal that explains a refusal. -/
def Env.attempt (d : Env) (name : String) (mode : Grant) (ty : Expr) (body : Option Expr) :
    Except (Thunk Reason) Env := do
  if d.globals.any (·.name == name) then throw (Thunk.mk fun _ => .said "duplicate global")
  let some e := d.push (.const name ⟨mode,ty⟩ body) | throw (Thunk.mk fun _ => d.reason ty body)
  return e

/-- Add a constant. Without a body it is unknown. With mode `index` its body
consumes nothing, and no term that runs can use the name. -/
def Env.constant (d : Env) (name : String) (mode : Grant) (ty : Expr) (body : Option Expr := none) : Except Reason Env :=
  (d.attempt name mode ty body).mapError Thunk.get

/-- Add a family, or a `hole` for one. `data` says that its values may be copied. -/
def Env.family (d : Env) (name : String) (data : Bool) (f : Family) (hole := false) (known : Option Alias := none) : Except Reason Env := do
  if (d.families.lookup name).isSome then throw (.said "duplicate family")
  match d.push (.data name data hole f known) with
  | some e => return e
  | none => throw (if data then .holdsResource else .said "this family is not well formed")

/-- The equality of a type with `m` indices, for every such type. Its parameters
are the types of the indices, each over the ones before it, and the type. -/
def equality (m : Nat) : Yuta.Typing.Decl :=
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
    [⟨(params ++ types).map (Field.stored ∘ Binder.index),Yuta.Typing.paramVars n (m+1) ++ vars m 1 ++ [.var 0,.var 0]⟩]⟩⟩

def equalities : Nat → Option Table
  | 0 => some default
  | m+1 => do
    let T ← equalities m
    match Yuta.Admission.dataR T.log.tabled.table.1 (equality m) [] with
    | .isTrue ok => some ⟨_,T.log.push (equality m) [] ok⟩
    | .isFalse _ => none

/-- One chunk of elaborated declarations, in source order. The input
environment contains the checked module, scope and family table. -/
def Env.checkChunk (base : Env) (xs : List Made) : Option Env := xs.foldlM Env.push base

-- old is the chronological suffix remaining after a checked prefix.
def Env.reviseFrom (d : Env) (old : List (Made × Yuta.Term.Env × Kernel)) (change : Made → Made) : Option Env :=
  let same := (old.takeWhile fun (i,_) => change i == i).length
  match old.drop same with
  | [] => some d
  | (i,env,kernel)::later =>
    Env.checkChunk {toEnv := env, kernel, log := d.log.drop (old.length-same)}
      ((i::later.map (·.1)).map change)

/-- Change some declarations, and check them and every later one again. What is
older than the first change stays as it was accepted. -/
def Env.revise (d : Env) (change : Made → Made) : Option Env :=
  d.reviseFrom d.log.reverse change

end Surface
