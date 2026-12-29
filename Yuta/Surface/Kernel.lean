import Yuta.Kernel.OneContext.Portable
import Yuta.Kernel.Parameters.Given
import Yuta.Kernel.OneContext.Tables
import Yuta.Surface.Machine
import Yuta.Kernel.UK2.Expansion
import Std.Data.HashMap

/-! The declarations made so far. They are a checked table of families and a
checked module over it, so there is no other way to add one than to have it
accepted (`OneContext.push_iff`, `OneContext.dataR`), and nothing is checked
again later. The lists repeat what the elaborator looks up.

The elaborator writes names. In the kernel a hole, a law, an unknown type and a
definition are all entries of one context, and a family is closed: the entries
that it needs are its first parameters, and `List[Page]` is `List` at `Page`. -/
namespace UK2.Shared
def expanded (defs : List (String × Expr)) := run
  {glob := fun _ k => (defs.lookup k).getD (.global k)}
  (fun _ => expand defs) (by intro d t; cases t <;> rw [expand.eq_def] <;> rfl) 0

@[csimp] theorem expanded_eq : @expand = @expanded := by
  funext defs t; unfold expanded; rw [run_eq]

def renamed (θ : UK3.SigMap) := run {
    glob := fun _ => θ.glob
    fam := fun _ k => .fam (θ.fam k)
    intro := fun _ k => .intro (θ.fam k)
    elim := fun _ k => .elim (θ.fam k)
  } (fun _ => θ.act) (by intro d t; cases t <;> rw [UK3.SigMap.act] <;> rfl) 0

@[csimp] theorem renamed_eq : @UK3.SigMap.act = @renamed := by
  funext θ t; unfold renamed; rw [run_eq]

def scope (n : Nat) (t : Expr) := equal (vars (restrictVars n) 0 t) t
@[csimp] theorem scope_eq : @fixedAt = @scope := by
  funext n t; unfold fixedAt scope; rw [vars_eq,equal_eq]

attribute [csimp] choose_eq
end UK2.Shared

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
  /-- Closed, with explicit families. The names in them are entries without a body. -/
  args : List Expr := []
  /-- The types of these arguments in the kernel, each over the ones before it. -/
  types : List Expr := []
  deriving Inhabited

/-- A motive and a branch get the first arguments again, and do not use them. -/
def Needs.idle (f : Needs) (c : Calls) (t : Expr) : Expr :=
  f.types.zipIdx.foldr (fun (a,i) t => .lam c .index (subst (f.args.take i).reverse a) (lift 1 t)) t

def Needs.idleFast (f : Needs) (c : Calls) (t : Expr) : Expr :=
  Param.Prefix.build (.lam c) (fun (a,i) => subst (f.args.take i).reverse a) 0 f.types.zipIdx t

@[csimp] theorem Needs.idle_eq : @Needs.idle = @Needs.idleFast := by
  funext f c t
  unfold Needs.idleFast
  rw [Param.Prefix.build_zero]
  rfl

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
  UK2.Shared.run {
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
      cases t <;> rw [write] <;> simp only [UK2.Shared.Action.step,writeMap])

@[csimp] private theorem written_eq : @write = @written := by
  funext look needs d t; exact (UK2.Shared.run_eq ..).symm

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
  log : OneContext.Log fams
  module : OneContext.Module fams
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
def view (d : Kernel) : UK3.SigMap := go d.level.size
where go : Nat → UK3.SigMap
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

deriving instance Hashable for YutaUsage.Calls, YutaUsage.PassMode, YutaUsage.Mode, UK2.Expr, UK2.Binder, UK2.Field, UK2.Row, UK2.Family

/-- The closed form of a family, with its bodies in place, and which of its
parameters must be types whose values can be copied. Two parts may see different
bodies behind one name, so the name in the table tells the content as well. -/
def closed (d : Kernel) (name : String) (share : Bool) (f : Family) : Needs × Param.Decl × List Nat :=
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
    | (.child m ix,i) => .child m (Param.paramVars n i ++ ix.map (go i))
  let rows := f.rows.map fun r => (⟨fields r,Param.paramVars n r.fields.length ++ r.result.map (go r.fields.length)⟩ : Row)
  let shape : Family := ⟨types ++ f.indices.zipIdx.map fun (a,i) => go i a,rows⟩
  let own := s!"{name}#{hash (n,share,shape)}"
  let decl : Param.Decl := ⟨own,n,if share then some [] else none,shape⟩
  let copied := ks.zipIdx.filterMap fun (k,i) =>
    if (d.level.get? k).any fun l => d.module.scope.names[d.module.items.length-1-l]? == some .copied then some i else none
  (⟨own,args,types⟩,decl,copied)

def extend (d : Kernel) (name : String) (i : Item) (f : Kernel → Kernel)
    (saved : Option OneContext.ClosedItem := none) : Option Kernel := do
  let m ← match saved with
    | none => d.module.push d.log.tabled.table.2.ready i
    | some c => c.use? d.module i
  return f {d with module := m, level := d.level.insert name d.module.items.length}

def family (d : Kernel) (name : String) (f : Param.Decl) (need : List Nat) (n : Needs) : Option Kernel :=
  -- The table of another part may have it.
  if d.fams.sig.find f.name == some f && d.fams.need f.name == need then some {d with needs := d.needs.insert name n} else
  let T := d.log.tabled.table
  match OneContext.dataR T.1 f need with
  | .isFalse _ => none
  | .isTrue ok =>
    let log := d.log.push f need ok
    have w : OneContext.Larger d.fams (d.fams.push f need) := (OneContext.Larger.refl _).more need ok.1.1.2.1
    some {d with fams := _, log, module := d.module.larger w T.1.known log.tabled.table.1.tidy, needs := d.needs.insert name n}

/-- The same entries over a table that has the families of `T` as well. -/
def adopt (d : Kernel) (T : Table) : Option Kernel := do
  let u ← OneContext.union T.log d.log
  return {d with
    fams := u.fams, log := u.log
    module := d.module.larger u.left d.log.tabled.table.1.known u.log.tabled.table.1.tidy}

/-- Whether the family `g` at `args` is the family `f`. -/
def agrees (d : Kernel) (n : Needs) (g : Param.Decl) (share : Bool) (f : Family) : Bool :=
  let ps := (n.args.map (bindNames d.look 0)).reverse
  let at_ := fun (i : Nat) (t : Expr) => UK2.mapVars (fun b j =>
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

def pushUsing (d : Kernel) (saved : Option OneContext.ClosedItem) : Made → Option Kernel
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
    d.extend k ⟨b.mode,d.entry b.ty,body.map d.entry⟩ (fun d' => match body with
      | some t => {d' with bodies := d'.bodies.insert k t}
      | none => {d' with open_ := d'.open_.insert k (d.explicit (d.view.act b.ty))}) saved

def push (d : Kernel) : Made → Option Kernel := d.pushUsing none

/-- The family `k` of `p` is called `name` here, and the entry `x` is `rename x`. -/
def learn (d p : Kernel) (k name : String) (rename : String → String) : Kernel :=
  match p.needs.get? k with
  | some a => if d.needs.contains name then d else
    {d with needs := d.needs.insert name {a with args := a.args.map (UK3.SigMap.act {glob := d.explicit ∘ d.view.glob ∘ rename})}}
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
    let t := act ((p.bodies.get? k).getD (.global k))
    {d with level := d.level.insert (rename k) (place i), bodies := d.bodies.insert (rename k) t}) old

/-- Some family without constructors has an inhabitant over the remaining holes.
Only typing matters here, including for laws checked in index mode. -/
def ProvesEmpty (d : Kernel) : Prop :=
  ∃ key g xs t, d.fams.sig.find key = some g ∧ g.shape.rows = [] ∧
    _root_.Param.Types d.fams.sig (OneContext.scope d.module.items).ctx t (.fam key xs)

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
    (log : OneContext.Log L) (larger : OneContext.Larger p.fams L)
    (l : OneContext.Linked L p.module.items) : ¬ OneContext.Whole l.out.items := by
  obtain ⟨key,g,xs,t,found,empty,j⟩ := bad
  obtain ⟨K,T⟩ := log.tabled.table
  exact fun w => l.conflict T K w (larger.find _ _ found) empty
    (OneContext.typesGrow larger p.log.tabled.table.1.known K.tidy j)

/-- The name bookkeeping after `linkAll` leaves the linked items unchanged. -/
theorem linkConflict {d p out : Kernel} {fills rename act} (bad : p.ProvesEmpty)
    (made : d.link p fills rename act = some out) : ¬ OneContext.Whole out.module.items := by
  unfold link at made
  obtain ⟨u,_,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨l,_,made⟩ := Option.bind_eq_some_iff.mp made
  have same : out.module.items = l.out.items := by
    cases made
    apply List.foldlRecOn (motive := fun k : Kernel => k.module.items = l.out.items)
    · rfl
    · rintro k h ⟨key,i⟩ _
      dsimp only
      by_cases b : k.level.contains (rename key) = true
      · rw [ite_eq_left b]; exact h
      · rw [ite_eq_right b]; exact h
  rw [same]
  exact bad.notWhole u.log u.left l

#print axioms emptyLaw?
#print axioms ProvesEmpty.notWhole
#print axioms linkConflict

/-- Whether a closed term may run once. `OneContext.Built.safe` says what this establishes. -/
def accepts (d : Kernel) (t ty : Expr) : Bool :=
  fixedAt 0 t && fixedAt 0 ty && match OneContext.termR d.log.tabled.table.2.ready d.module.known (d.entry t) (d.entry ty) with
    | .isTrue _ => true
    | .isFalse _ => false

/-! ### Running

What runs is the accepted term over the accepted entries. -/

def families (d : Kernel) : UK2.Env := Machine.families d.fams.sig

def load (d : Kernel) (t : Expr) : E Machine.Value := Machine.load d.families d.module.items (d.entry t)
def answer (d : Kernel) (t : Expr) : E Expr := Machine.answer d.module.items (d.entry t)

/-- A computed term with the names of the elaborator, to print it. -/
partial def read (d : Kernel) (t : Expr) : E Expr :=
  go (d.needs.toList.map fun (k,n) => (k,n.name,Thunk.mk fun _ => n.args.mapM (Machine.answer d.module.items ∘ bindNames d.look 0))) t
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

/-- A replayable prefix. Incremental checking only asks for the last
closed item, so keep that projection separate from the name tables. -/
structure Snapshot where
  restore : Unit → Kernel
  last : Unit → Option OneContext.ClosedItem
  valid : last () = (restore ()).module.closedItem?

def Kernel.snapshot (k : Kernel) : Snapshot :=
  ⟨fun _ => k, fun _ => k.module.closedItem?, rfl⟩

def Snapshot.get (s : Snapshot) := s.restore ()

theorem Snapshot.exact (s : Snapshot) : s.get.snapshot = s := by
  cases s with
  | mk f g h =>
    have e : (fun _ : Unit => (f ()).module.closedItem?) = g := by
      funext u; cases u; exact h.symm
    subst g
    have a : (fun _ : Unit => f ()) = f := by funext u; cases u; rfl
    cases a
    rfl

abbrev Backup (k : Kernel) := {f : Unit → Kernel // f () = k}

def Kernel.backup (k : Kernel) : Backup k := ⟨fun _ => k,rfl⟩

theorem Kernel.backup_eq (k : Kernel) (b : Backup k) : k.backup = b := by
  apply Subtype.ext
  funext u; cases u; exact b.property.symm

structure Env extends UK2.Env where
  kernel : Kernel := default
  /-- How the declarations were made, newest first, and what there was before each. -/
  log : List (Made × UK2.Env × Snapshot) := []
  backup : Backup kernel := kernel.backup

instance : Inhabited Env := ⟨{toEnv := {}}⟩
instance : Coe Env UK2.Env := ⟨Env.toEnv⟩

def table (d : UK2.Env) : Made → UK2.Env
  | .data name share _ f _ => {d with
      families := (name,share,f)::d.families
      data := if share then name::d.data else d.data}
  | .const name b body => {d with globals :=
      ⟨name,b,match body with | some t => .definition t | none => .external⟩::d.globals}

def Env.reset (d : Env) (k : Kernel) : Env := {d with kernel := k, backup := k.backup}

theorem Env.reset_self (d : Env) : d.reset d.kernel = d := by
  unfold reset
  rw [Kernel.backup_eq _ d.backup]

private def lastItem {D} (m : OneContext.Module D) (_ : Unit) := m.closedItem?

private def Env.before (d : Env) : Snapshot := d.kernel.snapshot

private def Env.saved (d : Env) : Snapshot :=
  ⟨d.backup.val,lastItem d.kernel.module,by rw [d.backup.property]; rfl⟩

@[csimp] theorem Env.before_eq : @Env.before = @Env.saved := by
  funext d
  rw [← Snapshot.exact d.saved]
  unfold before saved Snapshot.get
  simp only [d.backup.property]

/-- The original update, retaining the kernel before the declaration. -/
def Env.advance (d : Env) (i : Made) (saved : Option OneContext.ClosedItem)
    (step : Kernel → Option Kernel) (_same : step d.kernel = d.kernel.pushUsing saved i) : Option Env := do
  let k ← step d.kernel
  return {toEnv := table d.toEnv i, kernel := k, log := (i,d.toEnv,d.before)::d.log}

/-- The four name maps, in insertion order when replayed. -/
private structure Maps where
  level : Std.HashMap String Nat
  bodies : Std.HashMap String Expr
  open_ : Std.HashMap String Expr
  needs : Std.HashMap String Needs

private def Kernel.maps (k : Kernel) : Maps := ⟨k.level,k.bodies,k.open_,k.needs⟩

private inductive Edit where
  | entry (name : String) (level : Nat) (body : Bool) (t : Expr)
  | family (name : String) (n : Needs)
  | skip

private def Edit.apply (e : Edit) (m : Maps) : Maps :=
  match e with
  | .entry k l true t => {m with level := m.level.insert k l, bodies := m.bodies.insert k t}
  | .entry k l false t => {m with level := m.level.insert k l, open_ := m.open_.insert k t}
  | .family k n => {m with needs := m.needs.insert k n}
  | .skip => m

private def edit (e : Kernel) (i : Made) : Edit :=
  match i with
  | .const k _ (some t) => .entry k (e.level[k]?.getD 0) true t
  | .const k _ none | .data k _ true .. =>
    match e.open_[k]? with
    | some t => .entry k (e.level[k]?.getD 0) false t
    | none => .skip
  | .data k _ false .. =>
    match e.needs[k]? with
    | some n => .family k n
    | none => .skip

private theorem aliasMaps {d e : Kernel} {k share f a} (h : d.alias k share f a = some e) :
    ∃ n, e.maps = {d.maps with needs := d.needs.insert k n} := by
  unfold Kernel.alias at h
  split at h
  · obtain ⟨_,q,h⟩ := Option.bind_eq_some_iff.mp h; cases q
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨_,rfl⟩
  · obtain ⟨_,q,h⟩ := Option.bind_eq_some_iff.mp h
    unfold Kernel.adopt at q
    obtain ⟨_,_,q⟩ := Option.bind_eq_some_iff.mp q; cases q
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨_,rfl⟩

private theorem edit_eq {d e : Kernel} {saved i} (h : d.pushUsing saved i = some e) :
    (edit e i).apply d.maps = e.maps := by
  unfold Kernel.pushUsing at h
  cases i with
  | const k b body =>
    dsimp only at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    unfold Kernel.extend at h
    cases saved <;> obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h <;>
      cases h <;> cases body <;> simp [edit,Edit.apply,Kernel.maps]
  | data k share hole f known =>
    dsimp only at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases hole
    · have added : ∃ n, e.maps = {d.maps with needs := d.needs.insert k n} := by
        simp only [Bool.false_eq_true,↓reduceIte] at h
        split at h
        · rename_i q
          obtain ⟨_,_,q⟩ := Option.bind_eq_some_iff.mp q
          cases h; exact aliasMaps q
        · unfold Kernel.family at h
          dsimp only at h
          split at h
          · cases h; exact ⟨_,rfl⟩
          · split at h
            · cases h
            · cases h; exact ⟨_,rfl⟩
      obtain ⟨n,he⟩ := added
      have ne : e.needs = d.needs.insert k n := congrArg Maps.needs he
      simp [edit,ne,Edit.apply,he]; rfl
    · simp only [↓reduceIte] at h
      unfold Kernel.extend at h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp [edit,Edit.apply,Kernel.maps]

/-- Keep the checked module and replay just the insertions. The recipe
has to reproduce the entire accepted kernel, not only its lookups. -/
private def nextBackup {d e : Kernel} {saved i} (old : Backup d)
    (ok : d.pushUsing saved i = some e) : Backup e :=
  if e.level.size + e.needs.size < 32 then e.backup else
  let delta := edit e i
  let fams := e.fams
  let log := e.log
  let m := e.module
  ⟨fun _ =>
    let r := delta.apply (old.val ()).maps
    ⟨fams,log,m,r.level,r.bodies,r.open_,r.needs⟩, by
      dsimp only
      rw [old.property,edit_eq ok]; rfl⟩

private def Env.replaying (d : Env) (i : Made) (saved : Option OneContext.ClosedItem)
    (step : Kernel → Option Kernel) (same : step d.kernel = d.kernel.pushUsing saved i) : Option Env :=
  match h : step d.kernel with
  | none => none
  | some k => some {toEnv := table d.toEnv i, kernel := k, log := (i,d.toEnv,d.before)::d.log,
                    backup := nextBackup d.backup (same.symm.trans h)}

@[csimp] theorem Env.advance_eq : @Env.advance = @Env.replaying := by
  funext d i saved step same
  unfold advance replaying
  split
  · rename_i h; rw [h]; rfl
  · rename_i k h
    rw [← Kernel.backup_eq k (nextBackup d.backup (same.symm.trans h)),h]
    rfl

def Env.pushUsing (d : Env) (saved : Option OneContext.ClosedItem) (i : Made) : Option Env :=
  d.advance i saved (fun k => k.pushUsing saved i) rfl

def Env.push (d : Env) : Made → Option Env := d.pushUsing none

/-- Repeat for the elaborator what the kernel gets by linking. -/
def Env.know (d : Env) (i : Made) : Env := {d with toEnv := table d.toEnv i, log := (i,d.toEnv,d.before)::d.log}

/-- The type of a term that has one, read off its shape. Nothing is checked
here: the kernel does that, once, when the declaration is finished. `unfold` puts
the definitions in their places. -/
partial def readType (d : UK2.Env) (unfold : Expr → Expr) (g : Ctx) (t : Expr) : E Expr := do
  let read := fun g t => do compute (unfold (← readType d unfold g t))
  match t with
  | .var i => match g[i]? with
    | some b => return lift (i+1) b.ty
    | none => throw "unbound index"
  | .global k => match d.globals.find? (·.name == k) with
    | some e => return e.binding.ty
    | none => throw "unknown global"
  | .univ l => return .univ (l+1)
  | .pi _ b a e | .sigma b _ a e => return .univ (max (← sortLevel (← read g a)) (← sortLevel (← read (⟨b,a⟩::g) e)))
  | .lam k b a e => return .pi k b a (← readType d unfold (⟨b,a⟩::g) e)
  | .app f x => do
    let .pi _ _ _ e ← read g f | throw "expected pi"
    return subst [x] e
  | .pack s _ _ => return s
  | .split x m _ => return subst [x] m
  | .fam .. => return .univ 0
  | .intro k j xs => do
    let some row := (← family d k).rows[j]? | throw "invalid constructor"
    return .fam k (row.result.map (subst xs.reverse))
  | .elim _ _ m _ x => do
    let .fam _ ix ← read g x | throw "expected family"
    return apps m (ix ++ [x])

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
  if (a::body.toList).any fun t => !UK3.avoids d.kernel.open_.contains t then .hidden else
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
def Env.attempt (d : Env) (name : String) (mode : Mode) (ty : Expr) (body : Option Expr)
    (saved : Option OneContext.ClosedItem := none) : Except (Thunk Reason) Env := do
  if d.globals.any (·.name == name) then throw (Thunk.mk fun _ => .said "duplicate global")
  let some e := d.pushUsing saved (.const name ⟨mode,ty⟩ body) | throw (Thunk.mk fun _ => d.reason ty body)
  return e

/-- Add a constant. Without a body it is unknown. With mode `index` its body
consumes nothing, and no term that runs can use the name. -/
def Env.constant (d : Env) (name : String) (mode : Mode) (ty : Expr) (body : Option Expr := none) : Except Reason Env :=
  (d.attempt name mode ty body).mapError Thunk.get

/-- Add a family, or a `hole` for one. `data` says that its values may be copied. -/
def Env.family (d : Env) (name : String) (data : Bool) (f : Family) (hole := false) (known : Option Alias := none) : Except Reason Env := do
  if (d.families.lookup name).isSome then throw (.said "duplicate family")
  match d.push (.data name data hole f known) with
  | some e => return e
  | none => throw (if data then .holdsResource else .said "this family is not well formed")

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

/-- Observe a snapshot as the old log entry, including every name table. -/
def Env.history (d : Env) : List (Made × UK2.Env × Kernel) :=
  d.log.map fun (i,e,k) => (i,e,k.get)

theorem Env.know_history (d : Env) (i : Made) :
    (d.know i).history = (i,d.toEnv,d.kernel)::d.history := rfl

theorem Env.pushUsing_history (d : Env) (saved i) :
    (d.pushUsing saved i).map (fun e => (e.toEnv,e.kernel,e.history)) =
    (d.kernel.pushUsing saved i).map fun k =>
      (table d.toEnv i,k,(i,d.toEnv,d.kernel)::d.history) := by
  dsimp only [pushUsing,advance]
  cases d.kernel.pushUsing saved i <;> rfl

/-- Change some declarations, and check them and every later one again. What is
older than the first change stays as it was accepted. -/
def Env.revise (d : Env) (change : Made → Made) : Option Env :=
  let old := d.history.reverse
  let same := (old.takeWhile fun (i,_) => change i == i).length
  match old.drop same with
  | [] => some d
  | (i,env,kernel)::later =>
    let log := (d.history.drop (d.history.length-same)).map fun (m,e,k) => (m,e,k.snapshot)
    ((i::later.map (·.1)).map change).foldlM Env.push {toEnv := env,kernel,log}

private def Env.reviseFast (d : Env) (change : Made → Made) : Option Env :=
  let old := d.log.reverse
  let same := (old.takeWhile fun (i,_) => change i == i).length
  match old.drop same with
  | [] => some d
  | (i,env,kernel)::later =>
    ((i::later.map (·.1)).map change).foldlM Env.push {toEnv := env, kernel := kernel.get, log := d.log.drop (d.log.length-same)}

@[csimp] theorem Env.revise_eq : @Env.revise = @Env.reviseFast := by
  funext d change
  unfold revise reviseFast history
  simp only [← List.map_reverse, List.takeWhile_map, List.length_map, ← List.map_drop,
    List.map_map, Function.comp_def, Snapshot.exact]
  cases d.log.reverse.drop (d.log.reverse.takeWhile fun (i,_) => change i == i).length with
  | nil => rfl
  | cons a xs => simp [List.map_map,Function.comp_def]

end Surface
