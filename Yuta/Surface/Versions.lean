import Yuta.Surface.Print
import Yuta.Surface.Approval

/-! Two versions of the same modules, side by side. What both versions say in
the same words, about the same things, stays one declaration. The rest of the
second version gets its number after each name, so `put` and `put@2` can be written
in one program. Nothing else is declared with `@`, so no such name is taken. The result is ordinary source, checked like any other. -/
namespace Surface

def itemsOf (m : Spec) : List Item := m.items.filter fun | .use .. => false | _ => true

def fills (all : List Spec) (m : Spec) (i : Item) : Bool :=
  m.of.any fun s => all.any fun k => k.name == s && (itemsOf k).any fun h => h.name == i.name && isHole h

/-- The declarations by their keys, read for what they mean. -/
def meant (all : List Spec) : List (String × Resolved) :=
  all.flatMap fun m =>
    let s := Place.at all m
    (itemsOf m).map fun i => (m.name ++ "." ++ i.name,i.resolve s)

private def kept {α : Type} (ok : List α → α → Bool) (xs : List α) := xs.filter (ok xs)

/-- Delete unsupported declarations until the dependency set is closed.
Each recursive call removes at least one entry, including on cyclic inputs. -/
def retainClosed {α : Type} (ok : List α → α → Bool) (xs : List α) : List α :=
  let ys := kept ok xs
  if _h : ys.length = xs.length then xs else retainClosed ok ys
termination_by xs.length
decreasing_by exact Nat.lt_of_le_of_ne (List.length_filter_le (ok xs) xs) _h

theorem retainClosed_subset {α : Type} (ok : List α → α → Bool) (xs : List α) :
    retainClosed ok xs ⊆ xs := by
  induction xs using retainClosed.induct ok with
  | case1 xs ys h =>
    simp only [retainClosed,show (kept ok xs).length = xs.length from h, ↓reduceDIte]
    exact List.Subset.refl _
  | case2 xs ys h ih =>
    rw [retainClosed]
    simp only [show (kept ok xs).length ≠ xs.length from h, ↓reduceDIte]
    exact ih.trans fun _ h => (List.mem_filter.mp h).1

theorem retainClosed_valid {α : Type} (ok : List α → α → Bool) (xs : List α) :
    ∀ k ∈ retainClosed ok xs, ok (retainClosed ok xs) k = true := by
  induction xs using retainClosed.induct ok with
  | case1 xs ys h =>
    simp only [retainClosed,show (kept ok xs).length = xs.length from h, ↓reduceDIte]
    exact List.filter_eq_self.mp ((List.filter_sublist (p := ok xs) (l := xs)).eq_of_length h)
  | case2 xs ys h ih =>
    rw [retainClosed]
    exact (dite_eq_right h).symm ▸ ih

theorem retainClosed_greatest {α : Type} (ok : List α → α → Bool)
    (mono : ∀ {xs ys : List α}, xs ⊆ ys → ∀ k, ok xs k = true → ok ys k = true)
    {zs : List α} (valid : ∀ k ∈ zs, ok zs k = true)
    (xs : List α) (inside : zs ⊆ xs) : zs ⊆ retainClosed ok xs := by
  induction xs using retainClosed.induct ok with
  | case1 xs ys h =>
    rw [retainClosed]
    simpa only [show (kept ok xs).length = xs.length from h, ↓reduceDIte] using inside
  | case2 xs ys h ih =>
    rw [retainClosed]
    simp only [show (kept ok xs).length ≠ xs.length from h, ↓reduceDIte]
    exact ih fun k hk => List.mem_filter.mpr ⟨inside hk,mono inside k (valid k hk)⟩

/-- The declarations that two versions have in common: they say the same about
declarations in common. A hole is common only if `holes` says that both versions
will be filled by the same thing. -/
def common (old new : List Spec) (holes : Bool) : List String :=
  let before := meant old
  let start := (new.flatMap fun m => (itemsOf m).filterMap fun i =>
    if (holes || !isHole i) && !fills new m i then some (m.name ++ "." ++ i.name) else none)
  let same := (meant new).filter fun (k,r) => start.contains k && (before.lookup k).any (·.item.same r.item)
  let supports := fun (xs : List (String × Resolved)) =>
    let keys := xs.map Prod.fst
    fun (_,r) => r.item.uses.all keys.contains
  (retainClosed supports same).map Prod.fst

/-- A name in the second version. -/
def second (x : String) : String := x ++ "@2"
/-- The name without its version. -/
def original (x : String) : String := (x.takeWhile (· != '@')).toString

/-- The interface of a version: what remains when nothing is filled. -/
def interface (ms : List Spec) : List Spec := ms.filter (·.of.isNone)

structure Versions where
  old : List Spec
  /-- The second version without what is common, under its new names. -/
  new : List Spec
  /-- The keys of what is common. -/
  same : List String
  /-- Both, read for what they mean. -/
  before : List (String × Resolved)
  after : List (String × Resolved)

/-- The key in the second version. -/
def Versions.moved (v : Versions) (k : String) : String :=
  if v.same.contains k then k else ".".intercalate ((k.splitOn ".").map second)

def Versions.all (v : Versions) : List Spec := v.old ++ v.new

def Item.called (x : String) : Item ν → Item ν
  | .data d => .data {d with name := x}
  | .fn d => .fn {d with name := x}
  | i => i

/-- A declaration as the second version has it if nothing changed. -/
def Versions.other (v : Versions) (i : Item Name) : Item Name := (i.keys v.moved).called (second i.name)

/-- Put two versions into one program. Afterwards every name is read again: it
has to mean what it meant when the versions were apart. Words that mean nothing
could be alike, so each version has to be a program. With `holes`, only the
interfaces are put side by side, and share their holes. -/
def sideBySide {p q : Builder} (old : Readable p) (new : Readable q) (holes : Bool) : Err Versions := do
  -- What is filled in one version says nothing about the holes that both share.
  let part := fun (ms : List Spec) => if holes then interface ms else ms
  let (old,new) := (part old.modules,part new.modules)
  -- An ambiguous reference must not be mistaken for an absent reference
  -- when deciding which parts may be shared or renamed.
  for all in [old,new] do
    for m in all do
      for i in itemsOf m do settled all m i.pos i.name (i.resolve (.at all m)).item.names
  let v : Versions := ⟨old,[],common old new holes,meant old,[]⟩
  let module_ := fun x => if new.any (·.name == x) then second x else x
  let outline := new.map fun m =>
    let (shared,own) := (itemsOf m).partition fun i => v.same.contains (m.name ++ "." ++ i.name)
    ({m with
      name := second m.name, of := m.of.map module_, via := m.via.map module_
      items := (if shared.isEmpty then [] else [.use m.pos m.name]) ++
        (usesOf m).map (.use m.pos ∘ module_) ++ own.map fun i => i.called (second i.name)} : Spec)
  let was := meant new
  let moved ← (new.zip outline).mapM fun (m,m') => do
    let s := Place.at (old ++ outline) m'
    return {m' with items := ← m'.items.mapM fun i => do
      if i matches .use .. then return i
      let some r := was.lookup (m.name ++ "." ++ original i.name) | return i
      let r := {r with item := v.other r.item}
      let i := r.write s
      unless (i.resolve s).item.same r.item do
        fail i.pos s!"{original i.name} would mean something else beside the other version"
      return i}
  return {v with new := moved, after := meant (old ++ moved)}

/-- The types and functions that the second version writes in another way, or
that only one version has. What merely uses such a declaration is not named, and
laws are not either: they are what a comparison is about. -/
def Versions.changed (v : Versions) : List String :=
  let law := fun | .fn d => d.law | (_ : Item Name) => false
  let own := fun (rs : List (String × Resolved)) => rs.filter fun (_,r) => !law r.item
  let olds := own (v.before.filter fun (k,_) => v.old.any fun m => k.startsWith (m.name ++ "."))
  let differs := olds.filterMap fun (k,r) =>
    if v.same.contains k then none else match v.after.lookup (v.moved k) with
      | some r' => if r'.item.same (v.other r.item) then none else some k
      | none => some k
  let known := olds.map (v.moved ·.1)
  let added := v.new.flatMap fun m => (itemsOf m).filterMap fun i =>
    if i matches .fn {law := true, ..} || known.contains (m.name ++ "." ++ i.name) then none
    else some s!"{original m.name}.{original i.name}"
  differs ++ added

/-- The modules whose `use` lines differ. The same name may then mean another
declaration, or none, though no declaration changed. -/
def importsChanged (old new : List Spec) : List String :=
  old.flatMap fun m => match new.find? (·.name == m.name) with
    | none => []
    | some n =>
      let (us,vs) := ((usesOf m).eraseDups,(usesOf n).eraseDups)
      (us.filter (!vs.contains ·) ++ vs.filter (!us.contains ·)).map fun x => s!"use {x} in {m.name}"

/-- What is given to settle a question about `ms` must not fill `ms` itself:
the answer would be about that one filler. -/
def unfilled (ms extra : List Spec) (why : String) : Err Unit := do
  for m in extra do
    if let some s := m.of then
      if ms.any (·.name == s) then fail m.pos s!"{m.name} fills {s}, which {why}"

/-! ## What an exchange compares -/

/-- A declaration without its body. -/
def typed : Item ν → Item ν
  | .fn d => .fn {d with body := none}
  | i => i

def keysOf (ms : List Spec) : List String := ms.flatMap fun m => (itemsOf m).map fun i => m.name ++ "." ++ i.name

/-- In a state exchange the observable operations belong to Specs with
assumptions. If neither a state nor an operation is open, compare all Specs
so that a closed program cannot silently lose its obligations. -/
def Versions.contracts (v : Versions) : List Spec :=
  let specs := v.old.filter (·.of.isNone)
  let open_ := specs.filter fun m => m.items.any isHole
  if open_.isEmpty then specs else open_

private def Versions.alike (v : Versions) (part : Item Name → Item Name) (k : String) : Bool :=
  match v.before.lookup k,v.after.lookup (v.moved k) with
  | some r,some r' => (part r'.item).same (part (v.other r.item))
  | _,_ => false

/-- An unchanged caller may stop at an operation with its own obligation,
but only when its signature agrees and the signature's dependencies agree.
All other edges, including calls into closed helpers, must be followed. -/
def Versions.supported (v : Versions) (now : List String) : String → Bool :=
  let lawful := keysOf v.contracts
  let fine := fun k => v.same.contains k || now.contains k
  let met := fun k => fine k || lawful.contains k && v.alike typed k &&
    (v.before.lookup k).any fun r => (r.item matches .fn {law := false, ..}) && (typed r.item).uses.all fine
  fun k => v.alike id k && (v.before.lookup k).any (·.item.uses.all met)

def Versions.settled (v : Versions) : List String :=
  retainClosed v.supported ((keysOf (interface v.old)).filter (!v.same.contains ·))

theorem Versions.settled_valid (v : Versions) :
    ∀ k ∈ v.settled, v.supported v.settled k = true :=
  retainClosed_valid v.supported _

/-- Largest set of obligations dispensable by this syntactic rule.
This does not decide semantic equivalence of different implementations. -/
theorem Versions.settled_greatest (v : Versions) {xs : List String}
    (inside : xs ⊆ (keysOf (interface v.old)).filter (!v.same.contains ·))
    (valid : ∀ k ∈ xs, v.supported xs k = true) : xs ⊆ v.settled := by
  refine retainClosed_greatest v.supported ?_ valid _ inside
  intro a b sub k
  simp only [supported, Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true,
    List.all_eq_true, List.contains_iff_mem]
  rintro ⟨same,r,found,deps⟩
  refine ⟨same,r,found,fun x hx => ?_⟩
  rcases deps x hx with fine | ⟨⟨law,alike⟩,d,decl,fn_,types⟩
  · exact .inl (fine.imp_right fun h => sub h)
  · exact .inr ⟨⟨law,alike⟩,d,decl,fn_,fun y hy => (types y hy).imp_right fun h => sub h⟩

/-- A derived operation needs no separate proof exactly when some
mutually supporting set of unchanged definitions contains it. -/
theorem Versions.settled_iff (v : Versions) (k : String) :
    k ∈ v.settled ↔ ∃ xs : List String,
      xs ⊆ (keysOf (interface v.old)).filter (!v.same.contains ·) ∧
      (∀ y ∈ xs, v.supported xs y = true) ∧ k ∈ xs := by
  constructor
  · exact fun h => ⟨v.settled,retainClosed_subset v.supported _,v.settled_valid,h⟩
  · rintro ⟨xs,inside,valid,h⟩
    exact v.settled_greatest inside valid h

#print axioms Versions.settled_iff
#print axioms Versions.settled_valid
#print axioms Versions.settled_greatest
end Surface
