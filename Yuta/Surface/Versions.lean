import Yuta.Surface.Print
import Yuta.Surface.Approval

/-! Two versions of the same modules, side by side. What both versions say in
the same words, about the same things, stays one declaration. The rest of the
second version gets its number after each name, so `put` and `put@2` can be written
in one program. Nothing else is declared with `@`, so no such name is taken. The result is ordinary source, checked like any other. -/
namespace Surface

def itemsOf (m : Module) : List Item := m.items.filter fun | .use .. => false | _ => true

def fills (all : List Module) (m : Module) (i : Item) : Bool :=
  m.of.any fun s => all.any fun k => k.name == s && (itemsOf k).any fun h => h.name == i.name && isHole h

/-- The declarations by their keys, read for what they mean. -/
def meant (all : List Module) : List (String × Resolved) :=
  all.flatMap fun m =>
    let s := Place.at all m
    (itemsOf m).map fun i => (m.name ++ "." ++ i.name,i.resolve s)

/-- The declarations that two versions have in common: they say the same about
declarations in common. A hole is common only if `holes` says that both versions
will be filled by the same thing. -/
partial def common (old new : List Module) (holes : Bool) : List String :=
  let before := meant old
  let start := (new.flatMap fun m => (itemsOf m).filterMap fun i =>
    if (holes || !isHole i) && !fills new m i then some (m.name ++ "." ++ i.name) else none)
  shrink ((meant new).filter fun (k,r) => start.contains k && (before.lookup k).any (·.item.same r.item))
where
  shrink (same : List (String × Resolved)) : List String :=
    let keys := same.map Prod.fst
    let keep := same.filter fun (_,r) => r.item.uses.all keys.contains
    if keep.length == same.length then keys else shrink keep

/-- A name in the second version. -/
def second (x : String) : String := x ++ "@2"
/-- The name without its version. -/
def original (x : String) : String := (x.takeWhile (· != '@')).toString

/-- The interface of a version: what remains when nothing is filled. -/
def interface (ms : List Module) : List Module := ms.filter (·.of.isNone)

structure Versions where
  old : List Module
  /-- The second version without what is common, under its new names. -/
  new : List Module
  /-- The keys of what is common. -/
  same : List String
  /-- Both, read for what they mean. -/
  before : List (String × Resolved)
  after : List (String × Resolved)

/-- The key in the second version. -/
def Versions.moved (v : Versions) (k : String) : String :=
  if v.same.contains k then k else ".".intercalate ((k.splitOn ".").map second)

def Versions.all (v : Versions) : List Module := v.old ++ v.new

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
  let part := fun (ms : List Module) => if holes then interface ms else ms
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
        (usesOf m).map (.use m.pos ∘ module_) ++ own.map fun i => i.called (second i.name)} : Module)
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
def importsChanged (old new : List Module) : List String :=
  old.flatMap fun m => match new.find? (·.name == m.name) with
    | none => []
    | some n =>
      let (us,vs) := ((usesOf m).eraseDups,(usesOf n).eraseDups)
      (us.filter (!vs.contains ·) ++ vs.filter (!us.contains ·)).map fun x => s!"use {x} in {m.name}"

/-- Check modules with every filler in its place, for programs that work with
the contents of several parts at once. Whatever is still open is reported. -/
def allAtOnce (all : List Module) : Err Built := do
  let (w,trials) ← (checkAll (← load all (all.filterMap fun m => m.of.map (·,m.name)) true)).last
  return {world := w, owed := w.holes, trials := trials.map fun t => (all,t)}

/-- What is given to settle a question about `ms` must not fill `ms` itself:
the answer would be about that one filler. -/
def unfilled (ms extra : List Module) (why : String) : Err Unit := do
  for m in extra do
    if let some s := m.of then
      if ms.any (·.name == s) then fail m.pos s!"{m.name} fills {s}, which {why}"

/-! ## What an exchange compares -/

/-- A declaration without its body. -/
def typed : Item ν → Item ν
  | .fn d => .fn {d with body := none}
  | i => i

def keysOf (ms : List Module) : List String := ms.flatMap fun m => (itemsOf m).map fun i => m.name ++ "." ++ i.name

/-- The declarations of the interface that answer alike in both versions as soon
as what the Specs offer does. Such a declaration has the same text in both
versions, and what it speaks of is common, or again such a declaration, or a
function of a Spec of the same type, which has a law of its own. The same words
about anything else say nothing. -/
partial def Versions.settled (v : Versions) : List String :=
  shrink ((keysOf (interface v.old)).filter (!v.same.contains ·))
where
  lawful := keysOf (v.old.filter (·.role == .spec))
  alike (part : Item Name → Item Name) (k : String) : Bool :=
    match v.before.lookup k,v.after.lookup (v.moved k) with
    | some r,some r' => (part r'.item).same (part (v.other r.item))
    | _,_ => false
  shrink (now : List String) : List String :=
    let fine := fun k => v.same.contains k || now.contains k
    let met := fun k => fine k || lawful.contains k && alike typed k &&
      (v.before.lookup k).any fun r => (r.item matches .fn _) && (typed r.item).uses.all fine
    let keep := now.filter fun k => alike id k && (v.before.lookup k).any (·.item.uses.all met)
    if keep.length == now.length then now else shrink keep

end Surface
