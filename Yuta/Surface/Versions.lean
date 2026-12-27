import Yuta.Surface.Print
import Yuta.Surface.Approval

/-! Two versions of the same modules, side by side. What both versions say in
the same words, about the same things, stays one declaration. The rest of the
second version gets its number after each name, so `put` and `put@2` can be written
in one program. Nothing else is declared with `@`, so no such name is taken. The result is ordinary source, checked like any other. -/
namespace Surface

private def named (m : Module) : List Item := m.items.filter fun | .use .. => false | _ => true

def fills (all : List Module) (m : Module) (i : Item) : Bool :=
  m.of.any fun s => all.any fun k => k.name == s && (named k).any fun h => h.name == i.name && isHole h

/-- The declarations by their keys, read for what they mean. -/
def meant (all : List Module) : List (String × Resolved) :=
  all.flatMap fun m =>
    let s := Place.at all m
    (named m).map fun i => (m.name ++ "." ++ i.name,i.resolve s)

/-- The declarations that two versions have in common: they say the same about
declarations in common. A hole is common only if `holes` says that both versions
will be filled by the same thing. -/
partial def common (old new : List Module) (holes : Bool) : List String :=
  let before := meant old
  let start := (new.flatMap fun m => (named m).filterMap fun i =>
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
      for i in named m do settled all m i.pos i.name (i.resolve (.at all m)).item.names
  let v : Versions := ⟨old,[],common old new holes,meant old,[]⟩
  let module_ := fun x => if new.any (·.name == x) then second x else x
  let outline := new.map fun m =>
    let (shared,own) := (named m).partition fun i => v.same.contains (m.name ++ "." ++ i.name)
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
  let added := v.new.flatMap fun m => (named m).filterMap fun i =>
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

/-! ## Exchange of a running state

The new part may take over a state of the old one when a relation between
their states is kept by every operation and seen by none (`Sim` of UK-H16).
Written as a Spec, that is one hole for the relation, one for the function that
carries a state over, and one law for each operation of the interface: related
arguments give related results. An equal type is related by equality, a hidden
type by its hole, and any other type constructor by constructor. -/

private structure Lifting where
  made : List (Syn Name × DataDecl Name) := []
  /-- The names of all variables of the new Spec, which are numbered together. -/
  shown : Array String := #[]

private abbrev L := StateT Lifting Err

private def intro_ (x : String) : L Name :=
  modifyGet fun s => (.bound s.shown.size,{s with shown := s.shown.push x})
private def adopt (r : Resolved) : L (Item Name) :=
  modifyGet fun s => (r.item.shift s.shown.size,{s with shown := s.shown ++ r.shown})

private def var (x : Name) : Syn Name := .name {} x []
private def app_ (f : Name) (xs : List (Syn Name)) : Syn Name := if xs.isEmpty then var f else .call {} (var f) xs
private def arg (x : Name) (t : Syn Name) (u : Option YutaUsage.Mode := none) : Param Name := .mk {} u x (some t)
private def known (k : String) : Name := .decl [k] (lastName k)
/-- A declaration of the new Spec. -/
private def here (x : String) : Name := known ("Exchange." ++ x)

private def changedIn (v : Versions) (t : Syn Name) : Bool := t.names.any fun x => x.uses.any (!v.same.contains ·)

/-- `once` for a resource. A law with such a parameter is used by laws alone,
so its proof may speak of the state as often as it needs to. -/
private def usageIn (v : Versions) (t : Syn Name) : Option YutaUsage.Mode :=
  if t.names.any fun x => x.uses.any fun k => v.old.any fun m => m.items.any fun
    | .data d => m.name ++ "." ++ d.name == k && !d.info
    | _ => false then some (.pass .linear) else none

private def shownBy (shown : Array String) : Name → String
  | .bound i => shown[i]?.getD ""
  | .decl _ x | .ctor _ x => x

private partial def heads : Syn Name → String
  | .name _ x ts => shownBy #[] x ++ String.join (ts.map heads)
  | .call _ f _ => heads f
  | .tuple _ a b => ((a.ty.map heads).getD "") ++ heads b
  | _ => ""

mutual
/-- The relation at type `t`, as a proposition about `x` and `y`. -/
private partial def related (v : Versions) (p : Pos) (t x y : Syn Name) : L (Syn Name) := do
  unless changedIn v t do return .same {} x y
  if let some (_,d) := (← get).made.find? (·.1 == t) then return app_ (here d.name) [x,y]
  let taken := (← get).made.map (·.2.name)
  let base := "Same" ++ heads t
  let name := if taken.contains base then s!"{base}{taken.length}" else base
  let start : DataDecl Name := {
    pos := p, name, info := true, ctors := none
    indices := [arg (← intro_ "a") t,arg (← intro_ "b") (t.keys v.moved)]}
  modify fun s => {s with made := s.made ++ [(t,start)]}
  let ctors ← match t with
    | .tuple _ a b => do
      let none_ ← intro_ ""
      let c ← lifted v p name [a,.mk {} none (← intro_ "") (some b)] fun _ xs => match xs with
        | [x,y] => .tuple {} (.mk {} none none_ (some x)) y
        | _ => default
      pure (some [{c with name := "Both"}])
    | .name _ (.decl [k] x) ts => do
      let some r := v.before.lookup k | fail p s!"unknown type {x}"
      let i ← adopt r
      let .data d := i | fail p s!"unknown type {x}"
      unless d.indices.isEmpty do fail p s!"{x} has indices, and a state with indices cannot be exchanged yet"
      if d.ctors.isNone then pure none else do
        unless v.same.contains k || (v.after.lookup (v.moved k)).any (·.item.same (v.other r.item)) do
          fail p s!"the versions have different types {x}"
        let σ := d.tparams.zip ts
        some <$> (d.ctors.getD []).mapM fun c => do
          let fields := c.fields.map fun | .mk q u x t => Param.mk q u x (t.map (·.subst σ))
          let made ← lifted v p name fields fun later => app_ (.ctor [let k := if later then v.moved k else k; (k,k)] c.name)
          return {made with name := c.name}
    | _ =>
      let shown := (← get).shown
      let text := (Id.run (t.walk (m := Id) (shownBy shown) (fun p x ts => .name p (shownBy shown x) ts) (shownBy shown)) : Syn).text
      fail p s!"whether the versions agree here cannot be checked: a relation between values of type {text} cannot be made yet, as for all functions over a hidden type"
  modify fun s => {s with made := s.made.map fun (k,d) => if k == t then (k,{d with ctors}) else (k,d)}
  return app_ (here name) [x,y]

/-- One constructor on both sides, with related fields. -/
private partial def lifted (v : Versions) (p : Pos) (name : String) (fields : List (Param Name))
    (make : Bool → List (Syn Name) → Syn Name) : L (Ctor Name) := do
  let (ps,left,right) ← pairs v p (fields.zipIdx.map fun (f,i) => (s!"x{i}",some YutaUsage.Mode.index,f))
  let proofs ← (ps.filterMap Prod.snd).mapM fun (_,t) => return arg (← intro_ "") t
  let result := some (app_ (here name) [make false left,make true right])
  return {pos := p, name := "", fields := ps.flatMap Prod.fst ++ proofs, result}

/-- Two values for each parameter whose type changed, and that they are related. -/
private partial def pairs (v : Versions) (p : Pos) (ps : List (String × Option YutaUsage.Mode × Param Name)) :
    L (List (List (Param Name) × Option (String × Syn Name)) × List (Syn Name) × List (Syn Name)) := do
  let mut (out,left,right) := ([],[],[])
  for (x,u,a) in ps do
    let x := if x == "" then "x" else x
    let some t := a.ty | fail a.pos s!"the type of {x} is missing"
    let l ← intro_ x
    let t₁ := t.subst left
    left := left ++ [(a.name,var l)]
    if changedIn v t then
      let r ← intro_ (x ++ "_new")
      let new := arg r ((t.keys v.moved).subst right) u
      right := right ++ [(a.name,var r)]
      out := out ++ [([arg l t₁ u,new],some (x ++ "_same",← related v p t₁ (var l) (var r)))]
    else
      right := right ++ [(a.name,var l)]
      out := out ++ [([arg l t₁ u],none)]
  return (out,left.map Prod.snd,right.map Prod.snd)
end

private def typed : Item ν → Item ν
  | .fn d => .fn {d with body := none}
  | i => i

private def keysOf (ms : List Module) : List String := ms.flatMap fun m => (named m).map fun i => m.name ++ "." ++ i.name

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

/-- The functions of Libraries that may answer otherwise in the new version. A
Library is a program over the Specs. If it is another program now, an exchange
says nothing about its answers, and that has to be said. -/
def Versions.uncompared (v : Versions) : List String :=
  let settled := v.settled
  (keysOf (v.old.filter (·.role == .library))).filter fun k => !v.same.contains k && !settled.contains k &&
    (v.after.lookup (v.moved k)).isSome && (v.before.lookup k).any fun r => r.item matches .fn {law := false, ..}

/-- What has to be given to exchange the fillers of the holes in `v.old` for
those in `v.new` while a state is alive. -/
def Versions.exchange (v : Versions) : Err Module := do
  let settled := v.settled
  -- What a Spec offers: its holes, and each function that could answer
  -- otherwise in the new version, whether or not the Spec wrote its body.
  let open_ := fun (m : Module) => (named m).filter fun i =>
    let key := m.name ++ "." ++ i.name
    !v.same.contains key && (isHole i || (i matches .fn {law := false, ..}) && !settled.contains key)
  let specs := v.old.filter fun m => m.role == .spec && !(open_ m).isEmpty
  let some home := specs.head? | throw "nothing here is filled differently"
  let go : L (List (Item Name) × List (Item Name)) := do
    let mut moves : List (Item Name) := []
    let mut laws : List (Item Name) := []
    for m in specs do
      unless v.new.any (·.name == second m.name) do fail m.pos s!"the new version has no Spec {m.name}"
      for i in open_ m do
        let key := m.name ++ "." ++ i.name
        let some r := v.before.lookup key | continue
        let alike := (v.after.lookup (v.moved key)).any fun r' => (typed r'.item).same (typed (v.other r.item))
        match ← adopt r with
        | .data d =>
          unless d.tparams.isEmpty && d.indices.isEmpty do
            fail d.pos s!"{d.name} has parameters, and such a state cannot be exchanged yet"
          unless alike do fail d.pos s!"the new version has no type {d.name} declared in the same way"
          let t := var (known key)
          let a ← intro_ "s"
          let b ← intro_ "s"
          let same ← related v d.pos t (var b) (app_ (here s!"move{d.name}") [var b])
          moves := moves ++ [
            .fn {pos := d.pos, name := s!"move{d.name}", law := false, params := [arg a t], out := some (t.keys v.moved), body := none},
            .fn {pos := d.pos, name := s!"moved{d.name}", law := true, params := [arg b t (usageIn v t)], out := some same, body := none}]
        | .fn d =>
          if d.law then continue
          unless alike do fail d.pos s!"the new version has no {d.name} with the same type"
          let some out := d.out | fail d.pos s!"write the result type of {d.name}"
          let shown := (← get).shown
          let (ps,left,right) ← pairs v d.pos (d.params.map fun a => (shownBy shown a.name,(a.ty.map (usageIn v)).getD none,a))
          let ps ← ps.mapM fun (xs,same) => return xs ++ (← same.toList.mapM fun (x,t) => return arg (← intro_ x) t)
          let f := known key
          let taken := laws.map (·.name)
          let named_ := fun x => if taken.contains (x ++ "_same") then s!"{x}_{m.name}_same" else x ++ "_same"
          let result ← related v d.pos (out.subst ((d.params.map Param.name).zip left)) (app_ f left) (app_ (f.keys v.moved) right)
          laws := laws ++ [.fn {pos := d.pos, name := named_ d.name, law := true, tparams := d.tparams, params := ps.flatten, out := some result, body := none}]
        | .use .. => pure ()
    return (moves,laws)
  let ((moves,laws),st) ← go.run {}
  let items := st.made.map (fun (_,d) => Item.data d) ++ moves ++ laws
  let spec : Module := {pos := home.pos, role := .spec, name := "Exchange", items := specs.flatMap fun m => [Item.use m.pos m.name,.use m.pos (second m.name)]}
  let blank := fun (i : Item Name) => (Id.run (i.walk (m := Id) (fun _ => "") (fun p _ ts => .name p "" ts) (fun _ => "")) : Item)
  let s := Place.at (v.all ++ [spec]) {spec with items := spec.items ++ items.map blank}
  let s := {s with all := v.all ++ [s.home]}
  return {spec with items := spec.items ++ items.map fun i => (Resolved.apart ⟨i,st.shown⟩).write s}

end Surface
