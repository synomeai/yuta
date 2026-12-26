import Yuta.Surface.Print
import Yuta.Surface.Approval

/-! Two versions of the same modules, side by side. What both versions say in
the same words, about the same things, stays one declaration. The rest of the
second version gets a prime after each name, so `put` and `put'` can be written
in one program. The result is ordinary source, checked like any other. -/
namespace Surface

private def named (m : Module) : List Item := m.items.filter fun | .use .. => false | _ => true

private def makes (x : String) : Item → Bool
  | .data d => (d.ctors.getD []).any (·.name == x)
  | _ => false

/-- The unique declaration meant here, with its module. -/
def declares (all : List Module) (m : Module) (x : String) : Option String :=
  (Names.resolve (nameScopes all m (visible all m) x)).map fun k => k ++ "." ++ bare k x

/-- The types with a constructor of that name. The expected type chooses one. -/
def builds (all : List Module) (m : Module) (x : String) : List String :=
  ((visible all m).filterMap fun k => all.find? (·.name == k)).flatMap fun k => (named k).filterMap fun i =>
    if makes (bare k.name x) i then some (k.name ++ "." ++ i.name) else none

private def meanings (all : List Module) (m : Module) (x : String) : List String :=
  (declares all m x).toList ++ builds all m x

def fills (all : List Module) (m : Module) (i : Item) : Bool :=
  m.of.any fun s => all.any fun k => k.name == s && (named k).any fun h => h.name == i.name && isHole h

/-- The declarations that two versions have in common. A hole is common only
if `holes` says that both versions will be filled by the same thing. -/
partial def common (old new : List Module) (holes : Bool) : List String :=
  let start := new.flatMap fun m => match old.find? (·.name == m.name) with
    | none => []
    | some n => (named m).filterMap fun i =>
      if (holes || !isHole i) && !fills new m i && (named n).any (·.text == i.text) then some (m.name ++ "." ++ i.name) else none
  shrink start
where
  shrink (same : List String) : List String :=
    let changed := new.flatMap fun m => (named m).filterMap fun i =>
      if same.contains (m.name ++ "." ++ i.name) then none else some i.name
    let keep := new.flatMap fun m => (named m).filterMap fun i =>
      let key := m.name ++ "." ++ i.name
      let ctors := match i with | .data d => (d.ctors.getD []).map (·.name) | _ => []
      let settled := i.refs.all fun x =>
        let a := meanings new m x
        a.all same.contains && (old.find? (·.name == m.name)).any fun n => meanings old n x == a
      if same.contains key && settled && !(i.name::ctors).any changed.contains then some key else none
    if keep.length == same.length then same else shrink keep

def prime (x : String) : String := x ++ "'"

structure Versions where
  old : List Module
  /-- The second version without what is common, under its new names. -/
  new : List Module
  /-- The names that got a prime, with their new names. `Talk.next` is one of them as well. -/
  primed : List (String × String)

def Versions.moved (v : Versions) (x : String) : Bool := (v.primed.lookup x).isSome
def Versions.rename (v : Versions) (x : String) : String := (v.primed.lookup x).getD x

def Versions.all (v : Versions) : List Module := v.old ++ v.new

private def words (ms : List Module) : Err (List String) :=
  return (← ms.mapM fun m => return ((← lex m.name m.text).toList.filter (·.word)).map (·.text)).flatten.eraseDups

/-- Put two versions into one program. Afterwards every name is looked up
again: it has to mean what it meant when the versions were apart. -/
def sideBySide (old new : List Module) (holes : Bool) : Err Versions := do
  -- An ambiguous reference must not be mistaken for an absent reference
  -- when deciding which parts may be shared or renamed.
  for all in [old,new] do
    for m in all do
      for i in named m do settled all m i.pos i.name i.refs
  let same := common old new holes
  let primed := (new.flatMap fun m => (named m).filterMap fun i =>
    if same.contains (m.name ++ "." ++ i.name) then none else some i.name).eraseDups
  let used ← words (old ++ new)
  for x in primed ++ new.map (·.name) do
    if used.contains (prime x) then throw s!"{prime x} is already a name; two versions need it for the new {x}"
  let short := fun x => if primed.contains x then prime x else x
  let long := new.flatMap fun m => (named m).flatMap fun i =>
    if same.contains (m.name ++ "." ++ i.name) then [] else
      let ctors := match i with | .data d => (d.ctors.getD []).map (·.name) | _ => []
      (i.name::ctors).map fun x => (m.name ++ "." ++ x,prime m.name ++ "." ++ short x)
  let primed := primed.map (fun x => (x,prime x)) ++ long
  let change := fun x => (primed.lookup x).getD x
  let module_ := fun x => if new.any (·.name == x) then prime x else x
  let moved := new.map fun m =>
    let items := m.items.filterMap fun i => match i with
      | .use p x => some (.use p (module_ x))
      | i => if same.contains (m.name ++ "." ++ i.name) then none else some (i.map change)
    let shared := (named m).any fun i => same.contains (m.name ++ "." ++ i.name)
    ({m with
      name := prime m.name, of := m.of.map module_, via := m.via.map module_
      items := (if shared then [.use m.pos m.name] else []) ++ items} : Module)
  let v : Versions := ⟨old,moved,primed⟩
  for (m,m') in new.zip moved do
    for i in named m do
      if same.contains (m.name ++ "." ++ i.name) then continue
      for x in i.refs do
        let moved := fun k : String => if same.contains k then k else
          match k.splitOn "." with
          | [a,b] => prime a ++ "." ++ prime b
          | _ => k
        let kept := match declares new m x with
          | some k => declares v.all m' (change x) == some (moved k)
          | none => true
        unless kept && (builds new m x).all fun k => (builds v.all m' (change x)).contains (moved k) do
          fail i.pos s!"{x} would mean something else beside the other version"
  return v

/-- Check modules with every filler in its place, for programs that work with
the contents of several parts at once. Whatever is still open is reported. -/
def allAtOnce (all : List Module) : Err Built := do
  let (w,trials) ← checkAll (← load all (all.filterMap fun m => m.of.map (·,m.name)) true)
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
  made : List (String × DataDecl) := []

private abbrev L := StateT Lifting Err

private def nm (x : String) (ts : List Syn := []) : Syn := .name {} x ts
private def app_ (x : String) (xs : List Syn) : Syn := if xs.isEmpty then nm x else .call {} (nm x) xs
private def arg (x : String) (t : Syn) (u : Option YutaUsage.Mode := none) : Param := .mk {} u x (some t)

private def changedIn (v : Versions) (t : Syn) : Bool := (t.refs []).any v.moved

/-- `once` for a resource. A law with such a parameter is used by laws alone,
so its proof may speak of the state as often as it needs to. -/
private def usageIn (v : Versions) (t : Syn) : Option YutaUsage.Mode :=
  if (t.refs []).any fun x => v.old.any fun m => m.items.any fun
    | .data d => d.name == x && !d.info
    | _ => false then some (.pass .linear) else none

private partial def heads : Syn → String
  | .name _ x ts => x ++ String.join (ts.map heads)
  | .call _ f _ => heads f
  | .tuple _ a b => ((a.ty.map heads).getD "") ++ heads b
  | _ => ""

private partial def fillIn (ps : List (String × Syn)) (t : Syn) : Syn :=
  match t with
  | .name _ x [] => (ps.lookup x).getD t
  | .name p x ts => .name p x (ts.map (fillIn ps))
  | .tuple p (.mk q u x a) b => .tuple p (.mk q u x (a.map (fillIn ps))) (fillIn ps b)
  | t => t

mutual
/-- The relation at type `t`, as a proposition about `x` and `y`. -/
private partial def related (v : Versions) (home : Module) (t x y : Syn) : L Syn := do
  unless changedIn v t do return .same {} x y
  let key := t.text
  if let some (_,d) := (← get).made.find? (·.1 == key) then return app_ d.name [x,y]
  let taken := (← get).made.map (·.2.name)
  let base := "Same" ++ heads t
  let name := if taken.contains base then s!"{base}{taken.length}" else base
  let t' := t.map v.rename .hole
  let start : DataDecl := {pos := home.pos, name, info := true, indices := [arg "a" t,arg "b" t'], ctors := none}
  modify fun s => {s with made := s.made ++ [(key,start)]}
  let ctors ← match t with
    | .tuple _ (.mk _ _ "" (some a)) b => do
      let c ← lifted v home name [("x0",a),("x1",b)] fun xs => match xs with
        | [x,y] => .tuple {} (.mk {} none "" (some x)) y
        | _ => default
      pure (some [{c with name := "Both"}])
    | .name p x ts => do
      let some (d : DataDecl) := (v.old.flatMap fun m => m.items).findSome? fun
          | .data d => if d.name == x then some d else none
          | _ => none
        | fail p s!"unknown type {x}"
      unless d.indices.isEmpty do fail p s!"{x} has indices, and a state with indices cannot be exchanged yet"
      match d.ctors with
      | none => pure none
      | some cs => do
        let there := v.new.any fun m => m.items.any fun
          | .data e => e.name == prime x && (Item.data e).text == ((Item.data d).map v.rename).text
          | _ => false
        unless there || !v.moved x do fail p s!"the versions have different types {x}"
        some <$> cs.mapM fun c => do
          let fields := c.fields.zipIdx.map fun (f,i) => (s!"x{i}",fillIn (d.tparams.zip ts) (f.ty.getD default))
          let made ← lifted v home name fields (app_ c.name)
          return {made with name := c.name}
    | _ => fail home.pos s!"values of type {key} cannot be exchanged: only first-order types over a hidden type can be related"
  modify fun s => {s with made := s.made.map fun (k,d) => if k == key then (k,{d with ctors}) else (k,d)}
  return app_ name [x,y]

/-- One constructor on both sides, with related fields. -/
private partial def lifted (v : Versions) (home : Module) (name : String) (fields : List (String × Syn))
    (make : List Syn → Syn) : L Ctor := do
  let mut ps := []
  let mut proofs := []
  let mut right := []
  for (x,t) in fields do
    ps := ps ++ [arg x t (some .index)]
    if changedIn v t then
      let y := x ++ "_new"
      ps := ps ++ [arg y (t.map v.rename .hole) (some .index)]
      proofs := proofs ++ [arg "" (← related v home t (nm x) (nm y))]
      right := right ++ [nm y]
    else right := right ++ [nm x]
  let left := fields.map fun (x,_) => nm x
  let result := some (app_ name [make left,make right])
  return {pos := home.pos, name := "", fields := ps ++ proofs, result}
end

/-- What has to be given to exchange the fillers of the holes in `v.old` for
those in `v.new` while a state is alive. -/
def Versions.exchange (v : Versions) : Err Module := do
  let specs := v.old.filter fun m => m.role == .spec && m.items.any fun i => isHole i && v.moved i.name
  let some home := specs.head? | throw "nothing here is filled differently"
  let mut st : Lifting := {}
  let mut moves : List Item := []
  let mut laws : List Item := []
  for m in specs do
    let some n := v.new.find? (·.name == prime m.name) | fail m.pos s!"the new version has no Spec {m.name}"
    for i in m.items do
      unless isHole i do continue
      let there := n.items.find? (·.name == prime i.name)
      match i with
      | .data d =>
        unless d.tparams.isEmpty && d.indices.isEmpty do
          fail d.pos s!"{d.name} has parameters, and such a state cannot be exchanged yet"
        unless there.any (·.text == (i.map v.rename).text) do fail d.pos s!"the new version has no type {d.name} declared in the same way"
        let (same,s) ← (related v m (nm d.name) (nm "s") (app_ s!"move{d.name}" [nm "s"])).run st
        st := s
        moves := moves ++ [
          .fn {pos := d.pos, name := s!"move{d.name}", law := false, params := [arg "s" (nm d.name)], out := some (nm (prime d.name)), body := none},
          .fn {pos := d.pos, name := s!"moved{d.name}", law := true, params := [arg "s" (nm d.name) (usageIn v (nm d.name))], out := some same, body := none}]
      | .fn d =>
        if d.law then continue
        unless there.any (·.text == (i.map v.rename).text) do fail d.pos s!"the new version has no {d.name} with the same type"
        let some out := d.out | fail d.pos s!"write the result type of {d.name}"
        let mut ps := []
        let mut right := []
        for a in d.params do
          let some t := a.ty | fail a.pos s!"the type of {a.name} is missing"
          ps := ps ++ [arg a.name t (usageIn v t)]
          if changedIn v t then
            let y := a.name ++ "_new"
            let (same,s) ← (related v m t (nm a.name) (nm y)).run st
            st := s
            ps := ps ++ [arg y (t.map v.rename .hole) (usageIn v t),arg (a.name ++ "_same") same]
            right := right ++ [nm y]
          else right := right ++ [nm a.name]
        let (same,s) ← (related v m out (app_ d.name (d.params.map (nm ·.name))) (app_ (prime d.name) right)).run st
        st := s
        laws := laws ++ [.fn {pos := d.pos, name := d.name ++ "_same", law := true, tparams := d.tparams, params := ps, out := some same, body := none}]
      | .use .. => pure ()
  let uses := specs.flatMap fun m => [Item.use m.pos m.name,.use m.pos (prime m.name)]
  let relations := st.made.map fun (_,d) => Item.data d
  return {pos := home.pos, role := .spec, name := "Exchange", items := uses ++ relations ++ moves ++ laws}

/-- The interface of a version: what remains when nothing is filled. -/
def interface (ms : List Module) : List Module := ms.filter (·.of.isNone)

end Surface
