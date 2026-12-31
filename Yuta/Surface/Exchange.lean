import Yuta.Surface.Versions
import Yuta.Surface.Dependencies
import Yuta.Surface.Choose

/-! ## Exchange of a running state

The new part may take over a state of the old one when a relation between
their states is kept by everything that a program can use. There is one rule
for what that means, by the form of the type `A` of `c`, for `c` in the old
version and `c@2` in the new one:

* a type that is the same in both versions: they are equal,
* a hidden type: the relation that is chosen for it, a hole,
* a type parameter: any relation at all,
* a function: related arguments give related results,
* a pair or a type with constructors: the same constructor, with related fields,
* an equation: always, since it has one proof.

So a start is an operation without arguments, and nothing is said of a law: no
program has a value from one. What is left is about the move alone. It takes a
state to a related one, if all holds that the Specs of its own version say of
states, and related states are such states, each in its version. -/
namespace Surface

/-- Any relation between `T` and `U`, as two functions from one type: `z`
relates `p(z)` and `q(z)`. -/
private structure Span where
  pairs : Name
  left : Name
  right : Name

/-- A variable of a declaration of the old version, with what stands for it on
the two sides. -/
private structure Two where
  name : Name
  /-- Its type, or `none` for a type parameter. -/
  ty : Option (Syn Name)
  left : Syn Name
  right : Syn Name
  span : Option Span := none

private structure Making where
  home : String
  /-- The relations so far, by the types that they are for. -/
  made : List ((String × List (Syn Name) × List Bool) × DataDecl Name) := []
  moves : List (String × String) := []
  /-- The names of all variables of the new Spec, which are numbered together. -/
  shown : Array String := #[]

private abbrev L := StateT Making Err

private def intro_ (x : String) : L Name :=
  modifyGet fun s => (.bound s.shown.size,{s with shown := s.shown.push x})
private def adopt (r : Resolved) : L (Item Name) :=
  modifyGet fun s => (r.item.shift s.shown.size,{s with shown := s.shown ++ r.shown})

private def var (x : Name) (ts : List (Syn Name) := []) : Syn Name := .name {} x ts
private def app (f : Syn Name) (xs : List (Syn Name)) : Syn Name := if xs.isEmpty then f else .call {} f xs
private def arg (x : Name) (t : Syn Name) (u : Option YutaUsage.Mode := none) : Param Name := .mk {} u x (some t)
private def known (k : String) : Name := .decl [k] (lastName k)
/-- A declaration of the new Spec. -/
private def here (x : String) : L Name := return known ((← get).home ++ "." ++ x)
/-- `x`, or `x2` and so on: the first that `used` does not have. -/
private def unused (used : List String) (x : String) (tail := "") : String :=
  ((x ++ tail)::(List.range used.length).map fun i => s!"{x}{i+2}{tail}").find? (!used.contains ·) |>.getD x

/-- `once` for a resource. A law with such a parameter is used by laws alone,
so its proof may speak of the state as often as it needs to. -/
private def usageIn (v : Versions) (t : Syn Name) : Option YutaUsage.Mode :=
  if t matches .arrow .. then none else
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

/-- A type of the old version on its own side and in the new version. -/
private def onLeft (e : List Two) (t : Syn Name) : Syn Name := t.subst (e.map fun b => (b.name,b.left))
private def onRight (v : Versions) (e : List Two) (t : Syn Name) : Syn Name := (t.keys v.moved).subst (e.map fun b => (b.name,b.right))

/-- The family of a type, with its type arguments and its indices. -/
private def family? : Syn Name → Option (String × List (Syn Name) × List (Syn Name))
  | .name _ (.decl [k] _) ts => some (k,ts,[])
  | .call _ (.name _ (.decl [k] _) ts) xs => some (k,ts,xs)
  | _ => none

/-- The number of a variable, from the first one on. What is numbered with it is
the same where only the names of variables differ. -/
private def nth : Name → StateM (List Name) Name
  | .bound i => modifyGet fun xs => match xs.idxOf? (.bound i) with
    | some n => (.bound n,xs)
    | none => (.bound xs.length,xs ++ [.bound i])
  | x => return x
private def numbered (ts : List (Syn Name)) : List (Syn Name) :=
  ((ts.mapM fun (t : Syn Name) => t.walk nth (fun p x ts => return .name p (← nth x) ts) nth).run []).1

/-! ### What the types of a version are for -/

/-- The declarations of one version that others may use. -/
private def offered (v : Versions) (new : Bool) : List (String × Item Name) :=
  let open_ := fun (ms : List Spec) => (ms.filter fun m => m.of.isNone).map (·.name)
  let own := fun ms (k : String) => ms.contains ((k.splitOn ".").headD "")
  let rs := if new then v.after.filter fun (k,_) => own (open_ v.new) k || v.same.contains k && own (open_ v.old) k
    else v.before.filter fun (k,_) => own (open_ v.old) k
  rs.map fun (k,r) => (k,r.item)

/-- The hidden types whose values a program can have: those in the type of a
function, where they are there when it runs, or in a field of such a type. The
others are only spoken of by laws, such as `Holds(s: State, m: Model)`. -/
private partial def carried (all : List (String × Item Name)) : List String :=
  let there := fun (ps : List (Param Name)) => (ps.filter fun a => a.usage.all (·.live)).filterMap Param.ty
  let keys := fun (ts : List (Syn Name)) => ts.flatMap fun t => t.names.flatMap Name.uses
  let rec go (seen : List String) : List String → List String
    | [] => seen
    | k::ks => if seen.contains k then go seen ks else match all.lookup k with
      | some (.data d) => go (k::seen) (keys ((d.ctors.getD []).flatMap fun c => there c.fields) ++ ks)
      | _ => go seen ks
  go [] (all.flatMap fun | (_,.fn d) => if d.law then [] else keys (there d.params ++ d.out.toList) | _ => [])

/-- The states of a version, and what its Specs leave open to say of them. A
hidden type without indices says nothing of another one. -/
private def sorted (v : Versions) (new : Bool) : List String × List String :=
  let all := offered v new
  let live := carried all
  let holes := all.filterMap fun | (k,.data d) => if d.ctors.isNone then some (k,d.indices.isEmpty || live.contains k) else none | _ => none
  ((holes.filter (·.2)).map (·.1),(holes.filter (!·.2)).map (·.1))

/-! ### The rule -/

private def spanOf (e : List Two) (t : Syn Name) : Option Span :=
  (e.find? fun b => var b.name == t).bind (·.span)

/-- Interleave each pair of arguments with the evidence that relates them. -/
private def flat (gs : List (List (Param Name) × Option (String × Syn Name))) (named := true) : L (List (Param Name)) :=
  gs.flatMapM fun (xs,same) => return xs ++ (← same.toList.mapM fun (x,t) => return arg (← intro_ (if named then x else "")) t)

/-- The declaration of a type in the old version, if the new version has all of
it. It may have more constructors. With numbers it may not: they would count
something else then. -/
private def grown (v : Versions) (p : Pos) (k : String) : Err Resolved := do
  let some r := v.before.lookup k | fail p s!"unknown type {lastName k}"
  let other := v.other r.item
  let differs {α : Type} (why : String) : Err α := fail p s!"the versions have different types {lastName k}{why}"
  let some new := v.after.lookup (v.moved k) | differs ""
  let .data d := other | differs ""
  let .data n := new.item | differs ""
  unless v.same.contains k || (Item.data {d with ctors := none}).same (.data {n with ctors := none}) do differs ""
  let only := fun (d : DataDecl Name) c =>
    ((Item.data {d with name := "", ctors := some [c]}).walk nth (fun p x ts => return .name p (← nth x) ts) nth |>.run []).1
  match d.ctors,n.ctors with
  | none,none => pure ()
  | some cs,some ns =>
    if let some c := cs.find? (fun c => !ns.any fun c' => (only d c).same (only n c')) then differs s!": {c.name} is not the same, and what the old version has may not go"
    if (cs ++ ns).any fun c => c.adds.isSome || isNumeral c.name then
      fail p s!"{lastName k} has numbers, so all that it is made of has to be the same in both versions"
  | _,_ => differs ""
  return r

mutual
/-- That `x : t` and `y`, of the type `t` in the new version, are related.
`none` if they always are. `quiet` are the types that only laws speak of. -/
private partial def related (v : Versions) (quiet : List String) (p : Pos) (e : List Two) (t x y : Syn Name) : L (Option (Syn Name)) := do
  if onLeft e t == onRight v e t then return some (.same {} x y)
  match t with
  | .same .. => return none
  | .arrow _ _ ps b =>
    let shown := (← get).shown
    let (gs,e) ← pairs v quiet e (ps.map fun a => (shownBy shown a.name,some .index,a))
    let mine := e.drop (e.length - ps.length)
    let some r ← related v quiet p e b (app x (mine.map (·.left))) (app y (mine.map (·.right))) | return none
    let ps ← flat gs false
    return some (.arrow {} false ps r)
  | .tuple .. => some <$> named_ v quiet p e "" [t] [] x y
  | _ =>
    if let some g := spanOf e t then
      let z ← intro_ "z"
      let none_ := intro_ ""
      return some (.tuple {} (arg z (var g.pairs)) (.tuple {} (arg (← none_) (.same {} (app (var g.left) [var z]) x)) (.same {} (app (var g.right) [var z]) y)))
    let some (k,ts,is) := family? t | do
      let shown := (← get).shown
      let text := (Id.run (t.walk (m := Id) (shownBy shown) (fun p x ts => .name p (shownBy shown x) ts) (shownBy shown)) : Syn).text
      fail p s!"whether the versions agree here cannot be checked: nothing says what relates values of type {text}"
    if quiet.contains k then return none
    some <$> named_ v quiet p e k ts is x y

/-- The relation for a family at type arguments, or for one type of pairs, as a
type with constructors of its own. The variables of these types and the indices
are given to it for both sides. -/
private partial def named_ (v : Versions) (quiet : List String) (p : Pos) (e : List Two) (k : String) (ts is : List (Syn Name)) (x y : Syn Name) : L (Syn Name) := do
  let free := e.filter fun b => ts.any (·.names.contains b.name)
  let key := (k,numbered ts,free.map fun b => b.span.isSome || b.left == b.right)
  let targs := fun (e : List Two) => e.flatMap fun b => b.span.elim [] fun g => [b.left,b.right,var g.pairs]
  let lead := fun (e : List Two) => e.flatMap fun b => match b.span with
    | some g => [var g.left,var g.right]
    | none => if b.left == b.right then [b.left] else [b.left,b.right]
  let use := fun (name : String) => return app (var (← here name) (targs free)) (lead free ++ is.flatMap (fun i => [onLeft e i,onRight v e i]) ++ [x,y])
  if let some (_,d) := (← get).made.find? (·.1 == key) then return ← use d.name
  let name := unused ((← get).made.map (·.2.name)) ("Same" ++ String.join (ts.foldl (fun xs t => xs ++ [heads t]) (if k == "" then [] else [lastName k])))
  -- The type parameters are those of the declaration, the rest is said again for each constructor.
  let types ← free.filterMapM fun b => b.span.mapM fun _ => do
    let shown := (← get).shown
    let x := match b.name with | .bound i => shown[i]?.getD "T" | _ => "T"
    return (b.name,← intro_ x,← intro_ (x ++ "_new"),← intro_ (x ++ "_both"))
  let again : L (List (Param Name) × List Two) := do
    let mut (ps,out) := ([],[])
    for b in free do
      match types.find? (·.1 == b.name),b.ty with
      | some (_,t,u,z),_ =>
        let (qs,g) ← spanned t u z
        ps := ps ++ qs
        out := out ++ [{b with left := var t,right := var u,span := some g}]
      | none,some ty =>
        let x ← intro_ "i"
        let l := arg x (onLeft out ty) (some .index)
        if b.left == b.right then ps := ps ++ [l]; out := out ++ [{b with left := var x,right := var x}] else
          let y ← intro_ "i_new"
          ps := ps ++ [l,arg y (onRight v out ty) (some .index)]; out := out ++ [{b with left := var x,right := var y}]
      | none,none => pure ()
    return (ps,out)
  let bare := fun (ps : List (Param Name)) => ps.map fun a => Param.mk a.pos none a.name a.ty
  let (ps,e₀) ← again
  let (x,y) := (← intro_ "a",← intro_ "b")
  let start := fun ps e t =>
    ({pos := p, name, info := true, tparams := types.flatMap fun (_,t,u,z) => [t,u,z]
      indices := bare ps ++ [arg x (onLeft e t),arg y (onRight v e t)], ctors := none} : DataDecl Name)
  let add := fun d => modify fun s => {s with made := s.made ++ [(key,d)]}
  let finish := fun cs => modify fun s => {s with made := s.made.map fun (j,d) => if j == key then (j,{d with ctors := cs}) else (j,d)}
  -- One constructor on both sides, with related fields.
  let lifted := fun (c : String) (fields : List (Param Name)) (result : List Two → List (Syn Name)) (make : Bool → List (Syn Name) → Syn Name) => do
    let (ps,e) ← again
    let (gs,e') ← pairs v quiet e (fields.zipIdx.map fun (f,i) => (s!"x{i}",some YutaUsage.Mode.index,f))
    let mine := e'.drop e.length
    let proofs ← (gs.filterMap Prod.snd).mapM fun (_,t) => return arg (← intro_ "") t
    let ends := result e' ++ [make false (mine.map (·.left)),make true (mine.map (·.right))]
    return ({pos := p, name := c, fields := ps ++ gs.flatMap Prod.fst ++ proofs
             result := some (app (var (← here name) (targs e)) (lead e ++ ends))} : Ctor Name)
  if k == "" then
    let [t@(.tuple _ a b)] := ts | fail p "not a pair"
    add (start ps e₀ t)
    let first ← intro_ ""
    let c ← lifted "Both" [a,.mk {} none (← intro_ "") (some b)] (fun _ => []) fun _ xs => match xs with
      | [x,y] => .tuple {} (arg first x) y
      | _ => default
    finish (some [c])
  else
    let .data d ← adopt (← grown v p k) | fail p s!"{lastName k} is not a type"
    let σ := d.tparams.zip ts
    let mut (qs,e,ix) := ([],e₀,[])
    for a in d.indices do
      let some t := a.ty.map (·.subst σ) | fail a.pos "the type of an index is missing"
      let shown := (← get).shown
      let x := if shownBy shown a.name == "" then "i" else shownBy shown a.name
      let (l,r) := (← intro_ x,← intro_ (x ++ "_new"))
      qs := qs ++ [arg l (onLeft e t),arg r (onRight v e t)]
      e := e ++ [{name := a.name, ty := some t, left := var l, right := var r}]
      ix := ix ++ [var a.name]
    let t := app (var (known k) ts) ix
    add (start (ps ++ qs) e t)
    if let some cs := d.ctors then
      finish <| some (← cs.mapM fun c => do
        let fields := c.fields.map fun | .mk q u x t => Param.mk q u x (t.map (·.subst σ))
        let ends := ((c.result.bind family?).map (·.2.2)).getD []
        unless ends.length == d.indices.length do fail c.pos s!"write the result type of {c.name}"
        lifted c.name fields (fun e => ends.flatMap fun i => [onLeft e (i.subst σ),onRight v e (i.subst σ)])
          fun later => app (var (.ctor [let j := if later then v.moved k else k; (j,j)] c.name)))
  use name

/-- The two functions that stand for a relation between `t` and `u`. -/
private partial def spanned (t u z : Name) : L (List (Param Name) × Span) := do
  let (p,q) := (← intro_ "p",← intro_ "q")
  let to := fun x => return Syn.arrow {} false [arg (← intro_ "") (var z)] (var x)
  return ([arg p (← to t),arg q (← to u)],⟨z,p,q⟩)

/-- Values for the parameters `ps` on both sides: one where the type is the
same, two related ones otherwise. -/
private partial def pairs (v : Versions) (quiet : List String) (e : List Two) (ps : List (String × Option YutaUsage.Mode × Param Name)) :
    L (List (List (Param Name) × Option (String × Syn Name)) × List Two) := do
  let mut (out,e) := ([],e)
  for (x,u,a) in ps do
    let x := if x == "" then "x" else x
    let some t := a.ty | fail a.pos s!"the type of {x} is missing"
    let l ← intro_ x
    let two := fun (l r : Syn Name) => ({name := a.name, ty := some t, left := l, right := r} : Two)
    if onLeft e t == onRight v e t then
      out := out ++ [([arg l (onLeft e t) u],none)]
      e := e ++ [two (var l) (var l)]
    else if let some g := spanOf e t then
      out := out ++ [([arg l (var g.pairs) u],none)]
      e := e ++ [two (app (var g.left) [var l]) (app (var g.right) [var l])]
    else
      let r ← intro_ (x ++ "_new")
      let same ← related v quiet a.pos e t (var l) (var r)
      out := out ++ [([arg l (onLeft e t) u,arg r (onRight v e t) u],same.map (x ++ "_same",·))]
      e := e ++ [two (var l) (var r)]
  return (out,e)
end

/-! ### The states -/

/-- What a version says of `x : key(is)` with a relation that its Specs leave
open: the other places, for which there is something, and the relation. Nothing
if it speaks of two states at once: then no state is left out for it. -/
private def about (states : List String) (d : DataDecl Name) (rel key : String) (is : List (Syn Name)) (x : Syn Name) : L (Option (List (Param Name) × Syn Name)) := do
  let at_ := d.indices.filterMap fun a => (a.ty.bind family?).bind fun (k,_,xs) => if states.contains k then some (a.name,k,xs) else none
  let some (self,k,xs) := at_.getLast? | return none
  unless k == key && xs.length == is.length && at_.dropLast.all fun (y,_,_) => xs.contains (var y) do return none
  let vars := xs.filterMap fun | .name _ x@(.bound _) [] => some x | _ => none
  unless vars.length == xs.length && vars.eraseDups.length == vars.length do return none
  let mut (σ,others,ys) := ((self,x)::vars.zip is,[],[])
  for a in d.indices do
    let some ty := a.ty | fail a.pos "the type is missing"
    if let some y := σ.lookup a.name then ys := ys ++ [y] else
      let n ← intro_ "m"
      others := others ++ [arg n (ty.subst σ)]
      σ := σ ++ [(a.name,var n)]; ys := ys ++ [var n]
  return some (others,app (var (known rel)) ys)

/-- All that one version says of `x` in this way, by name. -/
private def said (v : Versions) (new : Bool) (key : String) (is : List (Syn Name)) (x : Syn Name) : L (List (String × List (Param Name) × Syn Name)) := do
  let (states,quiet) := sorted v new
  let mut out := []
  for rel in quiet do
    let some r := (if new then v.after else v.before).lookup rel | continue
    let .data d ← adopt r | continue
    if let some (others,holds) ← about states d rel key is x then out := out ++ [(original d.name,others,holds)]
  return out

/-- Follow resolved declaration keys, not module imports. Laws carry
no runtime value and therefore do not introduce observable types. -/
def Versions.runtimeKeys (v : Versions) : List String :=
  v.before.filterMap fun (k,r) => match r.item with
    | .fn {law := true, ..} => none
    | _ => some k

def Versions.dependencies (v : Versions) (k : String) : List String :=
  ((v.before.lookup k).map (·.item.uses)).getD []

def Versions.spoken (v : Versions) : List String :=
  Names.walk v.dependencies (keysOf v.contracts) v.runtimeKeys

theorem Versions.spoken_iff (v : Versions) (k : String) :
    k ∈ v.spoken ↔ Names.Reach v.dependencies (keysOf v.contracts) v.runtimeKeys k :=
  Names.walk_iff ..

/-- A changed client outside the exchange contract has no equivalence
guarantee. Tell the caller exactly which answers are not covered. -/
def Versions.uncompared (v : Versions) : List String :=
  let (settled,spoken) := (v.settled,v.spoken)
  let roots := keysOf v.contracts
  (keysOf (interface v.old)).filter fun k => !roots.contains k && !v.same.contains k && !settled.contains k &&
    (v.after.lookup (v.moved k)).isSome && (v.before.lookup k).any fun r => match r.item with
      | .fn d => !d.law
      | .data d => !spoken.contains k && !(grown v d.pos k).isOk
      | .use .. => false

def Versions.typeDependencies (v : Versions) (k : String) : List String :=
  ((v.before.lookup k).map fun (r : Resolved) => (typed r.item).uses).getD []

def Versions.observationTypes (v : Versions) (roots : List String) :=
  Names.walk v.typeDependencies roots v.runtimeKeys

theorem Versions.observationTypes_iff (v : Versions) (roots : List String) (k : String) :
    k ∈ v.observationTypes roots ↔ Names.Reach v.typeDependencies roots v.runtimeKeys k :=
  Names.walk_iff ..

/-- What has to be given to exchange the fillers of the holes in `v.old` for
those in `v.new` while a state is alive. -/
def Versions.exchangeDraft (v : Versions) (observe : Option (List String) := none) : Err Spec := do
  -- A caller may observe a derived result without promising equivalence
  -- of the operations that it calls. Compare that result directly.
  if let some roots := observe then
    for k in roots do
      unless (keysOf (interface v.old)).contains k &&
          (v.before.lookup k).any (·.item matches .fn {law := false, ..}) do
        throw s!"expected an observable operation at {k}"
  let settled := if observe.isSome then [] else v.settled
  -- Only state crossing the observation's type needs transport. State
  -- internal to its body is already accounted for by comparing results.
  let spoken := match observe with
    | none => v.spoken
    | some roots => v.observationTypes roots
  let (states,quiet) := sorted v false
  -- What a Spec offers a program: its hidden types, and each function that
  -- could answer otherwise in the new version, whoever wrote its body.
  let open_ := fun (m : Spec) => (itemsOf m).filterMap fun i =>
    let key := m.name ++ "." ++ i.name
    let asked := match i with
      | .data _ => states.contains key && (observe.isNone || spoken.contains key)
      | .fn d => !d.law && match observe with
        | some roots => roots.contains key
        | none => isHole i || !settled.contains key
      | .use .. => false
    if asked && !v.same.contains key then some key else none
  let specs := (if observe.isSome then interface v.old else v.contracts).filter fun m => !(open_ m).isEmpty
  let some home := specs.head? | throw "nothing here is filled differently"
  for k in spoken do
    if let some ⟨.data {pos, ctors := some _, ..},_⟩ := v.before.lookup k then unless v.same.contains k do discard (grown v pos k)
  let go : L (List (Item Name) × List (Item Name)) := do
    let mut moves : List (Item Name) := []
    let mut laws : List (Item Name) := []
    for m in specs do
      unless v.new.any (·.name == second m.name) do fail m.pos s!"the new version has no Spec {m.name}"
      for key in open_ m do
        let some r := v.before.lookup key | continue
        unless (v.after.lookup (v.moved key)).any fun r' => (typed r'.item).same (typed (v.other r.item)) do
          fail r.item.pos s!"the new version has no {if r.item matches .fn _ then s!"{r.item.name} with the same type" else s!"type {r.item.name} declared in the same way"}"
        let free := fun (x tail : String) => unused (laws.map (·.name)) x tail
        match ← adopt r with
        | .data d =>
          unless d.tparams.isEmpty do fail d.pos s!"{d.name} has type parameters, and such a state cannot be exchanged yet"
          let name := unused (moves.map (·.name)) s!"move{d.name}"
          modify fun s => {s with moves := s.moves ++ [(key,name)]}
          -- The indices of a state go where the move takes them.
          let arrive : L (List (Param Name) × List Two) := do
            let mut (ps,e) := ([],[])
            for a in d.indices do
              let some t := a.ty | fail a.pos "the type of an index is missing"
              let shown := (← get).shown
              let x ← intro_ (if shownBy shown a.name == "" then "i" else shownBy shown a.name)
              ps := ps ++ [arg x (onLeft e t) (some .index)]
              let mut y := var x
              if onLeft e t != onRight v e t then
                let moves := (← get).moves
                let to := do let (k,_,is) ← family? t; return (← moves.lookup k,is)
                let some (f,is) := to | fail a.pos s!"{d.name} has an index that holds a state, and such a state cannot be exchanged yet"
                y := app (var (← here f)) (is.map (onLeft e) ++ [var x])
              e := e ++ [{name := a.name, ty := some t, left := var x, right := y}]
            return (ps,e)
          let t := app (var (known key)) (d.indices.map (var ·.name))
          let (ps,e) ← arrive
          let s ← intro_ "s"
          moves := moves ++ [.fn {pos := d.pos, name, law := false, params := ps ++ [arg s (onLeft e t)], out := some (onRight v e t), body := none}]
          let (ps,e) ← arrive
          let s ← intro_ "s"
          let given ← (← said v false key (e.map (·.left)) (var s)).flatMapM fun (_,others,holds) => return others ++ [arg (← intro_ "h") holds]
          let some same ← related v quiet d.pos e t (var s) (app (var (← here name)) (e.map (·.left) ++ [var s])) | continue
          moves := moves ++ [.fn {pos := d.pos, name := unused (moves.map (·.name)) s!"moved{d.name}", law := true, params := ps ++ [arg s (onLeft e t) (usageIn v t)] ++ given, out := some same, body := none}]
          for new in [false,true] do
            let s ← intro_ "s"
            let (gs,e) ← pairs v quiet [] (d.indices.map (fun a => ("i",some .index,a)) ++ [("s",usageIn v t,arg s t)])
            let sides := e.map fun b => if new then b.right else b.left
            for (name,others,holds) in ← said v new (if new then v.moved key else key) sides.dropLast (sides.getLast?.getD default) do
              laws := laws ++ [.fn {pos := d.pos, name := unused (laws.map (·.name)) s!"keeps_{name}" (if new then "_new" else ""), law := true, params := ← flat gs, out := some (others.foldr (.tuple {}) holds), body := none}]
        | .fn d =>
          let some out := d.out | fail d.pos s!"write the result type of {d.name}"
          let shown := (← get).shown
          let mut (types,ps,e) := ([],[],[])
          for t in d.tparams do
            let x := shownBy shown t
            let (l,r,z) := (← intro_ x,← intro_ (x ++ "_new"),← intro_ (x ++ "_both"))
            let (qs,g) ← spanned l r z
            types := types ++ [l,r,z]; ps := ps ++ qs
            e := e ++ [{name := t, ty := none, left := var l, right := var r, span := some g}]
          let (gs,e') ← pairs v quiet e (d.params.map fun a => (shownBy shown a.name,a.usage <|> a.ty.bind (usageIn v),a))
          let mine := e'.drop e.length
          let f := known key
          let some result ← related v quiet d.pos e' out (app (var f (e.map (·.left))) (mine.map (·.left))) (app (var (f.keys v.moved) (e.map (·.right))) (mine.map (·.right))) | do
            if observe.isSome then fail d.pos s!"no result relation for {key}"
            continue
          laws := laws ++ [.fn {pos := d.pos, name := free d.name "_same", law := true, tparams := types, params := ps ++ (← flat gs), out := some result, body := none}]
        | .use .. => pure ()
    return (moves,laws)
  let ((moves,laws),st) ← go.run {home := unused (v.all.map (·.name)) "Exchange"}
  let items := st.made.map (fun (_,d) => Item.data d) ++ moves ++ laws
  let spec : Spec := {pos := home.pos, name := st.home, items := specs.flatMap fun m => [Item.use m.pos m.name,.use m.pos (second m.name)]}
  let blank := fun (i : Item Name) => (Id.run (i.walk (m := Id) (fun _ => "") (fun p _ ts => .name p "" ts) (fun _ => "")) : Item)
  let s := Place.at (v.all ++ [spec]) {spec with items := spec.items ++ items.map blank}
  let s := {s with all := v.all ++ [s.home]}
  return {spec with items := spec.items ++ items.map fun i => (Resolved.apart ⟨i,st.shown⟩).write s}

/-- Try reflexivity only on a closed goal over the two actual versions.
Keep an explicit proof in the generated contract, so the final joint
check must still verify it in the presence of any supplied moves. -/
def Versions.probe (v : Versions) (s : Spec) (f : FnDecl) : List Spec :=
  let imports := s.items.filter (· matches .use ..)
  let goal := Item.fn {f with body := some (.name f.pos "refl" [])}
  oneName (v.all ++ [{s with items := imports ++ [goal]}])

def Versions.automatic (v : Versions) (s : Spec) (env : Env) (f : FnDecl) : Bool :=
  match env.inputs? (s.name ++ "." ++ f.name) with
  | none => false
  | some deps => deps.positions.isEmpty && (certify allAtOnce (v.probe s f)).isOk

theorem Versions.automatic_iff (v : Versions) (s : Spec) (env : Env) (f : FnDecl) :
    v.automatic s env f = true ↔
    (∃ d, env.inputs? (s.name ++ "." ++ f.name) = some d ∧ d.positions = []) ∧
    ∃ b, Approved allAtOnce (v.probe s f) b := by
  unfold automatic
  cases env.inputs? (s.name ++ "." ++ f.name) with
  | none => simp
  | some d =>
    simp only [Option.some.injEq, Bool.and_eq_true,List.isEmpty_iff]
    apply and_congr
    · exact ⟨fun e => ⟨d,rfl,e⟩,fun ⟨_,eq,h⟩ => eq.symm ▸ h⟩
    simp only [← certify_iff]
    cases certify allAtOnce (v.probe s f) <;> simp [Except.isOk] <;> rfl

/-- Even a closed goal needs an actual derivation. Keep the declaration
and its proof so that the final check sees precisely what was discharged. -/
def Versions.completeLaw (v : Versions) (s : Spec) (env : Env) (f : FnDecl) : FnDecl :=
  if v.automatic s env f then {f with body := some (.name f.pos "refl" [])} else f

theorem Versions.remaining_iff (v : Versions) (s : Spec) (env : Env) (f : FnDecl)
    (hole : f.body = none) :
    (v.completeLaw s env f).body = none ↔
    ¬ ((∃ d, env.inputs? (s.name ++ "." ++ f.name) = some d ∧ d.positions = []) ∧
      ∃ b, Approved allAtOnce (v.probe s f) b) := by
  rw [← v.automatic_iff]
  unfold completeLaw
  split <;> simp_all

/-- A failed probe leaves the original obligation intact. User-supplied
proofs must be checked even when refl would have worked. -/
def Versions.exchange (v : Versions) (extra : List Spec := [])
    (observe : Option (List String) := none) : Err Spec := do
  let s ← v.exchangeDraft observe
  let wanted := fun (f : FnDecl) =>
    f.law && f.body.isNone && (fillersOf extra s.name f.name).isEmpty
  unless s.items.any (fun | .fn f => wanted f | _ => false) do return s
  let .ok all := Choose.decided (v.all ++ [s]) | return s
  let .ok b := allAtOnce (oneName all) | return s
  return {s with items := s.items.map fun
    | .fn f => .fn (if wanted f then v.completeLaw s b.core.env f else f)
    | i => i}

end Surface
