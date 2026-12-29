import Yuta.Surface.Fresh
import Yuta.Surface.Extension

/-! Types: names, holes, generic instances and groups of types that refer to
each other. Terms may occur in a type, so their elaborator is a parameter. -/
namespace Surface
open UK2 UK2.Expr
open YutaUsage (Mode Calls)

/-- Elaborate a term against a type, given by the later module. -/
abbrev Checker := Scope → Syn → Expr → M Expr
abbrev Synth := Scope → Syn → Option Expr → M (Expr × Expr)

def findType (w : World) (mods : List String) (x : String) :
    Option (String × DataDecl × List String) :=
  mods.findSome? fun m => w.types.find? (·.1 == m ++ "." ++ bare m x)

/-- Follow a hole to the type that fills it. -/
def fillType (w : World) (key : String) : String :=
  match key.splitOn "." with
  | [m,x] =>
    match w.fillers.filterMap fun (hole,by_) =>
        if hole == m then (w.types.find? (·.1 == by_ ++ "." ++ x)).map Prod.fst else none with
    | k::_ => k
    | [] => key
  | _ => key

/-- A type as someone says it who does not see what fills the holes. -/
partial def openRef (w : World) : TRef → TRef
  | .mk key as =>
    let hole := w.fillers.findSome? fun (hole,by_) => do
      guard (key.startsWith (by_ ++ "."))
      let hole := hole ++ "." ++ short key
      guard (w.types.any fun (k,d,_) => k == hole && d.ctors.isNone)
      return hole
    .mk (hole.getD key) (as.map (openRef w))
  | .pair b c x y => .pair b c (openRef w x) (openRef w y)
  | .fn once m x y => .fn once m (openRef w x) (openRef w y)

/-- Whether a `type` hole hides what this declaration is. Then its values stay
resources for everyone who cannot see what fills the hole. -/
def hiddenHole (w : World) (mods : List String) (key : String) : Bool :=
  let owner := (key.splitOn ".").head!
  !mods.contains owner && w.fillers.any fun (hole,by_) => by_ == owner &&
    (w.types.find? (·.1 == hole ++ "." ++ short key)).any fun (_,d,_) => !d.info

/-- What `isInfo` says of a type, before it is declared. -/
def refInfo (w : World) (mods : List String) : TRef → Bool
  | .mk key _ => (w.types.find? (·.1 == key)).any (fun (_,d,_) => d.info) && !hiddenHole w mods key
  | .pair b c x y => (b == .index || refInfo w mods x) && (c == .index || refInfo w mods y)
  | .fn once .. => !once

partial def typeRef (s : Scope) (e : Syn) : M (Option TRef) := do
  let mode := fun (u : Option Mode) (t : TRef) => do
    return u.getD (if refInfo (← get) s.mods t then reuse else lin)
  let part := fun (a : Param) (rest : Syn) => do
    let some t := a.ty | failAt a.pos "missing type"
    if rest.dependsOn a.name then
      failAt a.pos s!"a type argument cannot depend on the value {a.name}"
    argument s t
  match e with
  | .known t => return some t
  | .tuple _ a b =>
    let x ← part a b
    let y ← argument s b
    return some (.pair (← mode a.usage x) (← mode none y) x y)
  | .arrow _ once ps out =>
    let rec go (once : Bool) : List Param → M TRef
      | [] => argument s out
      | a::ps => do
        let x ← part a (.arrow {} false ps out)
        let m ← mode a.usage x
        return .fn once m x (← go (once || !YutaUsage.unrestricted m) ps)
    return some (← go once ps)
  | .name p x targs => do
    if let some t := s.tps.lookup x then return some t
    let w ← get
    let some (key,d,_) := findType w s.mods x | return none
    unless d.tparams.length == targs.length do
      failAt p s!"{x} takes {d.tparams.length} type parameters, but {targs.length} were given"
    let args ← targs.mapM (argument s)
    return some (.mk (if d.ctors.isNone then fillType w key else key) args)
  | _ => return none
where
  argument (s : Scope) (a : Syn) : M TRef := do
    let some t ← typeRef s a | failAt a.pos "a type argument must be a type without values in it"
    return t

private def typeEntry (rows : Fresh.Rows) (t : TRef) :=
  let key := t.key
  rows.find? (·.1 == key)

theorem typeEntry_eq (rows t) : typeEntry rows t = rows.find? (·.1 == t.key) := rfl

def declared (w : World) (t : TRef) := typeEntry w.types t

private def indexedDecl (w : World) (t : TRef) := w.typeBy.val t.key

@[csimp] theorem declared_eq : @declared = @indexedDecl := by
  funext w t
  rw [indexedDecl,w.typeBy.property]
  rfl

def lookupDecl (t : TRef) : M (DataDecl × List String) := do
  let some (_,d) := declared (← get) t | throw (.said s!"unknown type {t.show false}")
  return d

def declScope (t : TRef) : M (DataDecl × Scope) := do
  let (d,mods) ← lookupDecl t
  return (d,{mods, tps := d.tparams.zip t.args, live := false})

/-- Data types named in the constructors and indices of a type. -/
partial def mentioned (t : TRef) : M (List TRef) := do
  unless t.named do return t.args
  let (d,s) ← declScope t
  let fields := (d.ctors.getD []).flatMap (·.fields)
  let results := (d.ctors.getD []).filterMap (·.result)
  let found ← ((fields ++ d.indices).filterMap Param.ty ++ results).mapM (walk s)
  return found.flatten.eraseDups
where
  walk (s : Scope) (e : Syn) : M (List TRef) := do
    match e with
    | .name _ x _ =>
      if isUpper x then return (← typeRef s e).toList else return []
    | .call _ f xs => return (← (f::xs).mapM (walk s)).flatten
    | .same _ a b => return (← walk s a) ++ (← walk s b)
    | .arrow _ _ ps t => return (← (ps.filterMap Param.ty ++ [t]).mapM (walk s)).flatten
    | .tuple _ a t => return (← (a.ty.toList ++ [t]).mapM (walk s)).flatten
    | _ => return []

/-- The ways round on which a type parameter only gets larger, each as the
declarations on it. `uses k Xs` is what the declaration `k` with the parameters
`Xs` mentions, each with its type arguments. One that mentions `D[.., X, ..]`
passes its parameter `X` on as it is, and one that mentions `D[.., L[X], ..]`
passes on a larger type. Declarations are needed at types without end exactly
when some way round passes on a larger one (Kennedy and Pierce, 2007), so no
number of types has to be chosen. -/
partial def widening (arity : String → M Nat) (uses : String → List TRef → M (List (String × List TRef)))
    (start : List String) : M (List (List String)) := do
  let mark := fun (i : Nat) => TRef.mk s!"${i}" []
  let rec edges (todo seen : List String) (out : List ((String × Nat) × (String × Nat) × Bool)) :
      M (List ((String × Nat) × (String × Nat) × Bool)) := do
    match todo with
    | [] => return out
    | k::ks =>
      if seen.contains k then edges ks seen out else
      let marks := (List.range (← arity k)).map mark
      let found ← uses k marks
      let new := found.flatMap fun (g,as) => as.zipIdx.flatMap fun (a,j) => marks.zipIdx.filterMap fun (m,i) =>
        if m.holds a then some ((k,i),(g,j),a != m) else none
      edges (ks ++ found.map Prod.fst) (k::seen) (out ++ new)
  let es := (← edges start [] []).eraseDups
  let rec from_ (todo seen : List (String × Nat)) : List (String × Nat) := match todo with
    | [] => seen
    | x::xs => if seen.contains x then from_ xs seen else
      from_ (xs ++ es.filterMap fun (u,v,_) => if u == x then some v else none) (x::seen)
  return es.filterMap fun (u,v,larger) =>
    let round := if larger then from_ [v] [] else []
    if round.contains u then some ((round.filter fun x => (from_ [x] []).contains u).map Prod.fst) else none

/-- Whether the types reached from `ts` have no end. -/
def endless (ts : List TRef) : M Bool := do
  let rec parts : Nat → TRef → List TRef
    | 0,t => [t]
    | n+1,t => t :: t.args.flatMap (parts n)
  let named := fun (t : TRef) => (parts t.size t).filter fun t => t.named && !t.key.startsWith "$"
  let ways ← widening (fun k => return (← lookupDecl (.mk k [])).1.tparams.length)
    (fun k xs => return ((← mentioned (.mk k xs)).flatMap named).map fun t => (t.key,t.args))
    ((ts.flatMap named).map TRef.key)
  return !ways.isEmpty

/-- Whether the function `f` calls itself, perhaps through others, at larger and
larger types. -/
def endlessCalls (f : String) : M Bool := do
  let entry := fun k => return ((← get).fns.lookup k).getD default
  let ways ← widening (fun k => return (← entry k).decl.tparams.length) (start := [f]) fun k xs => do
    let w ← get
    let e : FnEntry ← entry k
    let d := e.decl
    let s : Scope := {mods := e.scope, tps := d.tparams.zip xs}
    let filled := w.fillers.filterMap fun (hole,by_) =>
      if d.body.isNone && k == hole ++ "." ++ d.name then some (by_ ++ "." ++ d.name,xs) else none
    let types := d.params.filterMap Param.ty ++ d.out.toList
    let names := types.flatMap (Syn.free true []) ++ d.body.toList.flatMap (Syn.free false [])
    let calls ← names.filterMapM fun o => do
      if o.type || o.targs.isEmpty || isUpper o.name then return none
      let some g := e.scope.findSome? fun m =>
        let g := m ++ "." ++ bare m o.name
        if w.fns.any (·.1 == g) then some g else none | return none
      return some (g,(← o.targs.mapM (typeRef s)).filterMap id)
    return filled ++ calls
  return ways.any (·.contains f)

/-- `asked` once the types are known to have an end. -/
partial def reachable (todo seen : List TRef) (asked := false) : M (List TRef) := do
  match todo with
  | [] => return seen.reverse
  | t::ts =>
    if seen.contains t then reachable ts seen asked else
    let many := seen.length > 200 || t.size > 2000
    if many && !asked then
      if ← endless [seen.getLast?.getD t] then
        throw (.said s!"type {(seen.getLast?.getD t).show false} expands without end")
    reachable (ts ++ (← mentioned t)) (t::seen) (asked || many)

/-- The types that `t` refers to, those of its own group that refer back to it,
and the others. -/
partial def groupOf (t : TRef) : M (List TRef × List TRef) := do
  let all ← reachable [t] []
  let next ← all.mapM fun u => return (u,← mentioned u)
  let rec back (todo seen : List TRef) : List TRef := match todo with
    | [] => seen
    | u::us => if seen.contains u then back us seen else
      back ((next.filterMap fun (v,ws) => if ws.contains u then some v else none) ++ us) (u::seen)
  let group := back [t] []
  return (all.filter (·.named)).partition group.contains

/-- The type as a function of its indices. A hole is a name. -/
def Inst.whole (i : Inst) (w : World) : E Expr := do
  if i.opaque_ then return .global i.family
  let f : Family ← UK2.family w.env i.family
  let ix := f.indices.drop i.sort.length
  return ix.foldr (.lam .many .index) (.fam i.family (i.sort ++ (List.range ix.length).reverse.map .var))

/-- Information may be used any number of times. -/
def isInfo (mods : List String) (a : Expr) : M Bool := do
  let w ← get
  let a ← normal a
  let rec shown : Expr → Bool
    | .fam k ix => !(w.instOf k ix).any fun i => hiddenHole w mods i.ref.key
    | .sigma b c x y => (b == .index || shown x) && (c == .index || shown y)
    | _ => true
  return shareShape w.env.data a && shown a

def defaultMode (s : Scope) (a : Expr) : M Mode := do
  if ← isInfo s.mods a then return reuse
  return if s.law then .index else lin

/-- Whether this index only says which one of several types is meant. -/
def isSort : Expr → Bool
  | .intro k _ [] => k.startsWith "sort "
  | _ => false

/-- The equality family of a type. A type with indices shares it with the same
type at other indices. Types that refer to each other are different types. -/
def eqFamily (a : Expr) : M (String × List Expr) := do
  let w ← get
  let (key,ix,types) ← match a with
    | .fam k ix => if ix.any isSort then closed w a else do
      let f ← family w.env k
      pure ("=" ++ k,ix,f.indices ++ [fam k ((List.range ix.length).reverse.map .var)])
    | _ =>
      if anyVar (fun _ => true) a then throw (.said "equality at this type is not supported")
      closed w a
  let w ← get
  if (w.env.families.lookup key).isNone then
    let some last := types.getLast? | throw (.said "equality")
    let stored := types.map fun t => Field.stored (.index t)
    let n := ix.length
    let result := (List.range n).reverse.map (fun i => .var (i+1)) ++ [.var 0,.var 0]
    -- For the kernel this is one equality, at this type.
    let known := (equalities (n+1)).map fun table => {
      name := (equality n).name, table
      args := types.zipIdx.map fun (t,j) => (types.take j).foldr (.lam .many .index) t : Alias}
    let env ← Reason.about (.untyped key) (w.env.family key true ⟨types ++ [lift 1 last],[⟨stored,result⟩]⟩ (known := known))
    set {w with env}
  return (key,ix)
where
  closed (w : World) (a : Expr) : M (String × List Expr × List Expr) := do
    if let some k := w.equalities.lookup a then return (k,[],[a])
    let mut n := w.equalities.length
    while (w.env.families.lookup s!"=#{n}").isSome do n := n+1
    let k := s!"=#{n}"
    set {w with equalities := (a,k)::w.equalities}
    return (k,[],[a])

def eqType (a x y : Expr) : M Expr := do
  let (k,ix) ← eqFamily (← normal a)
  return .fam k (ix ++ [x,y])

/-- A reference in the world that fills the holes. -/
private def placed (w : World) : TRef → TRef
  | .mk k as => .mk (fillType w k) (as.map (placed w))
  | .pair b c x y => .pair b c (placed w x) (placed w y)
  | .fn once m x y => .fn once m (placed w x) (placed w y)

private theorem placed_id (w : World) (h : w.fillers = []) (t : TRef) : placed w t = t := by
  have key (k) : fillType w k = k := by
    unfold fillType
    split <;> simp [h]
  induction t using TRef.rec (motive_2 := fun xs => xs.map (placed w) = xs) with
  | _ => simp [placed, *]

private def placedInstance (w : World) (is : List Inst) (t : TRef) :=
  is.find? fun h => placed w h.ref == t

private def placedFast (w : World) (is : List Inst) (t : TRef) :=
  if w.fillers.isEmpty then is.find? (·.ref == t) else placedInstance w is t

@[csimp] theorem placedInstance_eq : @placedInstance = @placedFast := by
  funext w is t
  unfold placedFast
  split
  · rename_i h
    simp only [placedInstance,placed_id w (List.isEmpty_iff.mp h)]
  · rfl

mutual
partial def elabType (term : Checker) (synth : Synth) (s0 : Scope) (e : Syn) : M Expr := do
  let s := s0.still
  match e with
  | .same p a b =>
    let try1 ← (some <$> synth s a none) <|> pure none
    let (x,y,t) ← match try1 with
      | some (x,t) => pure (x,← term s b t,t)
      | none => do
        let (y,t) ← synth s b none
        pure (← term s a t,y,t)
    let x ← full x
    let y ← full y
    try eqType t x y catch m => failAt p m
  | .arrow _ once ps t =>
    let (s',bs) ← telescope term synth s ps
    let out ← elabType term synth s' t
    return pis once bs out
  | .tuple _ a t =>
    let some at_ := a.ty | failAt a.pos "missing type"
    let x ← elabType term synth s at_
    let m ← match a.usage with | some m => pure m | none => defaultMode {s with law := false} x
    let s' := s.push ⟨m,x⟩ a.name
    let y ← elabType term synth s' t
    return .sigma m (← defaultMode {s' with law := false} y) x y
  | .call p f xs =>
    let some t ← typeRef s f | failAt p "expected a type"
    applied term synth s p t xs
  | .known t => refType term synth t
  | .name p x _ =>
    match ← typeRef s e with
    | some t => applied term synth s p t []
    | none => failAt p s!"unknown type {x}"
  | _ => failAt e.pos "expected a type"

partial def applied (term : Checker) (synth : Synth) (s : Scope) (p : Pos) (t : TRef) (xs : List Syn) : M Expr := do
  if xs.isEmpty && !t.named then return ← refType term synth t
  let i ← instance_ term synth t
  let f : Family ← family (← get).env i.family
  let wanted := f.indices.drop i.sort.length
  unless xs.length == wanted.length do
    failAt p s!"{t.show false} takes {wanted.length} indices, but {xs.length} were given"
  let mut done := i.sort.reverse
  for (x,a) in xs.zip wanted do
    done := (← full (← term s x (subst done a)))::done
  return .fam i.family done.reverse

/-- The kernel type of a closed type. -/
partial def refType (term : Checker) (synth : Synth) (t : TRef) : M Expr := do
  match t with
  | .mk .. => applied term synth {mods := []} {} t []
  | .pair b c x y => return .sigma b c (← refType term synth x) (lift 1 (← refType term synth y))
  | .fn once m x y =>
    return .pi (if once then .once else .many) m (← refType term synth x) (lift 1 (← refType term synth y))

/-- Enter parameters, oldest first. The result lists their binders in order. -/
partial def telescope (term : Checker) (synth : Synth) (s : Scope) : List Param → M (Scope × List Binder)
  | [] => return (s,[])
  | a::ps => do
    let some t := a.ty | failAt a.pos s!"the type of {a.name} is missing"
    let x ← elabType term synth s t
    let m ← match a.usage with | some m => pure m | none => defaultMode s x
    let (s',bs) ← telescope term synth (s.push ⟨m,x⟩ a.name) ps
    return (s',⟨m,x⟩::bs)

/-- A function stays reusable until it has taken something single-use. -/
partial def pis (once : Bool) : List Binder → Expr → Expr
  | [],t => t
  | b::bs,t => .pi (if once then .once else .many) b.mode b.ty
      (pis (once || !YutaUsage.unrestricted b.mode) bs t)

/-- What `t` is when nothing is known of any hole, and with `wide` nothing of its
arguments either, and the arguments that give `t` back. There are none when one
of them would be made of `t`: what fills a hole may refer back to the type that
the hole is in. The types of such a `group` can only be declared together. -/
partial def general (term : Checker) (synth : Synth) (wide : Bool) (t : TRef) (group : List TRef) : M (Option Alias) := do
  let .mk key targs := t | return none
  let (d,_) ← lookupDecl t
  let w ← get
  let mine := match w.base with | some b => b | none => {w with base := none}
  -- A parameter is unknown data or an unknown resource, as the argument is.
  let kinds := targs.map (refInfo w [])
  let names := (d.tparams.zip kinds).map fun (x,info) => s!"?{key}.{x}{if info then "" else "!"}"
  let holes := (d.tparams.zip (names.zip kinds)).map fun (x,n,info) => (n,({pos := d.pos, name := x, info, ctors := none} : DataDecl),([] : List String))
  let rec fill : TRef → TRef
    | .mk k [] => match names.idxOf? k with
      | some j => targs[j]?.getD (.mk k [])
      | none => .mk (fillType w k) []
    | .mk k as => .mk (fillType w k) (as.map fill)
    | .pair b c x y => .pair b c (fill x) (fill y)
    | .fn once m x y => .fn once m (fill x) (fill y)
  let whole := if wide then .mk key (names.map (.mk · [])) else openRef w t
  if w.base.isNone && whole == t || w.making.contains whole then return none
  let start := {Fresh.extended mine w.types holes with making := whole::w.making}
  let (i,b) ← (instance_ term synth whole).run start
  let b := {b with making := w.making}
  if w.base.isSome then modify ({· with base := some b}) else set b
  -- A type that the declaration needed has been made there for itself.
  let i := (placedInstance w b.insts t).getD i
  let some n := b.env.kernel.needs.get? i.family | return none
  let filled := fun k => (b.insts.find? (·.family == k)).map fun h => fill h.ref
  let back := n.args.any fun | .global k => (filled k).any group.contains | _ => false
  if back then return none
  let args ← n.args.mapM fun
    | .global k => do
      if let some ref := filled k then
        if !ref.named then return ← refType term synth ref
        return ← (← instance_ term synth ref).whole (← get)
      let some e := b.fns.lookup k | throw (.said s!"{k} is not known")
      let owner := (k.splitOn ".").head!
      return (← synth {mods := [owner], live := false} (.name {} e.decl.name (e.tps.map fun (_,t) => .known (fill t))) none).1
    | _ => throw (.said "a family depends on more than names")
  let k := (← get).base.getD b |>.env.kernel
  return some ⟨n.name,args,⟨k.fams,k.log⟩⟩

/-- Declare a type on first use, with every type it depends on. -/
partial def instance_ (term : Checker) (synth : Synth) (t : TRef) : M Inst := do
  if let some i := (← get).insts.find? (·.ref == t) then return i
  unless t.named do throw (.said s!"{t.show false} has no constructors")
  let (group,others) ← groupOf t
  for u in others do discard <| instance_ term synth u
  -- Every part that uses these types must list them in one order, whoever is
  -- used first and whatever fills the holes in them. So the first one is chosen
  -- by its name with the holes open, and the others are listed as they are
  -- reached from it. A type made at unknown arguments is itself the first.
  let w ← get
  let names := group.map fun u => ((openRef w u).show true,u)
  let inner := names.filter fun (_,u) => !group.any fun v => u.args.any v.holds
  let least := inner.foldl (fun (a : Option (String × TRef)) x => if a.all (x.1 < ·.1) then some x else a) none
  let first := (w.making.head?.filter group.contains).getD ((least.map Prod.snd).getD t)
  let group := (← reachable [first] []).filter group.contains
  let label := "+".intercalate (group.map (TRef.show true))
  let sorted := group.length > 1
  let sortKey := s!"sort {group.length}"
  let open_ := (← lookupDecl first).1.ctors.isNone
  let known ← if open_ then pure none else general term synth true first group <|> pure none
  if sorted && !(← get).env.families.any (·.1 == sortKey) then
    let env ← Reason.about (.untyped label) ((← get).env.family sortKey true ⟨[],group.map fun _ => ⟨[],[]⟩⟩)
    modify fun w => {w with env}
  let mut tag := 0
  let mut made : List Inst := []
  for (u,k) in group.zipIdx do
    let (d,_) ← lookupDecl u
    let cs := (d.ctors.getD []).map (·.name)
    unless cs.eraseDups == cs do failAt d.pos s!"{d.name} repeats a constructor name"
    let abstracted := d.ctors.isNone
    if abstracted && !(← get).assume then failAt d.pos s!"nothing fills the type {d.name}"
    let sort := if sorted then [Expr.intro sortKey k []] else []
    let one : Inst := {
      ref := u, owner := (u.key.splitOn ".").head!, family := label, sort := sort
      info := d.info, ctors := cs.zipIdx tag, opaque_ := abstracted}
    made := made ++ [one]
    tag := tag + cs.length
  let some head := made.head? | throw (.said "empty type group")
  unless made.all (·.info == head.info) do
    throw (.said s!"{label}: types that refer to each other must all be data or all be type")
  modify fun w => {w with insts := w.insts ++ made}
  let mut indices : List Expr := if sorted then [.fam sortKey []] else []
  let mut rows : List Row := []
  for (u,i) in group.zip made do
    let (d,s) ← declScope u
    if sorted && !d.indices.isEmpty then
      failAt d.pos "a type with indices cannot refer to another type that refers back to it"
    unless d.indices.isEmpty do
      indices := (← telescope term synth s (d.indices.map fun a => .mk a.pos (some .index) a.name a.ty)).2.map (·.ty)
    -- The registry must know the index types while constructors are read.
    let old := (← get).env
    modify fun w => {w with env := {old with
      families := (label,head.info,⟨indices,[]⟩)::old.families
      data := if head.info then label::old.data else old.data}}
    for c in d.ctors.getD [] do
      let (s',bs) ← telescope term synth s c.fields
      let fields ← bs.mapM fun b => do
        if let .fam k ix := b.ty then
          if k == label then return Field.child b.mode ix
        if namesFamily label b.ty then
          failAt c.pos s!"a field of {c.name} may hold {d.name} itself, but not a function or a pair with {d.name} inside"
        return .stored b
      let result ← match c.result with
        | none =>
          unless d.indices.isEmpty do failAt c.pos s!"write the result of {c.name}, as in '{c.name}: {d.name}(...)'"
          pure i.sort
        | some r => do
          let .fam k ix ← elabType term synth s' r | failAt c.pos "wrong constructor result"
          unless k == label do failAt c.pos s!"{c.name} must build a {d.name}"
          pure ix
      rows := rows ++ [⟨fields,result⟩]
    modify fun w => {w with env := {w.env with
      families := Fresh.retain (·.1 != label) w.env.families
      data := Fresh.retain (· != label) w.env.data}}
  let (d,_) ← lookupDecl t
  let shape : Family := ⟨indices,rows⟩
  -- The group may have fewer types here than at unknown arguments, or another
  -- order. Then only the holes are unknown, as they are to whoever cannot see
  -- what fills them.
  let fits := (← get).env.kernel.uses label head.info shape
  let known ← if open_ || known.any fits then pure known else general term synth false first group <|> pure none
  let env := (← get).env
  match env.family label head.info shape (hole := head.opaque_) (known := known) with
  | .ok env => modify fun w => {w with env}
  | .error .holdsResource =>
    failAt d.pos s!"data {d.name} holds a resource; declare it with 'type'"
  | .error m => failAt d.pos s!"{label}: {m.show}"
  let some i := made.find? (·.ref == t) | throw (.said "empty type group")
  return i
end

end Surface
