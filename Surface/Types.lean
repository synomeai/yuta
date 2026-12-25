import Surface.World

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
  mods.findSome? fun m => w.types.find? (·.1 == m ++ "." ++ x)

/-- Follow a hole to the type that fills it. -/
def fillType (w : World) (key : String) : String :=
  match key.splitOn "." with
  | [m,x] =>
    match w.fillers.filterMap fun (hole,by_) =>
        if hole == m then (w.types.find? (·.1 == by_ ++ "." ++ x)).map Prod.fst else none with
    | k::_ => k
    | [] => key
  | _ => key

partial def typeRef (s : Scope) (e : Syn) : M (Option TRef) := do
  if let .known t := e then return some t
  let .name p x targs := e | return none
  if let some t := s.tps.lookup x then return some t
  let w ← get
  let some (key,d,_) := findType w s.mods x | return none
  unless d.tparams.length == targs.length do
    failAt p s!"{x} takes {d.tparams.length} type parameters, but {targs.length} were given"
  let args ← targs.mapM fun a => do
    match ← typeRef s a with
    | some t => pure t
    | none => failAt a.pos "a type parameter must be the name of a data type"
  return some (.mk (if d.ctors.isNone then fillType w key else key) args)

def lookupDecl (t : TRef) : M (DataDecl × List String) := do
  let some (_,d) := (← get).types.find? (·.1 == t.key) | throw s!"unknown type {t.show false}"
  return d

def declScope (t : TRef) : M (DataDecl × Scope) := do
  let (d,mods) ← lookupDecl t
  return (d,{mods, tps := d.tparams.zip t.args, live := false})

/-- Data types named in the constructors and indices of a type. -/
partial def mentioned (t : TRef) : M (List TRef) := do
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

partial def reachable (todo seen : List TRef) : M (List TRef) := do
  match todo with
  | [] => return seen.reverse
  | t::ts =>
    if seen.contains t then reachable ts seen else
    if seen.length > 200 then throw s!"type {t.show false} expands without end"
    reachable (ts ++ (← mentioned t)) (t::seen)

def mentions (u t : TRef) : M Bool :=
  return (← reachable (← mentioned u) []).contains t

/-- Information may be used any number of times. A type hole declared with
`type` stays a resource for everyone who cannot see what fills it. -/
def isInfo (mods : List String) (a : Expr) : M Bool := do
  let w ← get
  unless shareShape w.env.data (← normal a) do return false
  if let .fam k ix := a then
    if let some i := w.instOf k ix then
      unless mods.contains i.owner do
        let x := short i.ref.key
        return !w.fillers.any fun (hole,by_) => by_ == i.owner &&
          (w.types.find? (·.1 == hole ++ "." ++ x)).any fun (_,d,_) => !d.info
  return true

def defaultMode (s : Scope) (a : Expr) : M Mode := do
  if ← isInfo s.mods a then return reuse
  return if s.law then .index else lin

/-- The type of a fully applied family, for equality and printing. -/
def eqFamily (a : Expr) : M (String × List Expr) := do
  let w ← get
  let (key,ix,types) ← match a with
    | .fam k ix => do
      let f ← family w.env k
      pure ("=" ++ k,ix,f.indices ++ [fam k ((List.range ix.length).reverse.map .var)])
    | _ =>
      if anyVar (fun _ => true) a then throw "equality at this type is not supported"
      match w.equalities.lookup a with
      | some k => pure (k,[],[a])
      | none =>
        let k := s!"=#{w.equalities.length}"
        set {w with equalities := (a,k)::w.equalities}
        pure (k,[],[a])
  let w ← get
  if (w.env.families.lookup key).isNone then
    let some last := types.getLast? | throw "equality"
    let stored := types.map fun t => Field.stored (.index t)
    let n := ix.length
    let result := (List.range n).reverse.map (fun i => .var (i+1)) ++ [.var 0,.var 0]
    let env ← declareData w.env key ⟨types ++ [lift 1 last],[⟨stored,result⟩]⟩
    set {w with env}
  return (key,ix)

def eqType (a x y : Expr) : M Expr := do
  let (k,ix) ← eqFamily (← normal a)
  return .fam k (ix ++ [x,y])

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
    applied term s p t xs
  | .known t => applied term s {} t []
  | .name p x _ =>
    match ← typeRef s e with
    | some t => applied term s p t []
    | none => failAt p s!"unknown type {x}"
  | _ => failAt e.pos "expected a type"

partial def applied (term : Checker) (s : Scope) (p : Pos) (t : TRef) (xs : List Syn) : M Expr := do
  let i ← instance_ term t
  let f : Family ← family (← get).env i.family
  let wanted := f.indices.drop i.sort.length
  unless xs.length == wanted.length do
    failAt p s!"{t.show false} takes {wanted.length} indices, but {xs.length} were given"
  let mut done := i.sort.reverse
  for (x,a) in xs.zip wanted do
    done := (← full (← term s x (subst done a)))::done
  return .fam i.family done.reverse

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

/-- Declare a type on first use, with every type it depends on. -/
partial def instance_ (term : Checker) (t : TRef) : M Inst := do
  if let some i := (← get).insts.find? (·.ref == t) then return i
  let all ← reachable [t] []
  let group ← all.filterM fun u => return u == t || (← mentions u t)
  for u in all do
    unless group.contains u do discard <| instance_ term u
  let label := "+".intercalate (group.map (TRef.show true))
  let sorted := group.length > 1
  let sortKey := "sort " ++ label
  if sorted then
    let env ← declareData (← get).env sortKey ⟨[],group.map fun _ => ⟨[],[]⟩⟩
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
  let some first := made.head? | throw "empty type group"
  unless made.all (·.info == first.info) do
    throw s!"{label}: types that refer to each other must all be data or all be type"
  modify fun w => {w with insts := w.insts ++ made}
  let noTerm : Synth := fun _ e _ => failAt e.pos "write the type of this term first"
  let mut indices : List Expr := if sorted then [.fam sortKey []] else []
  let mut rows : List Row := []
  for (u,i) in group.zip made do
    let (d,s) ← declScope u
    if sorted && !d.indices.isEmpty then
      failAt d.pos "a type with indices cannot refer to another type that refers back to it"
    unless d.indices.isEmpty do
      indices := (← telescope term noTerm s (d.indices.map fun a => .mk a.pos (some .index) a.name a.ty)).2.map (·.ty)
    -- The registry must know the index types while constructors are read.
    let old := (← get).env
    modify fun w => {w with env := {old with
      families := (label,first.info,⟨indices,[]⟩)::old.families
      data := if first.info then label::old.data else old.data}}
    for c in d.ctors.getD [] do
      let (s',bs) ← telescope term noTerm s c.fields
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
          let .fam k ix ← elabType term noTerm s' r | failAt c.pos "wrong constructor result"
          unless k == label do failAt c.pos s!"{c.name} must build a {d.name}"
          pure ix
      rows := rows ++ [⟨fields,result⟩]
    modify fun w => {w with env := {w.env with
      families := w.env.families.filter (·.1 != label), data := w.env.data.filter (· != label)}}
  let (d,_) ← lookupDecl t
  let env := (← get).env
  let shape : Family := ⟨indices,rows⟩
  match if first.info then declareData env label shape else declare env label shape with
  | .ok env => modify fun w => {w with env}
  | .error "opaque resource in data" | .error "sharing requires evidence" =>
    failAt d.pos s!"data {d.name} holds a resource; declare it with 'type'"
  | .error m => failAt d.pos s!"{label}: {m}"
  let some i := made.head? | throw "empty type group"
  return i
end

end Surface
