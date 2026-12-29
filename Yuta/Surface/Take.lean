import Yuta.Surface.EntryState
import Yuta.Surface.Types
import Yuta.Surface.Names

/-! Taking a declaration into another world, where its holes are filled. A
module that uses a Spec is checked with that Spec's holes unknown. Whoever fills
them gets each declaration of it from there, and never elaborates it again. -/
namespace Surface
open UK2 UK2.Expr

/-- The elaborator of terms, given by the later module. -/
structure Elaborator where
  check : Checker
  synth : Synth
  demand : Pos → String → List TRef → M FnInfo

/-- Follow every hole in a type, `List[Queue.Page]` to `List[Chain.Page]`. -/
partial def fillRef (w : World) : TRef → TRef
  | .mk k as => .mk (fillType w k) (as.map (fillRef w))
  | .pair b c x y => .pair b c (fillRef w x) (fillRef w y)
  | .fn once m x y => .fn once m (fillRef w x) (fillRef w y)

/-- Run a step of the translation in the linked world. A hole with type
parameters may be used at types that its own part never mentions, so what
fills it is made here. -/
def atUse (what : String) (w : World) (x : M α) : Except Refusal (α × World) :=
  match x.run w with
  | .ok r => return r
  | .error m => throw (.filling what m)

/-- The linked program, with some declarations of a part in it. -/
structure Linking where
  out : World
  names : Renaming := {}
  /-- For each entry of the part, newest first, the name that fills it. -/
  fills : List (Option String) := []
  /-- Whether the kernel gets the entries one at a time, while a part is made,
  and not all together. Then other Specs may still be open. -/
  single : Bool := false

/-- A term of the part as the linked program says it, with every body in its place. -/
def Linking.placed (l : Linking) (t : Expr) : Expr := l.out.env.kernel.view.act (l.names.act t)

def Linking.shape (l : Linking) (f : Family) : Family :=
  let view := l.out.env.kernel.view
  let f := l.names.family f
  ⟨f.indices.map view.act,f.rows.map view.row⟩

/-- A constant that the part has, for the elaborator. -/
def Linking.constant (l : Linking) (k : String) (b : Binder) (body : Expr) : Except Refusal Linking := do
  let i : Made := .const k b (some body)
  unless l.single do return {l with out := {l.out with env := l.out.env.know i}}
  let some env := l.out.env.push i | throw (.unfit k (l.out.env.reason b.ty (some body)))
  return {l with out := {l.out with env}}

/-- The next type of the part `w`. A type hole becomes the type that fills it. -/
def linkType (w : World) (e : Elaborator) (l : Linking) (k : String) (share hole : Bool) (f : Family) : Except Refusal Linking := do
  let to := fun (l : Linking) name => {l with names := {l.names with fams := l.names.fams.insert k name}}
  let inst := w.insts.find? (·.family == k)
  if hole then
    let some i := inst | throw (.said s!"nothing fills {k}")
    let ref := fillRef l.out i.ref
    if ref.key == i.ref.key && !l.single && !l.out.assume then throw (.said s!"nothing fills {i.ref.show true}")
    let (j,next) ← atUse (i.ref.show false) l.out (instance_ e.check e.synth ref)
    let l := {l with out := next}
    let l := to l j.family
    let l := if j.sort.isEmpty then l else {l with names := {l.names with sorts := l.names.sorts.insert k j.sort}}
    -- The hole is a name in the kernel, so the type that fills it gets one there.
    if next.env.kernel.level.contains k then return {l with fills := some k::l.fills}
    let ty := Kernel.typeOfHole (l.shape f)
    if l.single then return ← l.constant k ⟨if share then .copied else .index,ty⟩ (← j.whole next)
    let some kernel := next.env.kernel.push (.const k ⟨if share then .copied else .index,ty⟩ (some (← j.whole next)))
      | throw (.said s!"{j.ref.show true} does not have the indices or the usage of {i.ref.show true}")
    return {l with out := {next with env := next.env.reset kernel}, fills := some k::l.fills}
  let out := l.out
  let known := fun name => out.env.families.lookup name
  let same := fun name (shape : Family) => (known name).any fun (s,g) => (!share || s) &&
    (⟨g.indices.map out.env.kernel.view.act,g.rows.map out.env.kernel.view.row⟩ : Family) == shape
  -- A family names itself in its fields only through `child`.
  let shape := l.shape f
  -- What was an equation or a list at an unknown type is one at the type filling it.
  let twin := if isEq k then (out.env.families.find? fun (n,_) => isEq n && same n shape).map (·.1) else
    inst.bind fun i =>
      let ref := fillRef out i.ref
      if ref == i.ref then none else
      (out.insts.find? (·.ref == ref)).bind fun j => if same j.family shape then some j.family else none
  -- Here the type may be one family with what fills a hole in it. The type that
  -- the function was made with is another one then.
  if l.single && !isEq k then
    if let some i := inst then
      let ref := fillRef out i.ref
      if (out.insts.find? (·.ref == ref)).any (·.sort.length != i.sort.length) then
        throw (.said s!"{i.ref.show false} is one family with what fills a hole in it")
  -- An equation is named after its type, so it is found again when a hole is
  -- filled at a type that only this part uses.
  let own := if isEq k then ((l.names.fams[(k.drop 1).toString]?).map ("=" ++ ·)).getD k else k
  let mut name := twin.getD own
  let mut found := twin.isSome
  -- Equations at closed types are numbered separately in each part.
  while !found && (known name).isSome do
    if same name shape then found := true
    else if isEq k then name := name ++ "'"
    else throw (.said s!"{k} has two different meanings")
  let made : Made := .data name share false (l.names.family f) none
  let out := if found then out else {out with env := out.env.know made}
  let l := to {l with out} name
  let kernel := l.out.env.kernel.learn w.env.kernel k name fun x => l.names.consts.getD x x
  let out := {out with env := out.env.reset kernel}
  let mut equalities := out.equalities
  if let some (a,_) := w.equalities.find? (·.2 == k) then
    let a ← compute (l.names.act a)
    if (equalities.lookup a).isNone then equalities := (a,name)::equalities
  -- A type that fills a later hole may be made of this one.
  let insts := (w.insts.filter (·.family == k)).filterMap fun i =>
    let ref := fillRef out i.ref
    if out.insts.any (·.ref == ref) then none else some {i with ref, family := name, sort := i.sort.map l.names.act}
  return {l with out := {out with equalities, insts := out.insts ++ insts}}

/-- The next function or law of the part `w`. What fills a hole is made at the
types of the hole, when nobody has used it there yet. -/
def linkTerm (w : World) (e : Elaborator) (l : Linking) (k : String) (b : Binder) (body : Option Expr) : Except Refusal Linking := do
  let to := fun (l : Linking) name => {l with names := {l.names with consts := l.names.consts.insert k name}}
  let some body := body | do
    let some (used : FnEntry) := w.fns.lookup k | throw (.said s!"nothing fills {k}")
    let base := if used.tps.isEmpty then k else (k.splitOn "[").head!
    -- 外部の仕様で初めて現れた穴にも核の位置を与える。
    -- 後続の部品は同じ位置に対して型と使用条件を照合する。
    -- 名前だけが先に届いた場合もある。埋める部品がなく、核にもまだ
    -- 位置がなければ、検査済みの型を使う。ここで原文を展開し直さない。
    if !l.single && l.out.assume && !l.out.env.kernel.level.contains k &&
        !l.out.fillers.any (fun (owner,_) => base.startsWith (owner ++ ".")) then
      let ty := expand l.out.defs (l.names.act b.ty)
      let env ← (l.out.env.constant k b.mode ty).mapError (.untyped k ·)
      return {to l k with out := {l.out with env}, fills := some k::l.fills}
    unless l.out.fns.any (·.1 == base) do throw (.said s!"nothing fills {k}")
    let (f,next) ← atUse (short k) l.out (e.demand used.decl.pos base (used.tps.map fun (_,t) => fillRef l.out t))
    let l := {l with out := next}
    let some g := next.env.globals.find? (·.name == f.key) | throw (.said s!"nothing fills {k}")
    -- A law that only laws may use can be filled by any proof.
    unless b.mode == .index || g.binding.mode == b.mode do throw (.said s!"{g.name} is used differently from {k}")
    return {to l f.key with fills := some f.key::l.fills}
  let l := {l with fills := none::l.fills}
  let out := l.out
  -- Two parts may contain the same declaration.
  if let some g := out.env.globals.find? (·.name == k) then
    let l' := to l k
    if (b.mode == .index || g.binding.mode == b.mode) && (out.env.kernel.bodies.get? k).any (fun t => t == l'.names.act body || out.env.kernel.view.act t == l'.placed body) then return l'
    throw (.said s!"{k} has two different meanings")
  let act := l.names.act
  let l ← l.constant k ⟨b.mode,act b.ty⟩ (act body)
  let defs := if (w.defs.lookup k).isNone then out.defs else (k,expand out.defs (act body))::out.defs
  let hints := (w.hints.filter (·.owner == k)).map (·.rename l.names)
  return to {l with out := {l.out with defs, hints := hints ++ l.out.hints}} k

/-- A checked function of a part, in the linked world. -/
def Renaming.entry (n : Renaming) (out : World) (e : FnEntry) : FnEntry := match e.state with
  | .done f => {e with
      state := .done {f with ty := expand out.defs (n.act f.ty)}
      tps := e.tps.map fun (x,t) => (x,fillRef out t)}
  | _ => e

def Renaming.shapeWith (n : Renaming) (defs : List (String × Expr)) (f : Shape) : Shape :=
  let go := fun t => expand defs (n.act t)
  {f with body := go f.body, small := f.small.map (·.map go)}

def Renaming.shape (n : Renaming) (out : World) := n.shapeWith out.defs

def Renaming.takeShapes (n : Renaming) (defs : List (String × Expr)) (k : String)
    (src dst : Thunk (List Shape)) := Thunk.mk fun _ =>
  (src.get.filter fun f => f.key == k && !dst.get.any (·.key == k)).map (n.shapeWith defs) ++ dst.get

theorem Renaming.takeShapes_eq (n : Renaming) (w : World) (k src) :
    (n.takeShapes w.defs k src w.shapes).get =
    (src.get.filter fun f => f.key == k && !w.shapes.get.any (·.key == k)).map (n.shape w) ++ w.shapes.get := rfl

/-! ### One declaration at a time

What fills a hole may use what was proved from the hole, so a filler gets the
declarations that it uses one at a time, each when it is first used. -/

mutual
/-- The families in a term. -/
def familiesIn : Expr → List String → List String
  | .global _,out | .univ _,out | .var _,out => out
  | .pi _ _ a t,out | .lam _ _ a t,out | .sigma _ _ a t,out | .app a t,out => familiesIn t (familiesIn a out)
  | .pack s x y,out | .split s x y,out => familiesIn y (familiesIn x (familiesIn s out))
  | .fam k xs,out | .intro k _ xs,out => familiesInAll xs (k::out)
  | .elim k _ m bs x,out => familiesInAll bs (familiesIn x (familiesIn m (k::out)))
def familiesInAll : List Expr → List String → List String
  | [],out => out
  | x::xs,out => familiesInAll xs (familiesIn x out)
end

def Made.name : Made → String
  | .data k .. | .const k .. => k

/-- The names of the declarations that this one needs. -/
def Made.needs (i : Made) : List String :=
  let terms := match i with
    | .const _ b body => b.ty::body.toList
    | .data _ _ _ f _ => f.indices ++ f.rows.flatMap fun r =>
        r.result ++ r.fields.flatMap fun | .stored b => [b.ty] | .child _ ix => ix
  (namesInAll terms [] ++ familiesInAll terms []).eraseDups.filter (· != i.name)

/-- The world `w` of a filler, beside the world of the modules that fill nothing. -/
def World.beside (w rest : World) : Err World := do
  let known := match w.rest with | some old => old.env.log.length | none => 0
  let more := rest.env.log.take (rest.env.log.length-known)
  let made := more.foldl (init := w.made) fun made (i,_) => made.insert i.name i
  let w := w.learn rest
  if more.isEmpty then return {w with rest := some rest, made} else
  let some kernel := w.env.kernel.adopt ⟨_,rest.env.kernel.log⟩ | throw "the parts do not have the same types"
  return {w with rest := some rest, made, env := w.env.reset kernel}

/-- Take the declaration `k` of the other modules, after everything that it needs. -/
partial def take (e : Elaborator) (k : String) : M Unit := do
  let w ← get
  if w.taken.fams.contains k || w.taken.consts.contains k then return
  let (some i,some rest) := (w.made.get? k,w.rest) | return
  let mine : Option FnEntry := match i with
    | .const _ _ (some _) => rest.fns.lookup k
    | _ => none
  if let some f := mine then
    if let some {state := .busy, ..} := w.fns.lookup k then failAt f.decl.pos (.needsItself (short k))
    let busy := {f with state := .busy}
    if w.fns.any (·.1 == k) then set (EntryState.install w k busy)
    else set {w with bySource := LoadIndex.joined _, fns := w.fns ++ [(k,busy)]}
  for x in i.needs do take e x
  -- 例えば head の引数の型にある some は正規化で消える。
  -- 元の具体化を同じ経路で核に渡してから、宣言そのものを移す。
  for x in rest.readDeps.getD k [] do take e x
  if let .const _ _ none := i then
    if let some f := rest.fns.lookup k then
      let w ← get
      discard <| e.demand f.decl.pos (if f.tps.isEmpty then k else (k.splitOn "[").head!) (f.tps.map fun (_,t) => fillRef w t)
  let w ← get
  let l : Linking := {out := w, names := w.taken, single := true}
  let l ← match i with
    | .data k share hole f _ => linkType rest e l k share hole f
    | .const k b body => linkTerm rest e l k b body
  let out := {l.out with taken := l.names}
  let some f := mine | set out
  let f := l.names.entry out f
  set {EntryState.install out k f with
    shapes := l.names.takeShapes out.defs k rest.shapes out.shapes}

/-- Whether the types that `ks` need refer to each other here as they do where
nothing is known of the holes. If `H` has a field of type `List[H]`, these are
one family of the kernel, and `List` at an unknown type is another. -/
def fits (rest : World) (ks : List String) : M Bool := do
  let w ← get
  let all := w.made.toList.map Prod.fst
  let needs := fun k => ((w.made.get? k).map Made.needs).getD []
  for x in Names.walk needs ks all do
    let some i := rest.insts.find? (·.family == x) | continue
    let ((there,_),_) ← (groupOf i.ref).run rest
    let (here,_) ← groupOf (fillRef w i.ref)
    if here.length != there.length then return false
  return true

private def markTaken (w : World) (key : String) (f : FnInfo) :=
  {w with bySource := ⟨_,rfl⟩, fns := w.fns.map fun (x,(old : FnEntry)) => (x,if x == key then {old with state := .done f} else old)}

private def markState (w : World) (key : String) (f : FnInfo) :=
  EntryState.change w key (.done f)

@[csimp] theorem markTaken_eq : @markTaken = @markState := by
  funext w key f
  have same : (fun (x,old) => (x,if x == key then {old with state := State.done f} else old)) =
      EntryState.put key (.done f) := by
    funext p; rcases p with ⟨x,e⟩
    simp only [EntryState.put]
    split <;> rfl
  unfold markTaken
  exact congrArg (fun fn => {w with bySource := ⟨_,rfl⟩, fns := w.fns.map fn}) same

/-- The function `key` of a module that fills nothing, as it was made there. At
types that only the filler has, it is made there with these unknown. Without a
result it has to be read again here. -/
def takeFn (e : Elaborator) (key base : String) (entry : FnEntry) : M (Option FnInfo) := do
  let w ← get
  let some rest := w.rest | return none
  if entry.decl.body.isNone || w.fillers.any fun (_,by_) => base.startsWith (by_ ++ ".") then return none
  let mut k := key
  let mut new : List String := []
  unless entry.tps.isEmpty do
    let unknown := w.types.filter fun (k,_) => !rest.types.any (·.1 == k)
    let types := rest.types ++ unknown.map fun (k,d,mods) => (k,{d with ctors := none},mods)
    let make : M FnInfo := e.demand entry.decl.pos base (entry.tps.map fun (_,t) => openRef w t)
    let (f,after) ← make.run {rest with types, typeBy := ⟨_,rfl⟩}
    k := f.key
    -- A call that computes leaves no trace in the term, but the source has it.
    new := (after.env.log.take (after.env.log.length-rest.env.log.length)).reverse.map (·.1.name)
    set (← w.beside after)
    unless ← fits after (k::new) do set w; return none
  -- What it takes apart may be one family here with what fills a hole in it.
  match ← attempt (for x in new ++ [k] do take e x) with
  | .ok _ => pure ()
  | .error m =>
    if ← fits (w.rest.getD rest) [k] then throw m
    return none
  let some {state := .done f, ..} := (← get).fns.lookup k | return none
  modify fun w => markTaken w key f
  return some f

end Surface
