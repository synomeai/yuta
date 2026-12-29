import Yuta.Surface.Conflict

/-! Comparing two Specs. A Spec `a` gives everything that a Spec `b` asks for
when the laws of `b` follow from the laws of `a`, for whatever fills `a`. Put
side by side, the two share every function that they declare alike, so what is
left of `b` is a Spec whose only holes are laws. A Proof of it settles the
question one way, and an Impl of `a` that breaks one of its laws settles it the
other way. Neither has to be found.

The question is about the same operations under the laws of both. It is not
whether the source of an Impl can be moved: `fn f { g }` is another function
where `g` is, so `Versions.changed` and `importsChanged` name what may matter. -/
namespace Surface

inductive Verdict where
  /-- With the modules that prove it. -/
  | follows (proof : List Module)
  /-- A checked contradiction at the displayed input in the joint world.
  `fits` describes only whether the operations can be read unchanged in b. -/
  | fails (law input : String) (model : List Module) (fits : Bool)
  /-- Different closed results, without a certificate to display. -/
  | separated
  /-- What is still to be proved. -/
  | unsettled (asked : List Module)
  /-- A function or type of the second Spec that the first one does not have. -/
  | lacks (name : String)

private def openLaws (ms : List Module) : List String :=
  ms.flatMap fun m => m.items.filterMap fun | .fn d => if d.law && d.body.isNone then some (m.name ++ "." ++ d.name) else none | _ => none

/-- The second Spec over the holes of the first. -/
def asks (v : Versions) : Err Unit := do
  for m in v.new do for i in m.items do
    match i with
    | .fn d => if d.body.isNone && !d.law then fail d.pos s!"the Specs do not both have {original d.name} with this type"
    | .data d => if d.ctors.isNone then fail d.pos s!"the Specs do not both have the type {original d.name}"
    | _ => pure ()

/-- An open function or type of `v.new` with no counterpart of its name. Whatever
fills the first Spec says nothing about it. -/
private def lacking (v : Versions) (a : List Module) : Option String :=
  v.new.findSome? fun m => (a.find? fun n => second n.name == m.name).bind fun n => m.items.findSome? fun i =>
    let left := match i with
      | .fn d => d.body.isNone && !d.law
      | .data d => d.ctors.isNone
      | _ => false
    if left && !n.items.any (second ·.name == i.name) then some (original i.name) else none

/-- Check a program in which the holes of the first Spec stay unknown. -/
private def look (v : Versions) (all : List Module) : Err Built := do
  let b ← allAtOnce all
  return {b with owed := Requirements.remaining (Requirements.delegated fun key =>
    v.old.any fun m => key.startsWith (m.name ++ ".")) b.owed}

/-- Ways to fill `a`: the given one, or some that the search finds. -/
private def models (a : List Module) (plan : Plan) : List (List Module) :=
  let mine := a.filter (·.of.isSome)
  if !mine.isEmpty then (if (certify build a).isOk then [mine] else []) else
  (fillSpecs a 12 plan).1.map fun f => f.program.filter (·.of.isSome)

/-- What `model` gives without its proofs, which are about the first Spec. A
hole counts by what it is, not by the kind of module that fills it. -/
private def operations (model : List Module) : List Module :=
  (model.map fun m => {m with items := m.items.filter fun | .fn d => !d.law | _ => true}).filter fun m =>
    m.role == .impl || m.items.any fun i => !(i matches .use ..)

/-- Compare checked definitions, including the definitions behind every
reference. Kernel.view follows the declaration order all the way to assumptions.
Explicit families retain their checked shapes and parameters. -/
def alike (ms : List Module) (w w' : World) : Bool :=
  let own := fun (k : String) => ms.any fun m => k.startsWith (m.name ++ ".")
  let (d,d') := (w.env.kernel,w'.env.kernel)
  let meaning := fun (d : Kernel) t => d.explicit (d.view.act t)
  let same := fun (s t : UK2.Expr) =>
    let (x,y) := (meaning d s,meaning d' t)
    x == y && (d.close [x]).all fun k => d.open_.get? k == d'.open_.get? k
  (d'.bodies.toList.all fun (k,t) => !own k || (d.bodies.get? k).any fun s => same s t) &&
  d'.needs.toList.all fun (k,n) => !own k || (d.needs.get? k).any fun m =>
    m.name == n.name && m.args == n.args && m.types == n.types

/-- Read the operations alone to decide the portability note. No observation
or counterexample is taken from this reading. -/
private def portable (model b : List Module) (w : World) : Bool :=
  let mine := operations model
  let there := interface b
  !mine.any (fun m => there.any (·.name == m.name)) &&
    (build (there ++ mine)).toOption.any fun r => alike mine w r.world

/-- Modules whose Specs are finished. With a hole in a body, or a proof that is
still to be read again, a Spec says nothing yet that could be compared. The
modules that fill them may be unfinished. -/
structure Stated extends Readable build where
  specs : CheckedWorld build (interface modules)

def toCompare (all : List Module) : Err Stated := do
  let r ← readable build all
  return {r with specs := release (← certify build (interface r.modules))}

/-- Whether whatever fills `a` keeps the laws of `b`. `proofs` may prove some. -/
def follows (a b : Stated) (proofs : List Module) (plan : Plan) : Err Verdict := do
  let v ← sideBySide a.toReadable b.toReadable true
  if let some x := lacking v a.modules then return .lacks x
  asks v
  let laws := openLaws v.new
  if laws.isEmpty then return .follows []
  -- What fills the first Spec here would be one Impl of it, not whatever fills it.
  unfilled v.old proofs "must stay unknown while the Specs are compared"
  let mut other := none
  for model in models a.modules plan do
    -- Even a Proof with no definitions may carry imports for another part.
    -- Check and print exactly the same modules.
    let m := model.filter fun part => part.role != .proof || !part.items.isEmpty ||
      part.via.isSome || model.any fun n => (importsOf model n.name).contains part.name
    let some joint := (allAtOnce (v.all ++ m)).toOption | continue
    let some found := counterexample joint.world laws | continue
    let whole := v.old ++ m
    unless (openHoles whole).isEmpty do continue
    let .ok checked := certify build whole | continue
    let some (k,x) := found | do
      other := other.or (some Verdict.separated)
      continue
    let law := ".".intercalate ((k.splitOn ".").map original)
    if portable m b.modules checked.val.world then return .fails law x m true
    other := some (.fails law x m false)
  if let some verdict := other then return verdict
  let start := oneName (v.all ++ proofs)
  unless (openHoles start).any fun h => laws.contains h.2 do
    discard <| certify (look v) start
    return .follows proofs
  let more ← outline start fun m => v.new.any (·.name == m.name)
  let (found,_) ← fillHoles start more 1 {plan with look := look v} (look v)
  match found with
  | f::_ => return .follows (f.program.filter (·.of.any fun s => v.new.any (·.name == s)))
  | [] => return .unsettled v.new

/-- The holes of `all` alone, and what they are written with. -/
private def holesOnly (all : List Module) : List Module :=
  let near := (all.filter (·.role == .spec)).flatMap (visible all)
  interface (all.filter fun m => near.contains m.name)

/-- Every look checks all of it again. -/
private def looks (all : List Module) : Nat :=
  max 20 (min 150 (120000 / (400 + (all.map fun m => m.text.length).sum)))

/-- Closed terms of a type, the smaller ones first: constructors where the type
shows them, and the operations of the Specs where it is hidden. -/
private partial def closed (all : List Module) (depth : Nat) (t : Syn) : List Syn :=
  match depth,t with
  | n+1,.name _ x [] => (all.flatMap fun m => m.items.flatMap fun
    | .data d => if d.name != x || !d.tparams.isEmpty || !d.indices.isEmpty then [] else match d.ctors with
      | some cs => cs.flatMap fun c => from_ n c.name c.fields
      | none => all.flatMap fun m => m.items.flatMap fun
        | .fn f => if !f.law && f.body.isNone && f.tparams.isEmpty && f.out.any (·.text == x) then from_ n f.name f.params else []
        | _ => []
    | _ => []) |> fun ts => (ts.mergeSort fun a b => size a ≤ size b).take 12
  | _,_ => []
where
  from_ (n : Nat) (f : String) (ps : List Param) : List Syn :=
    let rows := ps.foldr (fun p rest => (p.ty.elim [] (closed all n ·)).flatMap fun a => rest.map (a :: ·)) [[]]
    rows.map fun xs => if xs.isEmpty then .name {} f [] else .call {} (.name {} f []) xs
  size : Syn → Nat
    | .call _ _ xs => 1 + (xs.map size).sum
    | _ => 1

/-- Different by constructors alone, whatever the operations do. -/
private partial def unlike : Syn → Syn → Bool
  | .call _ f xs,.call _ g ys => up f && up g && (f.text != g.text || (xs.zip ys).any fun (x,y) => unlike x y)
  | .call _ f _,.name _ g _ | .name _ g _,.call _ f _ => up f && isUpper g
  | .name _ f _,.name _ g _ => isUpper f && isUpper g && f != g
  | _,_ => false
where up : Syn → Bool | .name _ f _ => isUpper f | _ => false

/-- Answers of a function that differ from each other. -/
private def answers (all : List Module) (f : String) : List Syn :=
  let outs := all.flatMap fun m => m.items.filterMap fun | .fn d => if d.name == f && !d.law && d.tparams.isEmpty then d.out else none | _ => none
  (outs.take 1).flatMap fun t => (closed all 3 t).foldl (fun vs v => if vs.all (unlike v) then vs ++ [v] else vs) []

/-- `Γ, o == v`, as a law of the module `m`. -/
private def with_ (all : List Module) (m : String) (o v : Syn) : List Module := all.map fun n => if n.name != m then n else
  {n with items := n.items ++ [.fn {pos := {file := "search", line := 1, col := 200000}, name := "answer_", law := true, out := some (.same {} o v), body := none}]}

private def argsOf (all : List Module) (ps : List Param) : List (List Syn) :=
  ps.foldr (fun p rest => (p.ty.elim [] (closed all 2 ·)).flatMap fun a => rest.map (a :: ·)) [[]]

/-- Whether something fills `less` and gives another answer than the law `d`
of `m` at one of its smallest inputs. -/
private def broken (less : List Module) (m : Module) (d : FnDecl) (plan : Plan)
    (confirm : List Module → Bool) : Bool :=
  match d.tparams,d.out with
  | [],some (.same _ (.call _ (.name _ f []) xs) v) => try_ f (some xs) v
  | [],some (.same _ (.name _ f []) v) => try_ f none v
  | _,_ => false
where
  try_ (f : String) (xs : Option (List Syn)) (v : Syn) : Bool :=
    ((argsOf less d.params).take 2).any fun args =>
      let by_ := (d.params.map (·.name)).zip args
      let put := fun e => by_.foldl (fun e (x,a) => (instead x a e)) e
      let o := match xs with | some xs => Syn.call {} (.name {} f []) (xs.map put) | none => .name {} f []
      let v := put v
      ((answers less f).filter (unlike v)).take 3 |>.any fun w =>
        -- An extra equation guides the search only. Remove its proof and
        -- check the resulting model against the original law in both Specs.
        (fillSpecs (with_ less m.name o w) 1 plan).1.any fun found =>
          let model := (found.program.filter (·.of.isSome)).map fun part =>
            if part.of != some m.name then part else {part with items := part.items.filter (·.name != "answer_")}
          !model.isEmpty && confirm (less ++ model)
  instead (x : String) (a : Syn) (e : Syn) : Syn := (swap (fun | .name _ y [] => if x == y then some a else none | _ => none) e).getD e

/-- What the other laws say about each law. -/
structure Overlap where
  /-- Laws that the others prove, each with the laws that its proof uses, and the proof. -/
  extra : List (String × List String × String) := []
  /-- Laws that some Impl of the others breaks. -/
  needed : List String := []
  /-- Neither was found. -/
  open_ : List String := []

/-- Compare `Γ` without a law with `Γ`. A law that follows stays out, so that
all of those can go at once, and the others are judged without them. -/
def overlap (all : List Module) : Overlap := Id.run do
  let specs := all.filter (·.role == .spec)
  let mut now := holesOnly all
  let left := looks now
  let compared := fun (a b : List Module) => do follows (← toCompare a) (← toCompare b) [] {left}
  let mut out : Overlap := {}
  -- What was added last is the likelier addition.
  for l in ((openLaws specs).filter ((openHoles all).map Prod.snd).contains).reverse do
    let less := now.map fun m => {m with items := m.items.filter fun i => m.name ++ "." ++ i.name != l}
    match compared less now with
    | .ok (.follows ps@(_::_)) =>
      -- The comparison calls the law `l@2`.
      let bodies := (ps.flatMap fun m => m.items.filterMap fun | .fn d => d.body | _ => none).map
        (Syn.map (fun x => if x == second (short l) then short l else x) .hole)
      let laws := (openLaws less).filter fun k => bodies.any fun b => (b.refs []).contains (short k)
      out := {out with extra := out.extra ++ [(l,laws,", ".intercalate (bodies.map (·.body)))]}
      now := less
    | .ok (.fails ..) => out := {out with needed := l::out.needed}
    | _ =>
      let other := now.any fun m => m.items.any fun
        | .fn d => m.name ++ "." ++ d.name == l && broken less m d {left} fun candidate =>
          (compared candidate now matches .ok (.fails ..))
        | _ => false
      out := if other then {out with needed := l::out.needed} else {out with open_ := l::out.open_}
  return out

/-- What the laws leave to whoever fills the holes. -/
structure Choices where
  /-- An observation, and two answers that both keep the laws. -/
  free : List (String × String × String) := []
  /-- Functions, with the observations that have one answer. -/
  fixed : List (String × List String) := []
  /-- Observations, or functions with none to try, where neither was found. -/
  open_ : List String := []

/-- What a call of the function `key` comes to, where everything is filled. -/
private def answer (w : World) (mods : List String) (key : String) (o : Syn) : Option Syn := do
  let .done f := (← w.fns.lookup key).state | none
  let (_,t) ← spine f.names.length f.ty
  let (e,w) ← ((check {mods, live := false} o t).run w).toOption
  guard (w.env.constant "#observation" .index t e).isOk
  Conflict.quote w (← Conflict.norm w e)

/-- Compare `Γ` with `Γ, o == v` for observations `o` and answers `v`. When the
second can be filled for two answers that differ, `Γ` does not say which. When
it follows from `Γ`, that is the answer. A value of a hidden type is no answer:
only what the operations tell about it is. `filled` is `all` with its holes filled
in some way. -/
def choices (all filled : List Module) : Choices := Id.run do
  let now := holesOnly all
  let plan : Plan := {left := looks now}
  let some seen := (allAtOnce filled).toOption | return {}
  let mods := filled.map Module.name
  let shown := now.flatMap fun m => m.items.flatMap fun | .data d => (d.ctors.getD []).map (·.name) | _ => []
  let mut out : Choices := {}
  for m in now do
    if m.role != .spec then continue
    for i in m.items do
      let .fn d := i | continue
      if d.law || d.body.isSome then continue
      -- What a value of a hidden type is, nobody sees.
      if d.out.any fun t => now.any fun n => n.items.any fun | .data h => h.ctors.isNone && (match t with | .name _ x _ | .call _ (.name _ x _) _ => x == h.name | _ => false) | _ => false then continue
      let answers := answers now d.name
      let tried := (argsOf now d.params).map fun xs => if xs.isEmpty then Syn.name {} d.name [] else .call {} (.name {} d.name []) xs
      if answers.length < 2 || tried.isEmpty then
        out := {out with open_ := out.open_ ++ [d.name]}
        continue
      let mut fixed := []
      let mut free := none
      let mut unknown := []
      for o in (tried.mergeSort fun a b => a.text.length ≤ b.text.length).take 4 do
        if free.isSome then break
        -- One answer is what the Impl found first gives.
        let given := answer seen.world mods (m.name ++ "." ++ d.name) o
        -- Unless it names what only that Impl has.
        let spelled := given.filter fun v => (v.refs []).all fun x => !isUpper x || shown.contains x
        let (near,far) := answers.partition fun v => !given.any (unlike v)
        let mut can := spelled.toList
        for v in (if spelled.isSome then far else near ++ far).take 4 do
          if can.length < 2 && !(fillSpecs (with_ now m.name o v) 1 plan).1.isEmpty then can := can ++ [v]
        match can with
        | v::w::_ => free := some (o.text,v.text,w.text)
        | [v] =>
          let question : Module := {pos := {}, role := .spec, name := "Question_", items := [.use {} m.name]}
          let claim : Module := {pos := {file := "search", line := 1}, role := .proof, name := "Answer_", of := some question.name, items := [.use {} m.name
            ,.fn {pos := {file := "search", line := 2}, name := "answer_", law := true, out := some (.same {} o v), body := some (.hole {file := "search", line := 3} "answer")}]}
          let shown := match fillHoles now [question,claim] 1 {plan with look := allAtOnce} with | .ok (_::_,_) => true | _ => false
          -- Of values that can all be listed, the others may each be impossible.
          let listed := now.any fun n => n.items.any fun | .data t => t.ctors.any (·.any fun c => c.name == v.text) && t.ctors.any fun cs => cs.all (·.fields.isEmpty) && cs.length == answers.length | _ => false
          let ruled := listed && far.all fun w => match contradiction (with_ now m.name o w) 1 2 plan.left with | .ok (some _) => true | _ => false
          if shown || ruled then fixed := fixed ++ [s!"{o.text} == {v.text}"] else unknown := unknown ++ [o.text]
        | [] => unknown := unknown ++ [o.text]
      -- One open answer is enough to say; the others often follow from it.
      if let some f := free then out := {out with free := out.free ++ [f]} else
      unless fixed.isEmpty do out := {out with fixed := out.fixed ++ [(m.name ++ "." ++ d.name,fixed)]}
      out := {out with open_ := out.open_ ++ unknown}
  return out

end Surface
