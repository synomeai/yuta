import Yuta.Surface.Search

/-! Comparing two Specs. A Spec `a` gives everything that a Spec `b` asks for
when the laws of `b` follow from the laws of `a`, for whatever fills `a`. Put
side by side, the two share every function that they declare alike, so what is
left of `b` is a Spec whose only holes are laws. A Proof of it settles the
question one way, and an Impl of `a` that breaks one of its laws settles it the
other way. Neither has to be found. -/
namespace Surface

inductive Verdict where
  /-- With the modules that prove it. -/
  | follows (proof : List Module)
  /-- A law, an input for which it is false, and an Impl of the first Spec. -/
  | fails (law input : String) (model : List Module)
  /-- What is still to be proved. -/
  | unsettled (asked : List Module)

private def openLaws (ms : List Module) : List String :=
  ms.flatMap fun m => m.items.filterMap fun | .fn d => if d.law && d.body.isNone then some (m.name ++ "." ++ d.name) else none | _ => none

/-- The second Spec over the holes of the first. -/
def asks (a b : List Module) : Err Versions := do
  let v ← sideBySide (interface a) (interface b) true
  for m in v.new do for i in m.items do
    match i with
    | .fn d => if d.body.isNone && !d.law then fail d.pos s!"the Specs do not both have {d.name.dropEnd 1} with this type"
    | .data d => if d.ctors.isNone then fail d.pos s!"the Specs do not both have the type {d.name.dropEnd 1}"
    | _ => pure ()
  return v

/-- Check a program in which the holes of the first Spec stay unknown. -/
private def look (v : Versions) (all : List Module) : Err Built := do
  let b ← allAtOnce all
  return {b with owed := Requirements.remaining (Requirements.delegated fun key =>
    v.old.any fun m => key.startsWith (m.name ++ ".")) b.owed}

/-- Ways to fill `a`: the given one, or some that the search finds. -/
private def models (a : List Module) (plan : Plan) : List (List Module) :=
  let mine := a.filter (·.of.isSome)
  if !mine.isEmpty then (if (accept a).isOk then [mine] else []) else
  match outline a >>= fun more => fillHoles (a ++ more) 12 plan with
  | .ok (found,_) => found.map fun f => f.program.filter (·.of.isSome)
  | .error _ => []

/-- Whether whatever fills `a` keeps the laws of `b`. `proofs` may prove some. -/
def follows (a b proofs : List Module) (plan : Plan) : Err Verdict := do
  let v ← asks a b
  let laws := openLaws v.new
  if laws.isEmpty then return .follows []
  for m in models a plan do
    if let .ok b := allAtOnce (v.all ++ m) then
      if let (k,x)::_ := refuted b.world laws.contains then
        return .fails ((k.splitOn ".").getLast!.dropEnd 1).toString x m
  -- What fills the first Spec here would be one Impl of it, not whatever fills it.
  unfilled v.old proofs "must stay unknown while the Specs are compared"
  let start := oneName (v.all ++ proofs)
  unless (openHoles start).any fun h => laws.contains h.2 do
    discard <| certify (look v) start
    return .follows proofs
  let more ← outline start fun m => v.new.any (·.name == m.name)
  let (found,_) ← fillHoles (start ++ more) 1 {plan with look := look v} (look v)
  match found with
  | f::_ => return .follows (f.program.filter (·.of.any fun s => v.new.any (·.name == s)))
  | [] => return .unsettled v.new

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
  let near := specs.flatMap (visible all)
  let mut now := interface (all.filter fun m => near.contains m.name)
  -- Every look checks all of it again.
  let left := max 20 (min 150 (120000 / (400 + (now.map fun m => m.text.length).sum)))
  let mut out : Overlap := {}
  -- What was added last is the likelier addition.
  for l in ((openLaws specs).filter ((openHoles all).map Prod.snd).contains).reverse do
    let less := now.map fun m => {m with items := m.items.filter fun i => m.name ++ "." ++ i.name != l}
    match follows less now [] {left} with
    | .ok (.follows ps@(_::_)) =>
      -- The comparison calls the law `l'`.
      let bodies := (ps.flatMap fun m => m.items.filterMap fun | .fn d => d.body | _ => none).map
        (Syn.map (fun x => if x == prime (short l) then short l else x) .hole)
      let laws := (openLaws less).filter fun k => bodies.any fun b => (b.refs []).contains (short k)
      out := {out with extra := out.extra ++ [(l,laws,", ".intercalate (bodies.map (·.body)))]}
      now := less
    | .ok (.fails ..) => out := {out with needed := l::out.needed}
    | _ => out := {out with open_ := l::out.open_}
  return out

end Surface
