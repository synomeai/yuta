import Yuta.Surface.Design

/-! Produce ordinary yuta terms. For an observation on an explicit finite
product the theorem mentions the actual operation. For source edits the
theorem is about the result table, which is linked to checked programs by
Study.minimal_iff. Keep the correspondence between keys and properties. -/
namespace Surface.Recheck.Design
open Minimal

structure Certificate (α : Type) where
  pool : List α
  plans : List (List α)
  source : String
  modules : List Spec
  checked : CheckedWorld build modules

private def comma := String.intercalate ", "
private def call (f : String) (args : List String) :=
  if args.isEmpty then f else f ++ "(" ++ comma args ++ ")"
private def casesOf (v : String) (args : List String) (arm : String → String) :=
  "match " ++ v ++ " { " ++ String.join (args.map fun x => x ++ " => " ++ arm x ++ "; ") ++ "}"

private def product : List Axis → List (List String)
  | [] => [[]]
  | a::as => let rest := product as; a.vals.flatMap fun v => rest.map (v::·)

private def tree (as : List Axis) (args : List String) (done : List String → String) : String :=
  match as,args with
  | a::tail,x::xs => casesOf x a.vals fun v => tree tail xs fun vs => done (v::vs)
  | _,_ => done []

private def flag (p : Bool) := if p then "Keep" else "Skip"
private def mask {α : Type} [DecidableEq α] (pool keep : List α) :=
  call "Mask" (pool.map fun x => flag (keep.contains x))

/-- The same dependent pair for every solution, including incomparable
solutions of different sizes. The negative part is indexed by membership. -/
private def emit {α β : Type} [DecidableEq α] (ms : List Spec) (prelude : String)
    (dims : List Axis) (rows : List β) (args : β → List String)
    (pool : List α) (test : β → α → Bool) (goal : β → Bool)
    (claim : List String → String) : Err (Certificate α) := do
  if ms.any (·.name == "Design") then throw "Design already in use"
  let plans := supports rows pool test goal
  let xs := (List.range dims.length).map fun i => "v" ++ toString i
  let ks := (List.range pool.length).map fun i => "K" ++ toString i
  let flags := (List.range pool.length).map fun i => "m" ++ toString i
  let bind := comma ((xs.zip dims).map fun (x,d) => x ++ ": " ++ d.ty)
  let project := fun s => "match c { " ++ call "Mask" flags ++ " => " ++ s ++ "; }"
  let has := project (casesOf "k" ks fun k => flags[ks.idxOf k]!)
  let drop := project (casesOf "k" ks fun k => call "Mask" (flags.set (ks.idxOf k) "Skip"))
  let table := rows.map fun r => (args r,r)
  unless table.map Prod.fst == product dims do throw "incomplete observation domain"
  let checks := (pool.zip ks).map fun (p,k) =>
    let eq := tree dims xs fun vs => flag ((table.lookup vs).any fun r => test r p)
    "allows(has(c," ++ k ++ ")," ++ eq ++ ")"
  let holds := checks.foldr (fun x y => call "both" [x,y]) "Keep"
  let header := "Spec Design {
    data Void { }
    data Flag { Skip; Keep; }
    data Key { " ++ String.join (ks.map (· ++ "; ")) ++ " }
    data Context { " ++ call "Mask" (pool.map fun _ => "Flag") ++ "; }
    " ++ prelude ++ "
    fn has(c: Context,k: Key): Flag { " ++ has ++ " }
    fn drop(c: Context,k: Key): Context { " ++ drop ++ " }
    fn allows(m: Flag,b: Flag): Flag { match m { Skip => Keep; Keep => b; } }
    fn both(a: Flag,b: Flag): Flag { match a { Skip => Skip; Keep => b; } }
    fn holds(c: Context," ++ bind ++ "): Flag { " ++ holds ++ " }
    "
  let req := fun c => call "holds" (c::xs) ++ " == Keep"
  let ty := "(c: Context, ((" ++ bind ++ ", h: " ++ req "c" ++ ") -> " ++ claim xs ++
    ", (k: Key, member: has(c,k) == Keep) -> (" ++ bind ++ ", " ++ req "drop(c,k)" ++
    ", (" ++ claim xs ++ ") -> Void)))"
  let mut decls := []
  for (keep,j) in plans.zipIdx do
    let safe := tree dims xs fun vs =>
      if (table.lookup vs).any goal then "refl" else "match h { }"
    let mut evidence := []
    for p in pool do
      if !keep.contains p then evidence := evidence ++ ["match member { }"]
      else
        let some bad := rows.find? (fun r => !goal r && keep.all (fun q => q == p || test r q))
          | throw "counterexample missing"
        evidence := evidence ++ ["(" ++ comma (args bad ++ ["refl","fn(e) { match e { } }"]) ++ ")"]
    let needs := casesOf "k" ks fun k => evidence[ks.idxOf k]!
    let term := "(" ++ mask pool keep ++ ", fn(" ++ comma (xs ++ ["h"]) ++ ") { " ++ safe ++
      " }, fn(k,member) { " ++ needs ++ " })"
    decls := decls ++ [s!"fn design{j}: " ++ ty ++ " { " ++ term ++ " }",
      s!"fn boundary{j}: Context " ++ "{ let (c,proofs) = design" ++ toString j ++ "; c }"]
  let code := header ++ String.intercalate "\n    " decls ++ "\n}"
  let generated ← parse "design" code
  let checked := release (← certify build (ms ++ generated))
  for (keep,j) in plans.zipIdx do
    let out ← checked.run s!"Design.boundary{j}" []
    unless out == mask pool keep do throw s!"wrong projection {out}"
  return ⟨pool,plans,code,ms ++ generated,checked⟩

/-- Build a self-contained certificate about the table of actual edits.
Each constructor E_i denotes samples[i].edit, including retained bodies. -/
def Study.certificate {old ms} {a : Session old ms} {q} (d : Study a q) :
    Err (Certificate Premise) := do
  let rows := d.samples.zipIdx
  let name := fun (i : Nat) => "E" ++ toString i
  let names := rows.map fun (_,i) => name i
  let note := fun (msg : String) => "// " ++ msg.replace "\n" "\n    // " ++ "\n    "
  let explain := note s!"goals = {reprStr q.goals}" ++ String.join (
    (q.pool.eraseDups.zipIdx.map fun (p,i) => note s!"K{i} = {reprStr p}") ++
    (rows.map fun (s,i) => note s!"E{i} = {reprStr s.edit}"))
  let pre := explain ++ "data Edit { " ++ String.join (names.map (· ++ "; ")) ++ " }\n    " ++
    "fn goal(e: Edit): Flag { " ++ casesOf "e" names (fun x =>
      flag ((d.samples[names.idxOf x]?).any (Sample.passes q))) ++ " }"
  let output ← emit [] pre [⟨"Edit",names⟩] rows (fun (_,i) => [name i]) q.pool.eraseDups
    (fun (s,_) => s.holds) (fun (s,_) => s.passes q) (fun xs => call "goal" xs ++ " == Keep")
  unless output.plans == boundaries q d.samples do throw "property order changed"
  -- Check the emitted truth table against the observations. A singleton
  -- mask inspects one property independently of the selected solutions.
  for (s,i) in rows do
    let out ← output.checked.run "Design.goal" [name i]
    unless out == flag (s.passes q) do throw s!"wrong goal for edit {i}"
    for p in output.pool do
      let holds ← output.checked.run "Design.holds" [mask output.pool [p],name i]
      unless holds == flag (s.holds p) do throw s!"wrong property at edit {i}"
  return output

/-- Direct certificates over finite arguments: each candidate is agreement
with one argument of the reference call. -/
def buildPlans {old ms} (a : Session old ms) (key : String) (base : List String) :
    Err (Certificate Nat) := do
  let some e := a.world.fns.lookup key | throw "missing function"
  let .done f := e.state | throw "missing derivation"
  unless f.key == key && !f.law && !base.isEmpty && f.names.length == base.length do throw "bad observation"
  let mut t := f.ty
  let mut dims := []
  for x in base do
    let .pi _ _ ty b := t | throw "missing binder"
    let dim ← axis a.world ty
    unless dim.vals.contains x do throw "invalid reference input"
    dims := dims ++ [dim]
    t := b
  let goal ← a.checked.run key base
  let vs := (← axis a.world t).vals
  let rows ← (product dims).mapM fun xs => do
    let out ← a.checked.run key xs
    unless vs.contains out do throw "unreadable answer"
    return (xs,out == goal)
  let test := fun (r : List String × Bool) (i : Nat) => r.1[i]? == base[i]?
  emit ms ("use " ++ (key.splitOn ".").headD "" ++ ";") dims rows Prod.fst
    (List.range dims.length) test Prod.snd (fun xs => call key xs ++ " == " ++ call key base)

end Surface.Recheck.Design
