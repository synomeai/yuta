import research.tests.KernelCases
import research.BatchAdmission
import research.ParameterizedRenaming

/-! UK-H26: do the two checkers decide alike? The production checker is
`Yuta.Term.Env.extend`, `Yuta.Term.declareData` and `Yuta.Metatheory.survey`; the other one is
`Yuta.Decision.Total`. Both see the environments that `yuta` builds, one declaration at a
time, and then the same declarations with one place changed.

`Built` has no unknown constants. To see what a wider `Built` would decide,
`assumed` states the evidence for the older declarations without a proof, so a
hole counts as a constant of its type. This file finds counterexamples; it
proves nothing. -/
namespace OneKernels
open Yuta.Term Yuta.Metatheory Yuta.Decision.Total
open KernelCases

axiom assumed (d : Env) : Ready d

def need {p : Prop} (h : Decidable p) (name : String) (next : p → Stop) : Stop :=
  match h with
  | .isTrue x => next x
  | .isFalse _ => some name

/-- As `need`, but a control run leaves out the condition `skip`: the
comparison must then find a difference. -/
def also {p : Prop} (skip : String) (h : Unit → Decidable p) (name : String) (next : Unit → Stop) : Stop :=
  if skip == name then next () else need (h ()) name fun _ => next ()

/-- A counted declaration that names a law which nothing counts. -/
def spoils (free : String → Bool) (e : Entry) : Bool :=
  !free e.name && (mentions free e.binding.ty ||
    (match e.source with | .definition t => mentions free t | _ => false))

/-- The conditions of `GlobalOK` one by one, with unknown constants and with
laws that nothing counts. -/
def partsM1 (skip : String) (free : String → Bool) (d : Env) (e : Entry) : Stop :=
  let v := assumed d
  let walked := project v (.nil : Formed d [])
  if skip != "name" && d.globals.any (·.name == e.name) then some "name" else
  if skip != "scope" && !fixedAt 0 e.binding.ty then some "scope" else
  let a := walked e.binding.ty
  match Yuta.Typing.asSort (v.toBasis.ready v.schema) .nil a.1 with
  | .no _ => some "type"
  | .yes i j =>
    also skip (fun _ => shareR v .nil e.binding (by rw [v.toBasis.typeOf]; exact ⟨i,j⟩)) "share" fun _ =>
    also skip (fun _ => Real.existsR (a.2 ⟨_,j⟩ false)) "type use" fun _ =>
    if skip != "free law" && spoils free e then some "free law" else
    match e.source with
    | .definition t =>
      let r := walked t
      match r.1 with
      | .no _ => some "body type"
      | .yes _ k _ =>
        also skip (fun _ => Yuta.Typing.against (cv := Yuta.Typing.Conversion.direct) (v.toBasis.ready v.schema) .nil ⟨i,j⟩ r.1) "body type" fun _ =>
        let use := r.2 ⟨_,k⟩ (!free e.name)
        if free e.name || skip == "capture" then need (Real.existsR use) "body use" fun _ => none
        else need (Real.satisfies use (test := CapturesOnlyReusable d.globals) fun _ => by unfold CapturesOnlyReusable; infer_instance) "body use" fun _ => none
    | _ => none

/-- `globalR` itself, wherever it applies to the declaration. -/
def stepM1 (skip : String) (free : String → Bool) (d : Env) (e : Entry) : Stop :=
  if skip == "" && !free e.name && !spoils free e && e.source matches .definition _ then
    match globalR (assumed d) e with
    | .isTrue _ => none
    | .isFalse _ => some ((partsM1 skip free d e).getD "global")
  else partsM1 skip free d e

def stepUK (free : String → Bool) (d : Env) (e : Entry) : Stop :=
  match surveyOne free d e with
  | .error m => some m
  | .ok _ => if fixedAt 0 e.binding.ty then none else some "unbound declaration variable"

def famM1 (p : Checked) (x : Fam) : Stop :=
  let (k,b,f) := x
  if (addFamily p k b f).isSome then none else some "family"

def askM1 (skip : String) (d : Env) (q : Request) (t : Expr) : Stop :=
  if skip == "budget" then need (Real.existsR (factorR (assumed d) q.ctx q.expected t)) "request" fun _ => none else
  need (decideRequest (assumed d) q t) "request" fun _ => none

/-- Compare on one environment. `n` changed copies are made of each declaration. -/
def compareEnv (skip : String) (ref : IO.Ref Tallies) (gen : IO.Ref StdGen) (label : String) (free : String → Bool) (d : Env) (n : Nat) : IO Unit := do
  let mut p : Checked := Yuta.Decision.Total.empty
  let mut pool : Array Expr := #[.univ 0]
  for f in d.families.reverse do
    let _ ← judge ref "family" true (fun _ => famUK p.val f) (fun _ => famM1 p f) fun _ => s!"{label} {f.1}\n{repr f.2.2}"
    for _ in List.range n do
      let g ← spin gen (changeFam pool f)
      if g != f then
        let _ ← judge ref "family*" false (fun _ => famUK p.val g) (fun _ => famM1 p g) fun _ => s!"{label} {g.1} {g.2.1}\n{repr g.2.2}"
    let some q := addFamily p f.1 f.2.1 f.2.2 | return
    p := q
    if f.2.2.indices.isEmpty then pool := pool.push (.fam f.1 [])
    for (r,j) in f.2.2.rows.zipIdx do if r.fields.isEmpty then pool := pool.push (.intro f.1 j [])
  let mut now := p.val
  for e in d.globals.reverse do
    let base := now
    let names := base.globals.map (·.name)
    let kind := match e.source with
      | .definition _ => if free e.name then "law, uncounted" else "definition"
      | _ => "unknown"
    let ok ← judge ref kind true (fun _ => stepUK free base e) (fun _ => stepM1 skip free base e) fun _ => s!"{label}\n{showEntry e}"
    let parts := match e.source with | .definition t => (subterms t).toArray | _ => #[]
    let terms := pool ++ parts
    let n := if (parts.size) ≤ 400 then n else 0
    for _ in List.range n do
      let g ← spin gen (changeEntry terms names e)
      if g != e then
        let _ ← judge ref (kind ++ "*") false (fun _ => stepUK free base g) (fun _ => stepM1 skip free base g) fun _ => s!"{label}\n{showEntry g}"
    if let .definition t := e.source then
      unless free e.name do
        for i in List.range (arity e.binding.ty t + 1) do
          if n == 0 then break
          let (q,t) := peel i [] e.binding.ty t
          let show_ := fun (q : Request) (t : Expr) => s!"{label} {e.name}\n  ctx {repr q.ctx}\n  ⊢ {repr t}\n  : {repr q.expected}"
          let _ ← judge ref "request" true (fun _ => askUK base q t) (fun _ => askM1 skip base q t) fun _ => show_ q t
          for _ in List.range n do
            let (r,u) ← spin gen (changeAsk terms names q t)
            let _ ← judge ref "request*" false (fun _ => askUK base r u) (fun _ => askM1 skip base r u) fun _ => show_ r u
    unless ok do return
    now := Incremental.push now e
    if n == 0 then continue
    -- Names of older constants, whatever their mode, and twice the same one.
    for m in modes do
      let old := {e with binding.mode := m}
      unless ← judge ref "alias" false (fun _ => stepUK free base old) (fun _ => stepM1 skip free base old) fun _ => s!"{label}\n{showEntry old}" do continue
      let here := Incremental.push base old
      let x := Expr.global e.name
      let a := e.binding.ty
      let two := Expr.sigma m m a (lift 1 a)
      let tries : List (Expr × Expr) := [(a,x),(two,.pack two x x),
        (.pi .many .index (.univ 0) (lift 1 a),.lam .many .index (.univ 0) x),
        (.pi .once .index (.univ 0) (lift 1 a),.lam .once .index (.univ 0) x)]
      for (ty,t) in tries do
        let _ ← judge ref "alias" false (fun _ => askUK here ⟨[],ty⟩ t) (fun _ => askM1 skip here ⟨[],ty⟩ t) fun _ => s!"{label} request\n  {repr t}\n{showEntry old}"
        for k in modes do
          for name in ["it",e.name] do
            let new : Entry := ⟨name,⟨k,ty⟩,.definition t⟩
            let _ ← judge ref "alias" false (fun _ => stepUK free here new) (fun _ => stepM1 skip free here new) fun _ => s!"{label}\n{showEntry new}\n{showEntry old}"

/-- The time of each definition: the production checker, then `Yuta.Decision.Total`. -/
def profile (free : String → Bool) (d : Env) : IO Unit := do
  let mut now := {d with globals := []}
  for e in d.globals.reverse do
    if let .definition t := e.source then
      let clock := fun (f : Unit → Bool) => do
        let t0 ← IO.monoNanosNow
        let b ← IO.lazyPure f
        let t1 ← IO.monoNanosNow
        return ((if b then "" else "refused after ") ++ s!"{(t1-t0)/1000}us")
      let base := now
      let uk ← clock fun _ => (stepUK free base e).isNone
      IO.print s!"{e.name} size {size t}: uk {uk}"
      (← IO.getStdout).flush
      let m1 ← clock fun _ => (stepM1 "" free base e).isNone
      IO.println s!", m1 {m1}"
      (← IO.getStdout).flush
    now := Incremental.push now e

def main (args : List String) : IO Unit := do
  let n :: seed :: dirs := args | throw (IO.userError "usage: one-kernels (CHANGES | profile) SEED [skip=CONDITION] DIR ...")
  let (skip,dirs) := match dirs with
    | x::xs => if x.startsWith "skip=" then ((x.drop 5).toString,xs) else ("",dirs)
    | [] => ("",[])
  let ref ← IO.mkRef ([] : Tallies)
  let gen ← IO.mkRef (mkStdGen seed.toNat!)
  let mut seen : List (List String × Env) := []
  let mut kinds : List (String × Nat) := []
  let add := fun (k : String) (xs : List (String × Nat)) => (k,(xs.lookup k).getD 0 + 1)::xs.filter (·.1 != k)
  for dir in dirs do
    let files : Array String := ((← System.FilePath.readDir dir).map (·.path.toString)).qsort fun a b => decide (a < b)
    let mods ← files.toList.mapM fun (p : String) => do return ((← IO.FS.readFile p,p) : String × String)
    match (mods.mapM fun ((s,p) : String × String) => Surface.parse p s) with
    | .error _ => kinds := add "not parsed" kinds
    | .ok ms => match environments ms.flatten with
      | .error _ => kinds := add "stopped before the kernel" kinds
      | .ok envs =>
        for (name,laws,d) in envs do
          if seen.contains (laws,d) then kinds := add "seen before" kinds; continue
          seen := (laws,d)::seen
          if n == "profile" then
            IO.println s!"{dir} {name}"
            profile (laws.contains ·) d
            continue
          let label := s!"{dir} {name}"
          let free := (laws.contains ·)
          let holes := d.globals.any fun e => !(e.source matches .definition _)
          let kind := (if holes then "with unknowns" else "closed") ++ if d.globals.any (free ·.name) then ", uncounted laws" else ""
          kinds := add kind kinds
          -- The entry points themselves, each from an empty environment.
          let _ ← judge ref s!"whole: {kind}" (!holes) (fun _ => said (survey free d))
            (fun _ => if Yuta.Decision.Total.audit d then none else some "audit") fun _ => label
          compareEnv skip ref gen label free d n.toNat!
  IO.println s!"environments: {kinds}"
  for (k,t) in (← ref.get).reverse do
    IO.println s!"{k}: {t.show}"
    for ((a,b),m) in t.why do IO.println s!"    {m}  {a} / {b}"

end OneKernels

def main := OneKernels.main
