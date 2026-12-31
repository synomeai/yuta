import research.tests.KernelCases
import research.ParameterizedUnfolding

/-! UK-H27: does the checker for the new declarations decide as the kernel?
The environments that `yuta` builds are read as columns: a hidden type stays a
family without constructors, a law that nothing counts is a constant of mode
`index`, and a definition is a constant with a body. Then the same declarations
are compared with one place changed. `ready` states the evidence for a changed
prefix without a proof. This file finds counterexamples; it proves nothing. -/
namespace ColumnKernels
open Yuta.Term Yuta.Metatheory
open Yuta.Typing (Column Slot Decl Built)
open KernelCases

axiom ready (c : Column) : c.Ready
axiom declared (c : Column) : Yuta.Typing.Declared c.sig

def slot (free : String → Bool) (e : Entry) : Slot :=
  {name := e.name, binding := if free e.name then .index e.binding.ty else e.binding,
   body := match e.source with | .definition t => some t | _ => none}

def stepM1 (free : String → Bool) (c : Column) (e : Entry) : Stop :=
  match Yuta.Typing.constR (ready c) (slot free e) with
  | .isTrue _ => none
  | .isFalse _ => some "constant"

/-- The kernel, with two rules of the column written out: a constant of mode
`index` consumes nothing, and a law that nothing counts has that mode. -/
def stepUK (free : String → Bool) (d : Env) (e : Entry) : Stop :=
  let e := if free e.name then {e with binding.mode := .index} else e
  let free := fun k => free k || (k == e.name && e.binding.mode == .index)
  match surveyOne free d e with
  | .error m => some m
  | .ok _ => if fixedAt 0 e.binding.ty then none else some "unbound declaration variable"

def decl (x : Fam) : Decl := ⟨x.1,0,if x.2.1 then some [] else none,x.2.2⟩

def famM1 (c : Column) (x : Fam) : Stop :=
  match Yuta.Typing.familyR (declared c) (ready c) (decl x) with
  | .isTrue _ => none
  | .isFalse _ => some "family"

/-- The whole environment, with the evidence of `Built`. -/
def wholeM1 (free : String → Bool) (d : Env) : Stop :=
  let items := d.families.reverse.map (Yuta.Typing.Item.data ∘ decl) ++ d.globals.reverse.map (Yuta.Typing.Item.const ∘ slot free)
  if (Yuta.Typing.acceptAll items).isSome then none else some "column"

def askM1 (c : Column) (q : Request) (t : Expr) : Stop :=
  match Yuta.Typing.requestR (ready c) q t with
  | .isTrue _ => none
  | .isFalse _ => some "request"

/-- The kernel does not compare a name with its body. Where only that was in
the way, it must accept the same declaration with the bodies in place. -/
def unfolded (c : Column) (uk : Expr → Expr → Stop) (a t : Expr) : Stop :=
  match uk a t with
  | none => none
  | some m => if m.startsWith "type mismatch" then uk (c.view.act a) (c.view.act t) else some m

def entryUK (free : String → Bool) (c : Column) (d : Env) (e : Entry) : Stop :=
  match e.source with
  | .definition t => unfolded c (fun a t => stepUK free d {e with binding.ty := a, source := .definition t}) e.binding.ty t
  | _ => stepUK free d e

/-- Compare on one environment. `n` changed copies are made of each declaration. -/
def compareEnv (ref : IO.Ref Tallies) (gen : IO.Ref StdGen) (label : String) (free : String → Bool) (d : Env) (n : Nat) : IO Unit := do
  let mut p : Env := {}
  let mut c : Column := {}
  let mut pool : Array Expr := #[.univ 0]
  for f in d.families.reverse do
    let _ ← judge ref "family" true (fun _ => famUK p f) (fun _ => famM1 c f) fun _ => s!"{label} {f.1}\n{repr f.2.2}"
    for _ in List.range n do
      let g ← spin gen (changeFam pool f)
      if g != f then
        let _ ← judge ref "family*" false (fun _ => famUK p g) (fun _ => famM1 c g) fun _ => s!"{label} {g.1} {g.2.1}\n{repr g.2.2}"
    p := {p with families := f::p.families, data := if f.2.1 then f.1::p.data else p.data}
    c := c.push (.data (decl f))
    if f.2.2.indices.isEmpty then pool := pool.push (.fam f.1 [])
    for (r,j) in f.2.2.rows.zipIdx do if r.fields.isEmpty then pool := pool.push (.intro f.1 j [])
  let mut now := p
  for e in d.globals.reverse do
    let base := now
    let here' := c
    let names := base.globals.map (·.name)
    let kind := match e.source with
      | .definition _ => if free e.name then "law, uncounted" else "definition"
      | _ => "unknown"
    let ok ← judge ref kind true (fun _ => stepUK free base e) (fun _ => stepM1 free here' e) fun _ => s!"{label}\n{showEntry e}"
    let parts := match e.source with | .definition t => (subterms t).toArray | _ => #[]
    let terms := pool ++ parts
    let n := if (parts.size) ≤ 400 then n else 0
    for _ in List.range n do
      let g ← spin gen (changeEntry terms names e)
      if g != e then
        let _ ← judge ref (kind ++ "*") false (fun _ => entryUK free here' base g) (fun _ => stepM1 free here' g) fun _ => s!"{label}\n{showEntry g}"
    if let .definition t := e.source then
      unless free e.name do
        for i in List.range (arity e.binding.ty t + 1) do
          if n == 0 then break
          let (q,t) := peel i [] e.binding.ty t
          let show_ := fun (q : Request) (t : Expr) => s!"{label} {e.name}\n  ctx {repr q.ctx}\n  ⊢ {repr t}\n  : {repr q.expected}"
          let _ ← judge ref "request" true (fun _ => askUK base q t) (fun _ => askM1 here' q t) fun _ => show_ q t
          for _ in List.range n do
            let (r,u) ← spin gen (changeAsk terms names q t)
            let _ ← judge ref "request*" false (fun _ => unfolded here' (fun a t => askUK base ⟨r.ctx,a⟩ t) r.expected u) (fun _ => askM1 here' r u) fun _ => show_ r u
    unless ok do return
    now := {now with globals := e::now.globals}
    c := c.push (.const (slot free e))
    if n == 0 then continue
    -- Names of older constants, whatever their mode, and twice the same one.
    for m in modes do
      let old := {e with binding.mode := m}
      unless ← judge ref "alias" false (fun _ => stepUK free base old) (fun _ => stepM1 free here' old) fun _ => s!"{label}\n{showEntry old}" do continue
      let here := {base with globals := old::base.globals}
      let there := here'.push (.const (slot free old))
      let x := Expr.global e.name
      let a := e.binding.ty
      let two := Expr.sigma m m a (lift 1 a)
      let tries : List (Expr × Expr) := [(a,x),(two,.pack two x x),
        (.pi .many .index (.univ 0) (lift 1 a),.lam .many .index (.univ 0) x),
        (.pi .once .index (.univ 0) (lift 1 a),.lam .once .index (.univ 0) x)]
      for (ty,t) in tries do
        let _ ← judge ref "alias" false (fun _ => askUK here ⟨[],ty⟩ t) (fun _ => askM1 there ⟨[],ty⟩ t) fun _ => s!"{label} request\n  {repr t}\n{showEntry old}"
        for k in modes do
          for name in ["it",e.name] do
            let new : Entry := ⟨name,⟨k,ty⟩,.definition t⟩
            let _ ← judge ref "alias" false (fun _ => stepUK free here new) (fun _ => stepM1 free there new) fun _ => s!"{label}\n{showEntry new}\n{showEntry old}"

/-- The time of each definition: the production checker, then the column checker. -/
def profile (free : String → Bool) (d : Env) : IO Unit := do
  let mut now := {d with globals := []}
  let mut c : Column := d.families.reverse.foldl (fun c f => c.push (.data (decl f))) {}
  for e in d.globals.reverse do
    if let .definition t := e.source then
      let clock := fun (f : Unit → Bool) => do
        let t0 ← IO.monoNanosNow
        let b ← IO.lazyPure f
        let t1 ← IO.monoNanosNow
        return ((if b then "" else "refused after ") ++ s!"{(t1-t0)/1000}us")
      let base := now
      let col := c
      let uk ← clock fun _ => (stepUK free base e).isNone
      IO.print s!"{e.name} size {size t}: uk {uk}"
      (← IO.getStdout).flush
      let m1 ← clock fun _ => (stepM1 free col e).isNone
      IO.println s!", m1 {m1}"
      (← IO.getStdout).flush
    now := {now with globals := e::now.globals}
    c := c.push (.const (slot free e))

def main (args : List String) : IO Unit := do
  let n :: seed :: dirs := args | throw (IO.userError "usage: column-kernels (CHANGES | profile) SEED DIR ...")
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
          let _ ← judge ref s!"whole: {kind}" true (fun _ => said (survey free d))
            (fun _ => wholeM1 free d) fun _ => label
          compareEnv ref gen label free d n.toNat!
  IO.println s!"environments: {kinds}"
  for (k,t) in (← ref.get).reverse do
    IO.println s!"{k}: {t.show}"
    for ((a,b),m) in t.why do IO.println s!"    {m}  {a} / {b}"

end ColumnKernels
