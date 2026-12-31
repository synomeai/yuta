import Tests.ClosedCode
import Yuta.Surface.Versions
import research.NormalizationContract
import research.ParameterizedRenaming

/- Run with lake env lean --run research/tests/SurfaceAuditProbe.lean from the repository root.
   First build Surface.Versions and research.NormalizationContract.
   The two environments deliberately differ for proof-only declarations. -/
namespace SurfaceAuditProbe

def casesToTry : List (List String) :=
  [["Format/Spec"], ["Format/Spec","Format/Draft"], ["Format/Spec","Format/Direct"],
   ["Format/Spec","Format/Rebuild"], ["Count"], ["Guarded"], ["Laws"], ["Large"],
   ["Generic"], ["Queue/Spec","Queue/Client","Queue/Chain"],
   ["Queue/Spec","Queue/Client","Queue/Tagged"], ["Frame/Spec","Frame/Direct"],
   ["Frame/Spec","Frame/Routed"]]

open Surface Yuta.Term

/-! `Yuta.Decision.Total.audit` counts the uses in every proof. A law that `yuta` checks
without counting is therefore given to it inside a constant function, where an
index argument is not counted. Since UK-H21 `yuta` itself does not need this. -/

/-- Turn the constants `ks`, newest first, into the variables just outside `t`. -/
def bindGlobals (ks : List String) (d : Nat) : Expr → Expr
  | .global k => match ks.idxOf? k with
    | some i => .var (d+i)
    | none => .global k
  | .var i => .var (if i < d then i else i+ks.length)
  | .univ l => .univ l
  | .pi k b a t => .pi k b (bindGlobals ks d a) (bindGlobals ks (d+1) t)
  | .lam k b a t => .lam k b (bindGlobals ks d a) (bindGlobals ks (d+1) t)
  | .sigma b c a t => .sigma b c (bindGlobals ks d a) (bindGlobals ks (d+1) t)
  | .app f x => .app (bindGlobals ks d f) (bindGlobals ks d x)
  | .pack s x y => .pack (bindGlobals ks d s) (bindGlobals ks d x) (bindGlobals ks d y)
  | .split x m t => .split (bindGlobals ks d x) (bindGlobals ks (d+1) m) (bindGlobals ks (d+2) t)
  | .fam i xs => .fam i (xs.map (bindGlobals ks d))
  | .intro i j xs => .intro i j (xs.map (bindGlobals ks d))
  | .elim i r m bs x => .elim i r (bindGlobals ks d m) (bs.map (bindGlobals ks d)) (bindGlobals ks d x)

/-- `yuta` finds the type of a term with every body in its place, and makes a
constant afresh at each mention, also when it is a resource (UK-H27).
`Yuta.Decision.Total.audit` does neither. It is therefore given the declarations with the
bodies already in place, and without the constants that are resources. -/
def written (w : World) : World :=
  let step := fun (e : Entry) ((made,kept) : List (String × Expr) × List Entry) =>
    let go := (Yuta.Metatheory.place id made).act
    let e := {e with binding := {e.binding with ty := go e.binding.ty}
                     source := match e.source with | .definition t => .definition (go t) | s => s}
    match e.binding.mode.consumes,e.source with
    | true,.definition t => ((e.name,t)::made,if shareShape w.env.data e.binding.ty then e::kept else kept)
    | _,_ => (made,e::kept)
  {w with env := {w.env with globals := (w.env.globals.foldr step ([],[])).2}}

/-- The laws whose proofs nothing counted, newest first, with type and proof. -/
def uncounted (w : World) : List (String × Expr × Expr) :=
  w.env.globals.filterMap fun e => match e.binding.mode,e.source with
    | .index,.definition t => some (e.name,e.binding.ty,t)
    | _,_ => none

/-- `(fun (index _ : ty) => nothing) proof`, inside one such binder for every
other proof that this one names. -/
def witness (w : World) (key : String) : Err Expr := do
  let all := (uncounted w).reverse
  -- Older proofs come first, and a proof names only older ones.
  let (needs,_) := (uncounted w).foldl (fun (acc,want) (k,ty,t) =>
    if !want.contains k then (acc,want) else
    let more := (all.map (·.1)).filter fun j => j != k && (anyGlobal (· == j) ty || anyGlobal (· == j) t)
    ((k,ty,t)::acc,more ++ want)) (([] : List (String × Expr × Expr)),[key])
  unless (needs.getLast?.map (·.1)) == some key do throw s!"{short key} has no proof"
  let rec nest : List (String × Expr × Expr) → List String → Expr
    | [],_ => .intro "nothing" 0 []
    | (k,ty,t)::rest,ks => .app (.lam .many .index (bindGlobals ks 0 ty) (nest rest (k::ks))) (bindGlobals ks 0 t)
  return nest needs []

/-- The declarations as the kernel audits them: each law checked without
counting is replaced by the constant function that holds its proof. -/
def audited (w : World) : Err Yuta.Term.Env := do
  let w := written w
  if (uncounted w).isEmpty then return w.env.toEnv
  let names := (uncounted w).map (·.1)
  let env := {w.env.toEnv with globals := w.env.globals.filter fun e => !names.contains e.name}
  let env ← if (env.families.lookup "nothing").isSome then pure env else declareData env "nothing" ⟨[],[⟨[],[]⟩]⟩
  let held ← names.mapM fun k => return ⟨k,⟨reuse,.fam "nothing" []⟩,.definition (← witness w k)⟩
  return {env with globals := held ++ env.globals}

-- Mirror the call construction in Surface.run for these examples.
-- Input elaboration is still the current bounded Surface path.
def call (w : World) (name : String) (inputs : List String) : Err String := do
  let some (key,e) := w.fns.find? (fun x => short x.1 == name) | throw name
  let .done f := e.state | throw key
  if f.law || inputs.length != f.names.length then throw "unexpected signature"
  let some body := w.defs.lookup f.key | throw "missing body"
  let mut world := w
  let mut t := body
  let mut ty := f.ty
  for src in inputs do
    let sig ← audited world
    let .isTrue valid := Yuta.Decision.Total.build sig | throw "argument environment"
    let some head := Yuta.Decision.Total.normalizeTyped ⟨sig,valid⟩ [] ty | throw "unformed function type"
    unless head == (← compute ty) do throw "function type normalization mismatch"
    let .pi _ _ a b := head | throw "expected pi"
    let (x,next) ← world.step (do full (← check {mods := e.scope} (← parseTerm src) a))
    world := next
    t := .app t x
    ty := Yuta.Term.subst [x] b
  let env ← audited world
  match Yuta.Decision.Total.build env with
  | .isFalse _ => throw "input environment rejected"
  | .isTrue h =>
    let c : Yuta.Decision.Total.Checked := ⟨env,h⟩
    let some directNF := Yuta.Decision.Total.normalizeIn c ⟨[],ty⟩ t | throw "call rejected"
    unless directNF == (← compute t) do throw "old and direct normal forms differ"
    let val ← Machine.view env (← Tests.ClosedCode.eval (← Tests.ClosedCode.table env) t)
    unless val == (← Yuta.Observation.payload env limit directNF) do throw "payload mismatch"
    return ← w.run key inputs

def probe (paths : List String) : ExceptT String IO String := do
  let modules ← paths.mapM fun stem => do
    let p := "Examples/" ++ stem ++ ".yuta"
    MonadExcept.ofExcept (Surface.parse p (← IO.FS.readFile p))
  let all := modules.flatten
  let b ← MonadExcept.ofExcept (Surface.build all)
  if paths.contains "Format/Draft" then
    let missing := (Surface.openHoles all).map Prod.snd
    unless b.holes.map (·.key) == ["Draft.?rest"] && missing.length == 6 do
      throw s!"unexpected draft obligations: {b.holes.map (·.key)}, {missing}"
    return s!"unfinished={b.holes.length + missing.length}"
  unless b.holes.isEmpty do throw "unexpected unfinished input"
  MonadExcept.ofExcept (Surface.Reread.everything all b)
  let a ← MonadExcept.ofExcept (audited b.core)
  let w := b.core
  let test := match paths.head? with
    | some "Count" => call w "size" ["Mark(Blank)"]
    | some "Queue/Spec" => call w "two" ["A","B"]
    | some "Format/Spec" => if paths.length == 2 then
        call w "upgrade" ["Cons(V1, Cons(Data, Nil))"] else pure "-"
    | _ => pure "-"
  let output ← MonadExcept.ofExcept test
  let n := (Surface.openHoles all).length
  let raw := Yuta.Decision.Total.audit w.env
  let audited := Yuta.Decision.Total.audit a
  let specOnly := paths == ["Format/Spec"]
  let count := paths.contains "Count"
  let queue := paths.contains "Queue/Spec"
  -- A proof here compares types only after a name in it is replaced by its body.
  let short := paths == ["Laws"]
  let held := if count then 3 else if queue then 1 else 0
  let want := if count then "1" else if queue then "Held(Held(End, A), B)"
    else if paths.contains "Format/Spec" && !specOnly then "Ok(Cons(V2, Cons(Data, Nil)))" else "-"
  let summary := s!"run={output} open={n} held={(uncounted w).length} raw={raw} audited={audited}"
  unless n == (if specOnly then 8 else 0) && (uncounted w).length == held &&
      raw == (!specOnly && !short && held == 0) && audited == !specOnly && output == want do
    throw s!"changed observation: {summary}"
  return summary

end SurfaceAuditProbe

def main : IO UInt32 := do
  let mut errors := 0
  for paths in SurfaceAuditProbe.casesToTry do
    let result ← (SurfaceAuditProbe.probe paths).run
    IO.println s!"{String.intercalate "+" paths}  {repr result}"
    (← IO.getStdout).flush
    if result.isOk == false then errors := errors + 1
  return if errors == 0 then 0 else 1
