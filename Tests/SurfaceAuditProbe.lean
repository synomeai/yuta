import Surface.Versions
import research.M1.NormalContract

/- Run with lake env lean --run Tests/SurfaceAuditProbe.lean from the repository root.
   First build Surface.Versions and research.M1.NormalContract.
   The two environments deliberately differ for proof-only declarations. -/
namespace SurfaceAuditProbe

def casesToTry : List (List String) :=
  [["Format/Spec"], ["Format/Spec","Format/Draft"], ["Format/Spec","Format/Direct"],
   ["Format/Spec","Format/Rebuild"], ["Count"], ["Guarded"], ["Laws"], ["Large"],
   ["Generic"], ["Queue/Spec","Queue/Client","Queue/Chain"],
   ["Queue/Spec","Queue/Client","Queue/Tagged"], ["Frame/Spec","Frame/Direct"],
   ["Frame/Spec","Frame/Routed"]]

open Surface UK2

-- Mirror the non-thunk call construction in Surface.run for these examples.
-- Input elaboration is still the current bounded Surface path.
def call (w : World) (name : String) (inputs : List String) : Err String := do
  let some (key,e) := w.fns.find? (fun x => short x.1 == name) | throw name
  let .done f := e.state | throw key
  if f.law || f.thunk || inputs.length != f.names.length then throw "unexpected signature"
  let some body := w.defs.lookup f.key | throw "missing body"
  let mut world := w
  let mut t := body
  let mut ty := f.ty
  for src in inputs do
    let sig ← world.audited
    let .isTrue valid := M1.Total.build sig | throw "argument environment"
    let some head := M1.Total.normalizeTyped ⟨sig,valid⟩ [] ty | throw "unformed function type"
    unless head == (← compute ty) do throw "function type normalization mismatch"
    let .pi _ _ a b := head | throw "expected pi"
    let (x,next) ← (do full (← check {mods := e.scope} (← parseTerm src) a) : M Expr).run world
    world := next
    t := .app t x
    ty := UK2.subst [x] b
  let env ← world.audited
  match M1.Total.build env with
  | .isFalse _ => throw "input environment rejected"
  | .isTrue h =>
    let c : M1.Total.Checked := ⟨env,h⟩
    let some directNF := M1.Total.normalizeIn c ⟨[],ty⟩ t | throw "call rejected"
    unless directNF == (← compute t) do throw "old and direct normal forms differ"
    let val ← Machine.view env (← Machine.load env t)
    unless val == (← UK25.payload env limit directNF) do throw "payload mismatch"
    return ← Surface.run w key inputs

def probe (paths : List String) : ExceptT String IO String := do
  let modules ← paths.mapM fun stem => do
    let p := "Examples/One/" ++ stem ++ ".yuta"
    MonadExcept.ofExcept (Surface.parse p (← IO.FS.readFile p))
  let all := modules.flatten
  let b ← MonadExcept.ofExcept (Surface.build all)
  if paths.contains "Format/Draft" then
    unless b.owed.length == 7 do throw "unexpected draft obligations"
    return s!"unfinished={b.owed.length}"
  unless b.owed.isEmpty do throw "unexpected unfinished input"
  MonadExcept.ofExcept (Surface.Reread.everything all b)
  let a ← MonadExcept.ofExcept b.world.audited
  let w := b.world
  let test := match paths.head? with
    | some "Count" => call w "size" ["Mark(Blank)"]
    | some "Queue/Spec" => call w "two" ["A","B"]
    | some "Format/Spec" => if paths.length == 2 then
        call w "upgrade" ["Cons(V1, Cons(Data, Nil))"] else pure "-"
    | _ => pure "-"
  let output ← MonadExcept.ofExcept test
  let n := (Surface.openHoles all).length
  let raw := M1.Total.audit w.env
  let audited := M1.Total.audit a
  let specOnly := paths == ["Format/Spec"]
  let count := paths.contains "Count"
  let queue := paths.contains "Queue/Spec"
  let held := if count then 3 else if queue then 1 else 0
  let want := if count then "Suc(Zero)" else if queue then "Held(Held(End, A), B)"
    else if paths.contains "Format/Spec" && !specOnly then "Ok(Cons(V2, Cons(Data, Nil)))" else "-"
  let summary := s!"run={output} open={n} held={w.unspent.length} raw={raw} audited={audited}"
  unless n == (if specOnly then 8 else 0) && w.unspent.length == held &&
      raw == (!specOnly && held == 0) && audited == !specOnly && output == want do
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
