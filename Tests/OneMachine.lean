import Yuta.Surface.ViewCompleteness
import Tests.NativeRun
import Tests.ClosedCode

/-! Accepted terms on which the machine used to fail although the kernel has a
result: a value that does not exist at run time was read, or the term had
another shape than the generator looked for. `Surface.Machine.runs` proves that
no accepted term does so any more. -/
namespace Tests.OneMachine
open Surface Yuta.Term Yuta.Term.Expr
open YutaUsage (Grant)

-- Conversion can be requested before a derivation exists.
open Yuta.Admission in
theorem computeOutsideTyping (D : Fams) :
    computeAt 1 (.global "open") = .ok (.global "open") ∧
    ¬ ∃ u, Admit D {} true (.global "open") u := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_,h⟩
  cases h

-- The erased projection of a checked universe carries no level. Recovering
-- arbitrary kernel normal forms from just the runtime value is impossible.
open Yuta.Admission in
theorem noReadbackOfValue (D : Fams) :
    ¬ ∃ read : Machine.Value → Expr, ∀ t a u v w,
      TermOK D {} t a u → Machine.Holds D true v t →
      computeAt 1 t = .ok w → read v = w := by
  rintro ⟨read,h⟩
  have uni (i : Nat) : read .absent = .univ i := by
    exact h (.univ i) (.univ (i+1)) _ .absent _
      ⟨.univ,.useUniv,by intro j b e; simp [Scope.frame] at e⟩
      (.type .refl rfl) rfl
  have bad := (uni 0).symm.trans (uni 1)
  exact Nat.zero_ne_one (Expr.univ.inj bad)

private abbrev live : Grant := .reuse
private abbrev once : Grant := .linear
private abbrev ghost : Grant := .ghostReuse
private def N := fam "N" []
private def zero := intro "N" 0 []
private def suc (x : Expr) := intro "N" 1 [x]
private def natFamily : Family := ⟨[],[⟨[],[]⟩,⟨[.child once []],[]⟩]⟩
private def motive := lam .many .index N N
private def pred (x : Expr) := elim "N" [[],[false]] motive [zero,lam .once once N (.var 0)] x
private def typed := sigma live live (.univ 0) N

private def cases : List (String × Expr) := [
  ("a type as a part of a pair",split (pack typed N zero) N (.var 0)),
  ("a type as an argument that is read",
    app (app (lam .once live (.univ 0) (lam .once live (pi .many live (.univ 0) N) (app (.var 0) (.var 1)))) N)
      (lam .many live (.univ 0) zero)),
  ("the type of a pair by computation",pack (app (lam .many .index (.univ 0) (sigma live live N N)) N) zero zero),
  ("an arm by computation",elim "N" [[],[false]] motive
    [zero,app (lam .once live N (lam .once once N (.var 0))) zero] (suc zero)),
  ("a case on a ghost value, passed to a ghost parameter",
    app (lam .once ghost N (app (lam .once ghost N zero) (pred (.var 0)))) (suc zero)),
  ("a call of a ghost function, passed to a ghost parameter",
    app (lam .once ghost (pi .many live N N) (app (lam .once ghost N zero) (app (.var 0) zero))) (lam .many live N (.var 0)))]

-- The written term is identical. Only the definition of its type alias
-- determines which fields to emit, before either observation is made.
private def aliasPair (m : Grant) : Option (Expr × Machine.Code × Yuta.Observation.View) := do
  let d ← (default : Kernel).push (.data "N" true false natFamily none)
  let d ← d.push (.const "A" ⟨.index,.univ 0⟩ (some (sigma m live N N)))
  let c ← d.compileCall (pack (.global "A") (suc zero) zero) (.global "A")
  if whole : d.isClosed then
    let v ← (d.directAt (d.isClosed_iff.mp whole) c limit >>= Machine.viewAt d.families limit).toOption
    let nf ← (compute (d.module.scope.at_ c.body)).toOption
    guard (some v == (Yuta.Observation.payload d.families limit nf).toOption)
    return (c.body,c.program,v)
  else none

#guard match aliasPair live, aliasPair ghost with
  | some (t,.pair true true (.node k 1 _) _,.pair [one,x]),
    some (u,.pair false true .absent _,.pair [y]) =>
      t == u && x == y && x == .node k 0 [] && one == .node k 1 [x]
  | _,_ => false

-- A declaration returns a closure which another declaration saves and calls.
-- Its captured argument must survive later declarations.
private def stored : Option Bool := do
  let d ← (default : Kernel).push (.data "N" true false natFamily none)
  let fn := pi .many live N N
  let d ← d.push (.const "keep" ⟨live,pi .many live N fn⟩
    (some (lam .many live N (lam .many live N (.var 1)))))
  let d ← d.push (.const "held" ⟨live,fn⟩ (some (app (.global "keep") (suc zero))))
  let d ← d.push (.const "id" ⟨live,fn⟩ (some (lam .many live N (.var 0))))
  let t := app (.global "id") (app (.global "held") zero)
  let c ← d.compileCall t N
  if closed : d.isClosed then
    let h := d.isClosed_iff.mp closed
    let f ← d.compileCall (.global "held") fn
    let .fn _ _ ← (d.directAt h f 12).toOption | none
    -- The accepted closure can be applied but cannot itself be printed.
    let .error "the result is a function" := d.runView (.global "held") fn (fun _ => "refused") | none
    let .node _ 1 [.node _ 0 []] ← (d.runView t N (fun _ => "refused")).toOption | none
    return (List.range 13).all fun n =>
      match d.directAt h c n >>= Machine.viewAt d.families n,
            d.executeAt h c n >>= Machine.viewAt d.families n with
      | .ok a,.ok b => a == b
      | .error a,.error b => a == b
      | _,_ => false
  else none
#guard stored == some true

-- A visible beta step still needs two levels. The closure shortcut
-- must neither consume another level nor succeed one level too early.
private def immediate : Option Bool := do
  let d ← (default : Kernel).push (.data "N" true false natFamily none)
  let c ← d.compileCall (app (lam .many live N (.var 0)) zero) N
  let run := Machine.Native.execute d.module c.roots c.fragment
  let .error e := run 1 | none
  let .ok (.node _ 0 []) := run 2 | none
  return e == Machine.tooDeep
#guard immediate == some true

def main : IO Unit := do
  for (name,t) in cases do
    let same : E Bool := do
      let d ← declareData {} "N" natFamily
      let k ← ClosedCode.table d
      d.audit
      let _ ← infer d 256 true [] t
      return (← Machine.view k.families (← ClosedCode.eval k t)) == (← Yuta.Observation.payload d 256 (← compute t))
    match same with
    | .ok true => IO.println s!"{name}: the machine and the kernel agree"
    | .ok false => throw (IO.userError s!"{name}: different results")
    | .error e => throw (IO.userError s!"{name}: {e}")

end Tests.OneMachine

def main := Tests.OneMachine.main
