import Yuta.Surface.Machine

/-! Accepted terms on which the machine used to fail although the kernel has a
result: a value that does not exist at run time was read, or the term had
another shape than the generator looked for. `Surface.Machine.runs` proves that
no accepted term does so any more. -/
namespace Tests.OneMachine
open Surface UK2 UK2.Expr
open YutaUsage (Mode)

private abbrev live : Mode := .pass .reuse
private abbrev once : Mode := .pass .linear
private abbrev ghost : Mode := .pass .ghostReuse
private def N := fam "N" []
private def zero := intro "N" 0 []
private def suc (x : Expr) := intro "N" 1 [x]
private def nats : E Env := declareData {} "N" ⟨[],[⟨[],[]⟩,⟨[.child once []],[]⟩]⟩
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

def main : IO Unit := do
  for (name,t) in cases do
    let same : E Bool := do
      let d ← nats
      d.audit
      let _ ← infer d 256 true [] t
      return (← Machine.view d (← Machine.load d [] t)) == (← UK25.payload d 256 (← compute t))
    match same with
    | .ok true => IO.println s!"{name}: the machine and the kernel agree"
    | .ok false => throw (IO.userError s!"{name}: different results")
    | .error e => throw (IO.userError s!"{name}: {e}")

end Tests.OneMachine

def main := Tests.OneMachine.main
