import Tests.ClosedCode
import Yuta.Surface_Link
import Yuta.Kernel_ProgramMachine
import Yuta.Kernel_ParameterizedRenaming

/-! The first-order functions of the single language also run on the Yuta.ProgramEvaluation code
generator, which has a correctness proof. Its answers must equal the ones the
new machine gives; both are compared with the kernel. -/
namespace Tests.OneCodegen
open Surface Yuta.Term Yuta.Term.Expr

/-- Pass the arguments of a known function one at a time. -/
private partial def straighten (t : Expr) : Expr :=
  match t with
  | .app f x =>
    match straighten f with
    | .app (.lam k b a t) y => .app (.lam k b a (straighten (.app t (lift 1 x)))) y
    | g => .app g (straighten x)
  | .lam k b a t => .lam k b a (straighten t)
  | .intro k j xs => .intro k j (xs.map straighten)
  | .elim k r m bs x => .elim k r m (bs.map straighten) (straighten x)
  | t => t

private def compare (w : World) (key : String) (inputs : List String) : Err Unit := do
  let some (e : FnEntry) := w.fns.lookup key | throw "missing function"
  let .done f := e.state | throw "unchecked function"
  let some whole := w.defs.lookup key | throw "missing body"
  let mut (ty,body,world) := (f.ty,whole,w)
  let mut frame : Yuta.ProgramEvaluation.Frame := []
  let mut source := whole
  for src in inputs do
    let .pi _ m a t := ty | throw "arity"
    let .lam _ _ _ b := body | throw "arity"
    unless m.live do throw "erased input"
    let (x,w) ← world.step (do full (← check {mods := e.scope} (← parseTerm src) a))
    (ty,body,world) := (t,b,w)
    source := .app source x
    frame := some (← Yuta.Observation.payload w.env 256 x) :: frame
  let code ← Yuta.ProgramEvaluation.gen world.env 512 (frame.map Option.isSome) (straighten body)
  let answer ← Yuta.Observation.payload world.env 256 (← computeAt 512 source)
  unless (← Yuta.ProgramEvaluation.eval 2048 frame code) == answer do throw "Yuta.ProgramEvaluation disagrees"
  unless (← Machine.view world.env (← Tests.ClosedCode.eval (← Tests.ClosedCode.table world.env) source)) == answer do
    throw "the machine disagrees"

def main : IO Unit := do
  let path := "Examples/Words.yuta"
  let w ← IO.ofExcept (build (← IO.ofExcept (parse path (← IO.FS.readFile path))))
  for (name,inputs) in [
      ("join",["Cons(Open, Cons(Name(Next(End, A)), Nil))","Cons(Close, Nil)"]),
      ("skip",["Next(End, A)","End"]),
      ("double",["Next(End, B)"]),
      ("name",["Name(Next(End, B))"]),
      ("name",["Close"]),
      ("swap",["Call(A, More(Call(B, None), More(Call(A, None), None)))"])] do
    match compare w ("Words." ++ name) inputs with
    | .ok _ => IO.println s!"{name}: Yuta.ProgramEvaluation, the machine and the kernel agree"
    | .error e => throw (IO.userError s!"{name}: {e}")

end Tests.OneCodegen

def main := Tests.OneCodegen.main
