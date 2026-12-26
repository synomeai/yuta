import Yuta.Surface.Link
import research.UK4.Machine
import research.kernel.Parameters.Canonical
import research.kernel.Parameters.Renaming

/-! The first-order functions of the single language also run on the UK4 code
generator, which has a correctness proof. Its answers must equal the ones the
new machine gives; both are compared with the kernel. -/
namespace Tests.OneCodegen
open Surface UK2 UK2.Expr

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
  let mut frame : UK4.Frame := []
  let mut source := whole
  for src in inputs do
    let .pi _ m a t := ty | throw "arity"
    let .lam _ _ _ b := body | throw "arity"
    unless m.live do throw "erased input"
    let (x,w) ← (do full (← check {mods := e.scope} (← parseTerm src) a) : M Expr).run world
    (ty,body,world) := (t,b,w)
    source := .app source x
    frame := some (← UK25.payload w.env 256 x) :: frame
  let code ← UK4.gen world.env 512 (frame.map Option.isSome) (straighten body)
  let answer ← UK25.payload world.env 256 (← computeAt 512 source)
  unless (← UK4.eval 2048 frame code) == answer do throw "UK4 disagrees"
  unless (← Machine.view world.env (← Machine.load world.env [] source)) == answer do
    throw "the machine disagrees"

def main : IO Unit := do
  let path := "Examples/Words.yuta"
  let {world := w, ..} ← IO.ofExcept (build (← IO.ofExcept (parse path (← IO.FS.readFile path))))
  for (name,inputs) in [
      ("join",["Cons(Open, Cons(Name(Next(End, A)), Nil))","Cons(Close, Nil)"]),
      ("skip",["Next(End, A)","End"]),
      ("double",["Next(End, B)"]),
      ("name",["Name(Next(End, B))"]),
      ("name",["Close"]),
      ("swap",["Call(A, More(Call(B, None), More(Call(A, None), None)))"])] do
    match compare w ("Words." ++ name) inputs with
    | .ok _ => IO.println s!"{name}: UK4, the machine and the kernel agree"
    | .error e => throw (IO.userError s!"{name}: {e}")

end Tests.OneCodegen

def main := Tests.OneCodegen.main
