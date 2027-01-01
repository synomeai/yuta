import Yuta.Surface_Closed
import Yuta.Surface_Parse
import Yuta.Ownership_Routing

/-! Small translation experiment, restricted to Alias.yuta's representation.
Only a fresh constructor passed immediately to the consumer is exclusive.
The bit table comes from the actual captured callee, not its name. -/
open Surface Surface.Machine LinearMemory

private def failIO {α} (msg : String) : IO α := throw (IO.userError msg)

private def table (box bit : String) (env : List Machine.Value) (idx : Nat) : IO String := do
  let some (.fn _ (.elim [[false]] [.fn (.elim [[],[]] [a,b] (.slot 0))] (.slot 0))) :=
    env[idx]? | failIO "unsupported callee"
  let rows ← [a,b].mapM fun row => do
    let .node k 0 [.node j v []] := row | failIO "expected boxed bit"
    unless k == box && j == bit && v < 2 do failIO "invalid constructor"
    pure (toString v)
  return "((unsigned[]){" ++ String.intercalate "," rows ++ "})"

private def callSite (box bit : String) (env : List Machine.Value) (expected : String) (pairResult : Bool) (c : Code) : IO String := do
  let .call (.slot (i+1)) arg := c | failIO "expected direct call"
  let t ← table box bit env i
  unless t == expected do failIO "unexpected consumer"
  let (exclusive,init) ← match arg with
    | .slot 0 => pure (false,"")
    | .node k 0 [.node j v []] => do
      unless k == box && j == bit && v < 2 do failIO "unexpected field"
      pure (true,"Box tmp = {" ++ toString v ++ "}; Box *x = &tmp; ")
    | _ => failIO "unsupported argument"
  if exclusive == pairResult then failIO "unsupported caller layout"
  -- Exact unary matcher above reads slot zero once; validated linear signature below.
  let rhs := t ++ "[x->bit]"
  if canConsume Yuta.Term.lin.weight exclusive then return init ++ "x->bit = " ++ rhs ++ "; return *x;"
  else return "return (Pair){{" ++ rhs ++ "}, *x};"


def main (args : List String) : IO Unit := do
  let [path,out] := args | failIO "expected source and output"
  let ms ← IO.ofExcept (parse path (← IO.FS.readFile path))
  let c ← IO.ofExcept (do (release (← certify build ms)).close)
  let get := fun k => IO.ofExcept (c.fn ("Alias." ++ k))
  let t ← get "toggle"
  let .pi _ (.linear) (.fam box []) (.fam dst []) := t.ty | failIO "expected linear input"
  let f ← get "fresh"
  let .pi _ _ (.fam bit []) (.fam ret []) := f.ty | failIO "unexpected input"
  unless box == dst && ret == box do failIO "layout mismatch"
  let .fn g (.elim [[],[]] [a,b] (.slot 0)) := f.value | failIO "expected bit dispatch"
  let o ← get "observe"
  let .pi _ (.reuse) (.fam arg []) _ := o.ty | failIO "expected reusable input"
  unless arg == box do failIO "wrong box"
  let .fn h (.pair true true x (.slot 0)) := o.value | failIO "expected surviving alias"
  let expected ← table box bit [t.value] 0
  let left ← callSite box bit g expected false a
  let right ← callSite box bit g expected false b
  let both ← callSite box bit h expected true x
  IO.FS.writeFile out ("typedef struct {unsigned bit;} Box; typedef struct {Box result,old;} Pair;\n" ++
    "static Box fresh(unsigned b) { if (!b) { " ++ left ++ " } else { " ++ right ++ " } }\n" ++
    "static Pair observe(const Box *x) { " ++ both ++ " }\n")
