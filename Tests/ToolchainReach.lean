import Yuta.Kernel_ProgramMachine
import Yuta.Kernel_NormalizationReplay

/-! What the kernel and the Yuta.ProgramEvaluation code generator already accept for the shapes
that a language processor needs. Terms are written directly in UK2, so a
failure here is a kernel or code generator limit, not a syntax limit. -/
namespace Tests.ToolchainReach
open Yuta.Term Yuta.Term.Expr Yuta.ProgramEvaluation Yuta.Observation

private def reuse := YutaUsage.Grant.reuse
private def ty (k : String) (ix : List Expr := []) := fam k ix
private def leaf : Row := ⟨[],[]⟩

/-- Letters, words, tokens, a list of tokens, and terms whose children are lists of terms. -/
private def env : E Env := do
  let d ← declareData {} "Letter" ⟨[],[leaf,leaf]⟩
  let d ← declareData d "Word" ⟨[],[leaf,⟨[.child lin [],.stored ⟨lin,ty "Letter"⟩],[]⟩]⟩
  let d ← declareData d "Token" ⟨[],[leaf,leaf,⟨[.stored ⟨lin,ty "Word"⟩],[]⟩]⟩
  let d ← declareData d "Tokens" ⟨[],[leaf,⟨[.stored ⟨lin,ty "Token"⟩,.child lin []],[]⟩]⟩
  let d ← declareData d "Pair" ⟨[],[⟨[.stored ⟨lin,ty "Word"⟩,.stored ⟨lin,ty "Word"⟩],[]⟩]⟩
  -- Sort 0 is a term, sort 1 is a list of terms.
  let d ← declareData d "Sort" ⟨[],[leaf,leaf]⟩
  let term := intro "Sort" 0 []
  let terms := intro "Sort" 1 []
  declareData d "Syntax" ⟨[ty "Sort"],[
    ⟨[.stored ⟨lin,ty "Word"⟩,.child lin [terms]],[term]⟩,
    ⟨[],[terms]⟩,
    ⟨[.child lin [term],.child lin [terms]],[terms]⟩]⟩

private def fn (b : YutaUsage.Grant) (a t : Expr) := lam .once b a t
private def arrow (b : YutaUsage.Grant) (a t : Expr) := pi .once b a t

/-- join a b, by recursion on a with b captured by the result function. -/
private def join : Expr × Expr :=
  let t := ty "Tokens"
  let motive := lam .many .index t (arrow lin t t)
  let nil := fn lin t (var 0)
  let cons := fn lin (ty "Token") (fn .index t (fn lin (arrow lin t t)
    (fn lin t (intro "Tokens" 1 [var 3,app (var 1) (var 0)]))))
  (arrow lin t (arrow lin t t),fn lin t (elim "Tokens" [[],[false,true]] motive [nil,cons] (var 0)))

/-- The same function, reading b from the frame. Every branch spends b once:
the empty list returns it, the other passes it to the recursive call. -/
private def joinFrame : Expr × Expr :=
  let t := ty "Tokens"
  let cons := fn lin (ty "Token") (fn .index t (fn lin t (intro "Tokens" 1 [var 2,var 0])))
  (arrow lin t (arrow lin t t),fn lin t (fn lin t
    (elim "Tokens" [[],[false,true]] (lam .many .index t t) [var 0,cons] (var 1))))

/-- Ignore the first word. -/
private def drop : Expr × Expr :=
  let w := ty "Word"
  (arrow reuse w (arrow lin w w),fn reuse w (fn lin w (var 0)))

private def twice : Expr × Expr :=
  (arrow reuse (ty "Word") (ty "Pair"),fn reuse (ty "Word") (intro "Pair" 0 [var 0,var 0]))

/-- Erase the names of a term, keeping its tree. One recursion covers both sorts. -/
private def rebuild : Expr × Expr :=
  let s := ty "Sort"
  let at' := fun i => ty "Syntax" [i]
  let motive := lam .many .index s (lam .many .index (at' (var 0)) (at' (var 1)))
  let term := intro "Sort" 0 []
  let terms := intro "Sort" 1 []
  let call := fn lin (ty "Word") (fn .index (at' terms) (fn lin (at' terms)
    (intro "Syntax" 0 [var 2,var 0])))
  let more := fn .index (at' term) (fn lin (at' term) (fn .index (at' terms) (fn lin (at' terms)
    (intro "Syntax" 2 [var 2,var 0]))))
  (arrow lin (at' term) (at' term),
    fn lin (at' term) (elim "Syntax" [[false,true],[],[true,true]] motive
      [call,intro "Syntax" 1 [],more] (var 0)))

private def verdict : E α → String
  | .ok _ => "ok"
  | .error e => "no (" ++ (e.take 60).toString ++ ")"

private def body : Nat → Expr → Expr
  | n+1,.lam _ _ _ t => body n t
  | _,t => t

def main : IO Unit := do
  let d ← IO.ofExcept env
  IO.println s!"environment: {verdict (d.audit)}"
  for (name,arity,(t,e)) in [("join",2,join),("joinFrame",2,joinFrame),("drop",2,drop),("twice",1,twice),("rebuild",1,rebuild)] do
    IO.println s!"{name}: check {verdict (Request.check ⟨[],t⟩ d e)}, compile {verdict (compile d 512 e)}, body with {arity} inputs in the frame {verdict (gen d 512 (List.replicate arity true) (body arity e))}"

end Tests.ToolchainReach

def main := Tests.ToolchainReach.main
