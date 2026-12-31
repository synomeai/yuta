import Yuta.Surface.Incremental

namespace SharedWalkTests
open Yuta.Term Surface

private def typeA : Made := .const "A" (.index (.univ 1)) (some (.univ 0))
private def typeB : Made := .const "B" (.index (.univ 1)) (some (.global "A"))
private def base : Surface.Env := default

-- The second chunk depends on the first. Both an unchanged declaration
-- and a rejected replacement are checked at the same module boundary.
#guard Id.run do
  let some saved := base.checkChunk [typeA] | return false
  let some done := saved.checkChunk [typeB] | return false
  let edit := fun name => Surface.Env.retype fun k => if k == name then some (.univ 0) else none
  return done.log.length == 2 && (done.revise (edit "absent")).isSome &&
    (done.revise (edit "B")).isNone && (done.revise (edit "A")).isNone &&
    (base.checkChunk [typeB]).isNone

-- Exercise the actual table even for small expressions.
private def cached (t : Expr) : Option Expr :=
  let d := base.kernel
  let r := Yuta.Term.Shared.value (Yuta.Admission.DAG.cached d.log.tabled.table.2.ready d.module.known t)
  match r.val with
  | .no _ => none
  | .yes g => some g.ty

-- The same variable object is free outside and bound inside the lambda.
#guard Id.run do
  let x := Expr.var 0
  let a := Expr.univ 1
  let f := Expr.lam .once .index a x
  return (cached x).isNone && (cached f).isSome &&
    (cached (.app f (.univ 0))).isSome && (cached (.app f x)).isNone

private def deep : Nat → Expr
  | 0 => .univ 0
  | n+1 => let x := deep n; .pack (.univ 0) x x

#guard Id.run do
  let t := deep 16
  let d := base.kernel
  return Yuta.Term.Shared.large t && match Yuta.Admission.sharedWalk d.log.tabled.table.2.ready d.module.known t with
    | .no _ => true
    | .yes _ => false
end SharedWalkTests
