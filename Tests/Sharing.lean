import Yuta.Kernel.Sharing

namespace Tests.Sharing
open Yuta.Term Expr

-- Exercise the compiled shared evaluator, including failures below the
-- minimum depth, open binders, and both stuck and firing eliminations.
private def casesToRead : List Expr :=
  let x := var 0
  let y := var 1
  let a := univ 0
  let f := lam .once .index a x
  let p := pack (sigma .index .index a a) x y
  let b := app f x
  let arm := lam .once .index a (intro "C" 0 [x,x])
  [b, pi .once .index b (app f y), lam .once .index a (app y x),
   split p b (app y x), split y b (pack a x y), fam "F" [x,x,b],
   elim "C" [[false]] f [arm] (intro "C" 0 [b]),
   elim "C" [[true]] f [arm] (intro "D" 0 [b]),
   elim "C" [[]] f [arm] (intro "C" 0 [b]),
   elim "C" [[false]] f [arm] x,
   app (lam .once .index a (app x x)) (lam .once .index a (app x x))]

private def agrees (t : Expr) (n : Nat) :=
  match Shared.normal n t, computeAt n t with
  | .ok a,.ok b => a == b
  | .error a,.error b => a == b
  | _,_ => false

#guard casesToRead.all fun t => (List.range 14).all (agrees t)
end Tests.Sharing
