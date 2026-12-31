import Yuta.Kernel.Similar

namespace Tests.Similar
open Yuta.Term Yuta.Metatheory.Names

private def lam (t : Expr) := Expr.lam .many (.pass .reuse) (.fam "T" []) t
private def x := Expr.var 0
private def twice (x : Expr) := Expr.app (.app (.global "mul") x) x
private def dup := lam (.intro "T" 1 [x,x])

private def bodies : Bodies := fun k =>
  [("square",(0,lam (twice x))), ("f",(1,dup)), ("g",(2,dup)), ("id",(3,lam x))].lookup k

-- Comparing square with the partial application mul x wastes the second tick.
#guard (similar bodies 400 (.app (.global "square") x) (twice x) 2).1

-- Expanding both functions at every level makes two copies of each subproblem.
private def nest (f : Expr) : Nat → Expr
  | 0 => x
  | n+1 => .app f (nest f n)

#guard (similar bodies 400 (nest (.global "f") 9) (nest (.global "g") 9) 1000).1

-- Opening id at each level before descending into the argument costs depth.
private def viaId (k : Expr) := Expr.app (.global "id") k
#guard (similar bodies 8 (nest (viaId (.var 1)) 4) (nest (.var 1) 4) 1000).1
#guard (similar bodies 8 (nest (viaId (.global "?k")) 4) (nest (.global "?k") 4) 1000).1

-- No blocking constant on either side. We still have to check the children.
#guard (similar bodies 8 (lam (viaId x)) (lam x) 10).1
#guard !(similar bodies 8 (lam (viaId x)) (lam (.var 1)) 10).1
#guard !(similar bodies 8 (.app (.global "?k") x) (.app (.global "?j") x) 10).1

end Tests.Similar
