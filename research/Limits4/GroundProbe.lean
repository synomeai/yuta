import Yuta.Surface.Reader

open Yuta.Term Surface.Reread
namespace Limits4

def eqIn (fs : Equations) (x y : Expr) : Bool :=
  match Ground.solve fs with
  | .error _ => false
  | .ok t => canon t x == canon t y

def checks : List (String × Bool) :=
  let z := Expr.intro "N" 0 []
  let a := Expr.global "a"
  let b := Expr.global "b"
  let p := Expr.app (.global "p")
  let q := fun x => Expr.fam "Q" [x]
  let add := Expr.app (.app (.global "add") a) b
  let fs := [(p z,z),(p (p z),z)]
  let k := Expr.global "k"
  let s := fun x => Expr.intro "N" 1 [x]
  let pair := fun x => Expr.pack (.global "A") x z
  let cyc := [(p a,a)]
  [("order", eqIn fs (p (p z)) z && eqIn fs.reverse (p (p z)) z),
   ("nested", !eqIn [] (q add) (q z) && eqIn [(add,z)] (q add) (q z)),
   ("child", eqIn [(s k,s a),(a,z)] k z && !eqIn [(s k,s a)] k z),
   ("cycle", eqIn cyc (p (p a)) a),
   ("pair not projected", !eqIn [(pair a,pair b)] a b),
   ("names not stable", match Ground.solve [(a,b),(a,k)], Ground.solve [(a,k),(a,b)] with
      | .ok t, .ok u => canon t a != canon u a
      | _,_ => false)]

#eval checks
end Limits4
