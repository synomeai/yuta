import research.Declarations.Column

/-! UK-H27. Cases written out: what the shape of a declaration must allow, and
what it must refuse. `ok` and `no` are checked when this file is built. -/
namespace DeclarationCases
open Decl
open UK2 (Expr E)
open UK2.Expr
open YutaUsage (Mode)

def reuse := Mode.pass .reuse
def N := fam "N" []
def T := fam "T" []
def z := intro "N" 0 []
def eqn (a b : Expr) := fam "=N" [a,b]
def nat : Declaration := .data "N" true ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
def token : Declaration := .data "T" false ⟨[],[⟨[],[]⟩]⟩
def two : Declaration := .data "O" true ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
def same : Declaration := .data "=N" true ⟨[N,N],[⟨[.stored (.index N)],[.var 0,.var 0]⟩]⟩
def con (k : String) (m : Mode) (a : Expr) (t : Option Expr := none) (share := false) : Declaration :=
  .const ⟨k,⟨m,a⟩,t,share⟩
def X := global "X"
/-- Later declarations may compute with a body exactly when `see` holds. -/
def column (see : Bool) (xs : List Declaration) : E Env :=
  ([nat,token,two,same] ++ xs).foldlM (fun d x => d.add x see) {}
def judge (see : Bool) (xs : List Declaration) (a t : Expr) : E Unit := do
  let d ← column see xs
  let p ← infer d 512 true [] t
  Decl.same d p.ty a
  for (g,i) in d.globals.zipIdx do
    unless decide (YutaUsage.Fits g.binding.mode (p.use i)) do throw "budget"
def ok (x : E α) : Bool := x.isOk
def no (x : E α) (why : String) : Bool := match x with | .ok _ => false | .error m => (m.splitOn why).length > 1

-- A hidden type is a constant, so its values cannot be taken apart.
def hidden := con "X" .index (univ 0)
def start := con "s" reuse X
def ruin := lam .many .index X (elim "X" [] (lam .many .index X (eqn z (intro "N" 1 [z]))) [] (.var 0))
#guard no (judge false [hidden] (pi .many .index X (eqn z (intro "N" 1 [z]))) ruin) "unknown family"
#guard no (judge false [hidden] (pi .many .index X (eqn z (intro "N" 1 [z])))
  (lam .many .index X (elim "N" [[],[false]] (lam .many .index N N) [z,lam .once lin N z] (.var 0)))) "wrong subject" ||
  no (judge false [hidden] (pi .many .index X N)
  (lam .many .index X (elim "N" [[],[false]] (lam .many .index N N) [z,lam .once lin N z] (.var 0)))) "expected family"
-- In today's kernel the same type is a family without constructors, and `ruin` is accepted.
def today : E UK2.Env := do
  let d ← UK2.declareData {} "N" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let d ← UK2.declareData d "=N" ⟨[N,N],[⟨[.stored (.index N)],[.var 0,.var 0]⟩]⟩
  UK2.declare d "X" ⟨[],[]⟩
def ruinToday := lam .many lin (fam "X" []) (elim "X" [] (lam .many .index (fam "X" []) (eqn z (intro "N" 1 [z]))) [] (.var 0))
#guard ok (do let d ← today; UK2.infer d 512 true [] ruinToday)

-- A family may mention a hidden type, and its elements. In today's kernel no
-- family can, since every family is rebuilt before the first constant.
def element := con "s" lin X
def shared := con "X" .index (univ 0) none true
def listX (share : Bool) : Declaration := .data "ListX" share ⟨[],[⟨[],[]⟩,⟨[.stored ⟨lin,X⟩,.child lin []],[]⟩]⟩
def reach : Declaration := .data "Reach" true ⟨[X],[⟨[],[global "s"]⟩]⟩
#guard ok (column false [hidden,element,listX false,reach])
def late : E UK2.Env := do
  let d ← today
  let d ← d.extend ⟨"s",⟨reuse,N⟩,.external⟩
  UK2.declareData d "Reach" ⟨[N],[⟨[],[global "s"]⟩]⟩
#guard ok late
#guard no (do (← late).audit false) "unknown global"

-- Copying needs the claim, and whoever fills the type has to show it.
#guard no (column false [hidden,con "s" reuse X]) "sharing requires evidence"
#guard no (column false [hidden,listX true]) "opaque resource"
#guard ok (column false [shared,con "s" reuse X,listX true])
#guard ok (column true [con "X" .index (univ 0) (some N) true])
#guard no (column true [con "X" .index (univ 0) (some T) true]) "holds a resource"
-- The claim is about every instance of an indexed type.
def pick (l r : Expr) := lam .many .index (fam "O" [])
  (elim "O" [[],[]] (lam .many .index (fam "O" []) (univ 0)) [l,r] (.var 0))
def overO := pi .many .index (fam "O" []) (univ 0)
#guard ok (column true [con "X" .index overO (some (pick N T))])
#guard no (column true [con "X" .index overO (some (pick N T)) true]) "holds a resource"
-- This one is right, but the present test of sharing does not look into a stuck match.
#guard no (column true [con "X" .index overO (some (pick N N)) true]) "holds a resource"

-- An element of a filled type is checked where the filling can be seen.
#guard ok (column true [con "X" .index (univ 0) (some N),con "s" lin X (some z)])
#guard no (column false [con "X" .index (univ 0) (some N),con "s" lin X (some z)]) "type mismatch"

-- Order alone refuses circles: a type inside its own filler, and a type under an unknown operator.
#guard no (column true [con "X" .index (univ 0) (some (fam "ListX" [])),listX false]) "unknown family"
#guard no (column true [con "X" .index (univ 0) (some (pi .many lin X N))]) "unknown global"
def operator := con "H" .index (pi .many .index (univ 0) (univ 0))
#guard ok (column false [operator,.data "D" false ⟨[],[⟨[.stored ⟨lin,app (global "H") N⟩],[]⟩]⟩])
#guard no (column false [operator,.data "D" false ⟨[],[⟨[.stored ⟨lin,app (global "H") (fam "D" [])⟩],[]⟩]⟩]) "unknown family"
-- Fields stay in Type 0.
#guard no (column false [con "Y" .index (univ 1),.data "D" false ⟨[],[⟨[.stored ⟨lin,global "Y"⟩],[]⟩]⟩]) "type mismatch"

-- A proof that counts nothing is a definition with mode `index`.
def pairT := Expr.sigma lin lin T T
def twice := lam .many lin T (pack pairT (.var 0) (.var 0))
def copy (m : Mode) := con "copy" m (pi .many lin T pairT) (some twice)
#guard ok (column true [copy .index])
#guard no (column true [copy reuse]) "binder usage"
def useCopy := lam .many lin T (app (global "copy") (.var 0))
#guard no (column true [copy .index,con "f" reuse (pi .many lin T pairT) (some useCopy)]) "capture"
#guard no (judge true [copy .index] (pi .many lin T pairT) useCopy) "capture"
#guard ok (column true [copy .index,con "g" .index (pi .many lin T pairT) (some useCopy)])
#guard no (column true [con "law" .index (eqn z z) (some (intro "=N" 0 [z])),con "f" lin (eqn z z) (some (global "law"))]) "global capture"
-- A type may mention it, since nothing is consumed there.
#guard ok (column true [con "law" .index (eqn z z) (some (intro "=N" 0 [z])),
  con "f" reuse (eqn z z) (some (app (lam .many .index (eqn z z) (intro "=N" 0 [z])) (global "law")))])

-- Two Specs that fill each other are no circle when their declarations are not.
#guard ok (column true [con "A.X" .index (univ 0) (some N) true,con "A.ax" reuse (global "A.X") (some z),
  con "B.yx" reuse (global "A.X") (some (global "A.ax")),con "A.ay" reuse (global "A.X") (some (global "B.yx"))])

-- A type that is one part of a group fills a hidden type without indices.
def sorts : Declaration := .data "Sort" true ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
def sort (i : Nat) := intro "Sort" i []
def group : Declaration := .data "G" true ⟨[fam "Sort" []],
  [⟨[.child reuse [sort 1]],[sort 0]⟩,⟨[],[sort 1]⟩,⟨[.child reuse [sort 0],.child reuse [sort 1]],[sort 1]⟩]⟩
def filled := con "X" .index (univ 0) (some (fam "G" [sort 0])) true
def node := intro "G" 0 [intro "G" 1 []]
#guard ok (column true [sorts,group,filled,listX true,con "s" reuse X (some node)])
#guard ok (judge true [sorts,group,filled,listX true,con "s" reuse X (some node)] (fam "ListX" [])
  (intro "ListX" 1 [global "s",intro "ListX" 0 []]))
-- But the list inside the group and the list over the hidden type stay two types.
#guard no (judge true [sorts,group,filled,listX true] (fam "ListX" []) (intro "G" 1 [])) "type mismatch"
-- An index that is a hole is a neutral term. A case stays unless its index is
-- refuted, and what the case says about the hole is an equation.
def succ (t : Expr) := intro "N" 1 [t]
def empty : Declaration := .data "E" true ⟨[],[]⟩
def at_ : Declaration := .data "At" true ⟨[N],[⟨[],[global "s"]⟩]⟩
def sHole := con "s" reuse N
def sIs (t : Expr) := con "s" reuse N (some t)
def At (i : Expr) := fam "At" [i]
/-- `At(S(Z)) → s == S(Z)`: the case is kept and gives the equation. -/
def says := lam .many lin (At (succ z)) (elim "At" [[]]
  (lam .many .index N (lam .many .index (At (.var 0)) (eqn (global "s") (.var 1)))) [intro "=N" 0 [global "s"]] (.var 0))
def saysTy := pi .many lin (At (succ z)) (eqn (global "s") (succ z))
/-- `At(S(Z)) → E`: right where `s` is seen to be `Z`, and nowhere else. -/
def refutes := lam .many lin (At (succ z)) (elim "At" [[]]
  (lam .many .index N (lam .many .index (At (.var 0)) (elim "N" [[],[false]] (lam .many .index N (univ 0))
    [fam "O" [],lam .once lin N (fam "E" [])] (.var 1)))) [intro "O" 0 []] (.var 0))
def refutesTy := pi .many lin (At (succ z)) (fam "E" [])
#guard ok (judge false [sHole,empty,at_] saysTy says)
#guard ok (judge true [sIs z,empty,at_] saysTy says)
#guard ok (judge true [sIs (succ z),empty,at_] saysTy says)
#guard no (judge false [sHole,empty,at_] refutesTy refutes) "type mismatch"
#guard ok (judge true [sIs z,empty,at_] refutesTy refutes)
#guard no (judge true [sIs (succ z),empty,at_] refutesTy refutes) "type mismatch"
#guard no (judge false [sIs z,empty,at_] refutesTy refutes) "type mismatch"
-- A case cannot be left out, even one that is refuted.
def drops := lam .many lin (At (succ z)) (elim "At" [] (lam .many .index N (lam .many .index (At (.var 0)) (fam "E" []))) [] (.var 0))
#guard no (judge true [sIs z,empty,at_] refutesTy drops) "coverage"
-- Two cases that differ only while the holes are unknown: both stay.
def both : Declaration := .data "At" true ⟨[N],[⟨[],[global "s"]⟩,⟨[],[global "r"]⟩]⟩
def rIs (t : Expr) := con "r" reuse N (some t)
def tag := lam .many lin (At z) (elim "At" [[],[]] (lam .many .index N (lam .many .index (At (.var 0)) N)) [z,succ z] (.var 0))
#guard ok (judge false [sHole,con "r" reuse N,both] (pi .many lin (At z) N) tag)
#guard ok (judge true [sIs z,rIs z,both] (pi .many lin (At z) N) tag)
#guard ok (judge true [sIs z,rIs (succ z),both] (pi .many lin (At z) N) tag)
end DeclarationCases
