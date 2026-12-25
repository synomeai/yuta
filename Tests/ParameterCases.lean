import research.Parameters.Check

/-! Families with parameters, cases written out. -/
namespace ParameterCases
open Param
open UK2 (Expr E lin Row Family subst lift)
open UK2.Expr
open YutaUsage (Mode)

def reuse := Mode.pass .reuse
def ok (x : E α) : Bool := x.isOk
def no (x : E α) (why : String) : Bool := match x with | .ok _ => false | .error m => (m.splitOn why).length > 1

def N := fam "N" []
def z := intro "N" 0 []
def s (x : Expr) := intro "N" 1 [x]
def nat : Decl := ⟨"N",0,some [],[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
def token : Decl := ⟨"T",0,none,[],[⟨[],[]⟩]⟩
def T := fam "T" []
def p (a : Expr) : UK2.Field := .stored (.index a)
/-- `List (A : Type)`: the parameter is variable 0 under it, and one more under each field. -/
def list : Decl := ⟨"L",1,some [0],[univ 0],[⟨[p (univ 0)],[.var 0]⟩,
  ⟨[p (univ 0),.stored ⟨lin,.var 0⟩,.child lin [.var 1]],[.var 2]⟩]⟩
def L (a : Expr) := fam "L" [a]
/-- `Eq (A : Type) (x : A) : A → Type`. -/
def eq : Decl := ⟨"=",2,some [],[univ 0,.var 0,.var 1],[⟨[p (univ 0),p (.var 0)],[.var 1,.var 0,.var 0]⟩]⟩
def Eq (a x y : Expr) := fam "=" [a,x,y]
def pair : Decl := ⟨"P",2,some [0,1],[univ 0,univ 0],
  [⟨[p (univ 0),p (univ 0),.stored ⟨lin,.var 1⟩,.stored ⟨lin,.var 1⟩],[.var 3,.var 2]⟩]⟩
def table (ds : List Decl) : E Table := ([nat,token,list,eq,pair] ++ ds).foldlM (fun d f => add d f) []
def judge (a t : Expr) (ds : List Decl := []) : E Unit := do
  let d ← table ds
  discard <| infer d 512 false [] a
  UK2.same (← infer d 512 true [] t).ty a
#guard ok (table [])

-- The same type everywhere: a list of lists of numbers.
def nil (a : Expr) := intro "L" 0 [a]
def cons (a h t : Expr) := intro "L" 1 [a,h,t]
#guard ok (judge (L (L N)) (cons (L N) (cons N z (nil N)) (nil (L N))))
#guard no (judge (L (L N)) (cons (L N) z (nil (L N)))) "type mismatch"
#guard no (judge (L N) (cons N z (nil T))) "type mismatch"

-- `elim` keeps the parameter fixed, so a sum of numbers is written directly.
def add2 (a b : Expr) := elim "N" [[],[true]] (lam .many .index N N) [b,lam .once .index N (lam .once lin N (s (.var 0)))] a
def sum (x : Expr) := elim "L" [[false],[false,false,true]] (lam .many .index (univ 0) (lam .many .index (L N) N))
  [lam .once .index (univ 0) z,
   lam .once .index (univ 0) (lam .once lin N (lam .once .index (L N) (lam .once lin N (add2 (.var 2) (.var 0)))))] x
#guard ok (judge N (sum (cons N (s z) (cons N (s z) (nil N)))))
#guard (UK2.compute (sum (cons N (s z) (cons N (s z) (nil N))))).toOption == some (s (s z))
-- The same function does not apply to a list of tokens.
#guard no (judge N (sum (cons T (intro "T" 0 []) (nil T)))) "type mismatch"

-- A branch may not name the copy of the parameter that reduction hands it.
#guard no (judge (univ 0) (elim "L" [[false],[false,false,false]] (lam .many .index (univ 0) (lam .many .index (L N) (univ 0)))
  [lam .once .index (univ 0) (.var 0),lam .once .index (univ 0) (lam .once .index N (lam .once .index (L N) N))] (nil N))) "through its binder"

-- One equality for every type: transport, and symmetry.
#guard ok (judge (Eq N (add2 (s z) z) (s z)) (intro "=" 0 [N,s z]))
#guard no (judge (Eq N z (s z)) (intro "=" 0 [N,z])) "type mismatch"
def symm := lam .many .index (univ 0) (lam .many .index (.var 0) (lam .many .index (.var 1) (lam .many lin (Eq (.var 2) (.var 1) (.var 0))
  (elim "=" [[false,false]] (lam .many .index (univ 0) (lam .many .index (.var 4) (lam .many .index (.var 5)
     (lam .many .index (Eq (.var 6) (.var 5) (.var 0)) (Eq (.var 7) (.var 1) (.var 6))))))
   [lam .once .index (univ 0) (lam .once .index (.var 4) (intro "=" 0 [.var 5,.var 4]))] (.var 0)))))
def symmTy := pi .many .index (univ 0) (pi .many .index (.var 0) (pi .many .index (.var 1) (pi .many lin (Eq (.var 2) (.var 1) (.var 0))
  (Eq (.var 3) (.var 1) (.var 2)))))
#guard ok (judge symmTy symm)

-- Copying a list needs a type whose values may be copied.
def twice (a : Expr) (m : Mode) := lam .many m (L a) (intro "P" 0 [L a,L a,.var 0,.var 0])
def twiceTy (a : Expr) (m : Mode) := pi .many m (L a) (fam "P" [L (lift 1 a),L (lift 1 a)])
#guard ok (judge (twiceTy N reuse) (twice N reuse))
#guard no (judge (twiceTy T reuse) (twice T reuse)) "sharing requires evidence"
#guard no (judge (twiceTy T lin) (twice T lin)) "binder usage"
-- A family that claims too much about its parameter is refused.
#guard no (table [{list with name := "L'", share := some []}]) "opaque resource"

-- A constructor may not store a type, nor change a parameter.
#guard no (table [⟨"U",0,none,[],[⟨[.stored (.index (univ 0))],[]⟩]⟩]) "above Type"
#guard no (table [⟨"I",0,none,[univ 0],[]⟩]) "above Type"
#guard no (table [⟨"B",1,none,[univ 0],[⟨[p (univ 0),.child lin [L (.var 0)]],[.var 1]⟩]⟩]) "a parameter changes"
-- A family may not be a parameter of another inside its own fields. That is
-- nested recursion, and `List (Node)` in `Node` needs a rule of its own.
#guard no (table [⟨"Node",0,none,[],[⟨[.stored ⟨lin,L (fam "Node" [])⟩],[]⟩]⟩]) "unknown family"
#guard no (table [⟨"Node",0,none,[],[⟨[.stored ⟨lin,L (fam self [])⟩],[]⟩]⟩]) "unknown family"
#guard no (table [⟨self,0,none,[],[]⟩]) "name is taken"

-- A parameter may be a function on types, or a value.
def wrap : Decl := ⟨"W",1,none,[pi .many .index (univ 0) (univ 0)],
  [⟨[p (pi .many .index (univ 0) (univ 0)),.stored ⟨lin,app (.var 0) N⟩],[.var 1]⟩]⟩
def listF := lam .many .index (univ 0) (L (.var 0))
#guard ok (judge (fam "W" [listF]) (intro "W" 0 [listF,cons N z (nil N)]) [wrap])
/-- `Reach (A : Type) (start : A) : A → Type`: the hole as a parameter. -/
def reach : Decl := ⟨"R",2,some [],[univ 0,.var 0,.var 1],[⟨[p (univ 0),p (.var 0)],[.var 1,.var 0,.var 0]⟩]⟩
#guard ok (judge (fam "R" [N,z,z]) (intro "R" 0 [N,z]) [reach])

-- Russell and Hurkens need a constructor that stores a large type, or
-- `Type : Type`. Neither can be declared, also not through a parameter.
#guard no (table [⟨"V",1,none,[univ 1],[⟨[p (univ 1),.stored ⟨lin,.var 0⟩],[.var 1]⟩]⟩]) "above Type"
#guard no (table [⟨"X",1,none,[univ 0],[⟨[p (univ 0),.stored ⟨lin,pi .many .index (univ 0) (.var 1)⟩],[.var 1]⟩]⟩]) "above Type"
end ParameterCases
