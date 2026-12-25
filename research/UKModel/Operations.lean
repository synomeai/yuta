import research.UKModel.Replay
namespace UKModel
open UK2 UK2.Expr

-- These are ordinary shareable mathematical values, not capabilities.
def N := fam "N" []
def z := intro "N" 0 []
def s (x : Expr) := intro "N" 1 [x]
def nat (n : Nat) := Nat.repeat s n z
def B := fam "Bit" []
def bit (b : Bool) := intro "Bit" (if b then 1 else 0) []
def L := fam "Seq" []
def nil := intro "Seq" 0 []
def cons (x xs : Expr) := intro "Seq" 1 [x,xs]
def eqN (x y : Expr) := fam "EqN" [x,y]
def eqL (x y : Expr) := fam "EqL" [x,y]

def library : E Env := do
  let d ← declareData {} "N" ⟨[],[⟨[],[]⟩,⟨[.child shared []],[]⟩]⟩
  let d ← declareData d "Bit" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
  let d ← declareData d "Seq" ⟨[],[⟨[],[]⟩,⟨[.stored ⟨shared,N⟩,.child shared []],[]⟩]⟩
  -- A recursive hypothesis inherits the child's mode. Register the exact
  -- equality declaration as transparent data before sharing an IH.
  let eq ← equality d "EqN" N
  let d ← declareData d "EqN" (← family eq "EqN")
  let d ← equality d "EqL" L
  declareData d "Holds" ⟨[B],[⟨[],[bit true]⟩]⟩

def recN (out base stepFn x : Expr) :=
  elim "N" [[],[true]] (lam .many .index N out)
    [base,lam .once .index N (lam .once shared out stepFn)] x
def add := lam .many shared N (lam .many shared N
  (recN N (.var 0) (s (.var 0)) (.var 1)))
def recL (out base stepFn x : Expr) :=
  elim "Seq" [[],[false,true]] (lam .many .index L out)
    [base,lam .once shared N (lam .once .index L (lam .once shared out stepFn))] x
def cat := lam .many shared L (lam .many shared L
  (recL L (.var 0) (cons (.var 2) (.var 0)) (.var 1)))
def size := lam .many shared L (recL N z (s (.var 0)) (.var 0))
def len (x : Expr) := app size x
def chooseN (out v a b : Expr) := elim "N" [[],[false]] (lam .many .index N out)
  [a,lam .once shared N b] v
-- Recursion into a function space, followed by one inspection of the RHS.
def less := lam .many shared N (recN (pi .many shared N B)
  (lam .many shared N (chooseN B (.var 0) (bit false) (bit true)))
  (lam .many shared N (chooseN B (.var 0) (bit false) (app (.var 2) (.var 0))))
  (.var 0))
def choose (out v a b : Expr) := elim "Bit" [[],[]] (lam .many .index B out) [b,a] v

def lengthCat (d : Env) : E Unit := do
  let law := fun x y => eqN (len (apps cat [x,y])) (apps add [len x,len y])
  let mot := lam .many .index L (law (.var 0) (.var 2))
  let body ← derive d [⟨shared,L⟩,.index L] "Seq" .recurse mot (.var 0)
    [reflAt "EqN" (len (.var 1)),congruent "EqN" "EqN" N s (.var 0)]
  let goal := pi .once .index L (pi .once shared L (law (.var 0) (.var 1)))
  let cert := lam .once .index L (lam .once shared L body)
  discard <| Request.fill ⟨[],goal⟩ d cert
  discard <| replay d goal cert 512
  reject "drop RHS length" "type mismatch" (Request.fill
    ⟨[],pi .once .index L (pi .once shared L (eqN (len (apps cat [.var 0,.var 1])) (len (.var 0))))⟩ d cert)

-- Given length(xs) = 0, split xs. Under cons, transport along that equality
-- through (fun k => if k = 0 then [] else xs), with no large elimination.
def emptyBySize (d : Env) : E Unit := do
  let goal := fun x => pi .once lin (eqN (len x) z) (eqL (lift 1 x) nil)
  let base := lam .once lin (eqN z z) (congruent "EqN" "EqL" N (fun _ => nil) (.var 0))
  let xs := cons (.var 1) (.var 0)
  let guardList := fun k depth => chooseN L k nil (lift (depth+1) xs)
  let rel := lam .many .index N (lam .many .index N (lam .many .index (eqN (.var 1) (.var 0))
    (eqL (guardList (.var 2) 4) (guardList (.var 1) 4))))
  let diag := lam .once .index N (reflAt "EqL" (guardList (.var 0) 2))
  let stepCase := lam .once lin (eqN (len xs) z) (elim "EqN" [[false]] rel [diag] (.var 0))
  let body ← derive d [⟨shared,L⟩] "Seq" .inspect (lam .many .index L (goal (.var 0)))
    (.var 0) [base,stepCase]
  let target := pi .once shared L (goal (.var 0))
  let cert := lam .once shared L body
  discard <| Request.fill ⟨[],target⟩ d cert
  discard <| replay d target cert 512
  discard <| Request.fill ⟨[],eqL nil nil⟩ d (apps cert [nil,reflAt "EqN" z])
  reject "wrong empty premise" "type mismatch" (Request.fill ⟨[],eqL (cons z nil) nil⟩ d
    (apps cert [cons z nil,reflAt "EqN" z]))

-- An open inequality, not a finite range check. A certificate producer can
-- justify "there is room" by exhibiting n = used + succ remaining.
def room (d : Env) : E Unit := do
  let atBound := fun used bound => fam "Holds" [apps less [used,bound]]
  let full := fun x y => apps add [x,s y]
  let mot := lam .many .index N (atBound (.var 0) (full (.var 0) (.var 2)))
  let step ← derive d [⟨shared,N⟩,.index N] "N" .recurse mot (.var 0)
    [intro "Holds" 0 [],.var 0]
  let aux := lam .once .index N (lam .once shared N step)
  let goal := pi .once .index N (pi .once shared N (atBound (.var 0) (full (.var 0) (.var 1))))
  discard <| Request.fill ⟨[],goal⟩ d aux
  -- Transport along EqN (used + succ remaining) n.
  let bound := full (.var 2) (.var 1)
  let premise := eqN bound (.var 0)
  let transport := lam .many .index N (lam .many .index N
    (lam .many .index (eqN (.var 1) (.var 0))
      (pi .once lin (atBound (.var 6) (.var 2)) (atBound (.var 7) (.var 2)))))
  let diag := lam .once .index N (lam .once lin (atBound (.var 4) (.var 0)) (.var 0))
  let rewriteProof := elim "EqN" [[false]] transport [diag] (.var 0)
  let body := app rewriteProof (apps aux [.var 2,.var 3])
  let statement := pi .once shared N (pi .once .index N (pi .once .index N
    (pi .once lin premise (atBound (.var 3) (.var 1)))))
  let cert := lam .once shared N (lam .once .index N (lam .once .index N
    (lam .once lin premise body)))
  discard <| Request.fill ⟨[],statement⟩ d cert
  discard <| replay d statement cert 512
  reject "full is not room" "type mismatch" (Request.fill
    ⟨[],atBound z z⟩ d (apps cert [z,z,z,reflAt "EqN" z]))

def operations : E Unit := do
  let d ← library
  let arr := pi .many shared
  for (t,a) in [(add,arr N (arr N N)),(cat,arr L (arr L L)),(size,arr L N),
      (less,arr N (arr N B))] do
    discard <| Request.fill ⟨[],a⟩ d t
  for i in [:5] do
    for j in [:5] do
      let lt := apps less [nat i,nat j]
      same lt (bit (decide (i < j)))
      same (apps add [nat i,nat j]) (nat (i+j))
      let v := choose N lt (nat i) (nat j)
      discard <| Request.fill ⟨[],N⟩ d v
      same v (nat (min i j))
  let on := intro "Holds" 0 []
  let holds := fun x y => fam "Holds" [apps less [x,y]]
  discard <| Request.fill ⟨[],holds z (s z)⟩ d on
  reject "false order" "type mismatch" (Request.fill ⟨[],holds z z⟩ d on)
  let a := sigma shared shared L N
  let pair := pack a (cons z nil) (s z)
  for (ty,ix,v) in [(L,1,cons z nil),(N,0,s z)] do
    let t := Expr.split pair ty (.var ix)
    discard <| Request.fill ⟨[],ty⟩ d t
    same t v
  let goal := sigma .index lin N (sigma lin lin (eqN (.var 0) z) (holds (.var 1) (s z)))
  let witness := pack goal z (pack (sigma lin lin (eqN z z) (holds z (s z))) (reflAt "EqN" z) on)
  discard <| Request.fill ⟨[],goal⟩ d witness
  reject "invalid witness" "type mismatch" (Request.fill ⟨[],goal⟩ d
    (pack goal (s z) (pack (sigma lin lin (eqN z z) (holds z (s z))) (reflAt "EqN" z) on)))
  discard <| infer d 512 true []
    (elim "Bit" [[],[]] (lam .many .index B (.univ 0)) [N,L] (bit true))
  reject "branch outside the motive's universe" "type mismatch" (infer d 512 true []
    (elim "Bit" [[],[]] (lam .many .index B (.univ 0)) [N,.univ 0] (bit true)))
  reject "universe as family index" "type mismatch" (equality d "EqType" (.univ 0))
  reject "unrestricted implication" "binder usage" (Request.fill
    ⟨[],pi .once lin (eqN z z) (eqN z z)⟩ d (lam .once lin (eqN z z) (reflAt "EqN" z)))
  room d
  lengthCat d
  emptyBySize d

end UKModel
