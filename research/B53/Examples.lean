import research.B53.Run
import research.B52.Examples

namespace B53.Examples
open YutaRun.Direct (Tag row Decl)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def arrayOf (xs : List α) (n : Nat) : E (Fin n → α) := do
  if h : xs.length = n then return fun i => xs.get (i.cast h.symm)
  throw "arity"

def node (k : Key) (tag : Nat) (xs : List (Term n)) : E (Term n) := do
  if h : tag < k.decl.shape.rows.length then
    let j : Tag k.decl := ⟨tag,h⟩
    return .node k j (← arrayOf xs _)
  throw "tag"

-- A client synthesizes identity branches solely from the generated types.
def arm (k : Key) (j : Tag k.decl) : Nat → Term n → List (Term n) → E (Term n)
  | 0,_,_ => .error "arm budget"
  | a+1,.pi c b A B,xs => do
    let vs := xs.map wk
    let ys := if b == .index then vs else vs ++ [.var 0]
    return .lam c b A (← arm k j a B ys)
  | _+1,_,xs => node k j.val xs

def constM (k : Key) (A : Term n) := Term.lam .many .index (.ref k) (wk A)
def rawRebuild (k : Key) (p : Routes) : E (Term 0) := do
  let M : Term 1 := constM k (.ref k)
  let bs ← YutaRun.Direct.Elim.collect (B := fun _ : Tag k.decl => Term 1)
    fun j => arm k j (2*(row k.decl j).length+1) (methodTy k p M j) []
  return .lam .many lin (.ref k) (.elim k p M bs (.var 0))

def rebuild (k : Key) (p : Routes) := rawRebuild k (canonical k p)

def maskFor (k : Key) (m : Nat) : Routes :=
  (List.finRange k.decl.shape.rows.length).map fun j =>
    (List.range (row k.decl j).length).map (B52.Examples.choose k.decl m j)

def empty : Scope 0 := ⟨Fin.elim0,Fin.elim0⟩
def checked (ds : List Decl) (t : Term 0) := infer ds true empty t
def expect (ds : List Decl) (t A v : Term 0) : E Unit := do
  let a ← checked ds t
  same a.ty A
  let u := reduce 80 t
  let b ← checked ds u
  same b.ty A
  unless (← quoteData 256 (← run 256 [] a.code)) == v do throw "runtime"
  unless (← quoteData 256 (← run 256 [] b.code)) == v do throw "reduced runtime"

def reject (ds : List Decl) (t : Term 0) (why : String) : E Unit := do
  match checked ds t with
  | .ok _ => throw s!"accepted {why}"
  | .error s => unless s == why do throw s!"expected {why}, got {s}"

def N : Term n := .ref natK
def zero : Term n := .node natK Tests.Direct.z Fin.elim0
def succ (x : Term n) : Term n := .node natK Tests.Direct.s (fun _ => x)
def num : Nat → Term n | 0 => zero | i+1 => succ (num i)
def both (z s : Term n) (j : Tag natK.decl) := if j.val = 0 then z else s
def recN : Routes := [[],[true]]
def plus : Term n :=
  .lam .many lin N (.lam .once lin N (.elim natK recN (constM natK N)
    (both (.var 0) (.lam .once .index N (.lam .once lin N (succ (.var 0))))) (.var 1)))

-- Same external argument, in mutually exclusive branches or at every depth.
def addCase (recur : Bool) : Term 0 :=
  let b : Term 3 := .app (.app plus (.var 0)) (.var 1)
  .lam .many lin N (.lam .once lin N (.elim natK (if recur then recN else []) (constM natK N)
    (both (.var 0) (if recur then .lam .once .index N (.lam .once lin N (.app (.app plus (.var 0)) (.var 2)))
       else .lam .once lin N b)) (.var 1)))

-- Sigma chain with Nat as its terminal sentinel.
def vec (x : Term n) : Term n :=
  .elim natK recN (constM natK (.univ 0)) (both N
    (.lam .once .index N (.lam .once lin (.univ 0) (.sigma lin lin N (.var 1))))) x

def replicate (mode : YutaUsage.Mode) : Term 0 :=
  .lam .many mode N (.lam .once lin N
    (.elim natK recN (.lam .many .index N (vec (.var 0))) (both zero
      (.lam .once .index N (.lam .once lin (vec (.var 0))
        (.pack (vec (succ (.var 1))) (.var 3) (.var 0))))) (.var 0)))

def tuples (x : Nat) : Nat → Term 0
  | 0 => zero
  | n+1 => .pack (.univ 0) (num x) (tuples x n)

def T : Key := ⟨2,Tests.Direct.treeD⟩
def leaf (x : Term n) : Term n := .node T Tests.Direct.leaf fun _ => x
def fork (x y : Term n) : Term n := .node T Tests.Direct.fork fun i => if i.val = 0 then x else y
def joiner : Term n := .lam .many lin (.ref T) (.lam .once lin (.ref T) (fork (.var 1) (.var 0)))
def turn (i : Fin 3) : Term 0 :=
  .lam .many lin (.ref T) (.elim T [[],[true,false]] (constM T (.ref T))
    (fun j => if j.val = 0 then .lam .once lin N (leaf (.var 0)) else
      .lam .once .index (.ref T) (.lam .once lin (.ref T) (.lam .once lin (.ref T)
        (.app (.app joiner (.var 0)) (.var i.castSucc))))) (.var 0))

-- Same higher-order induction task as B52. P is abstract in each arm.
def family : Term n := .pi .many .index N (.univ 0)
def goal (v : Term n) : Term n :=
  let X := Term.app (.var 0) (wk v)
  .pi .once .index family (.pi .once lin X (wk X))

def inductionAt (v : Term 0) (wrong : Bool) : Term 0 :=
  let target : Term 2 := if wrong then .var 1 else succ (.var 1)
  let X := Term.app (.var 0) (wk target)
  let base : Term 0 := .lam .once .index family (.lam .once lin (.app (.var 0) zero) (.var 0))
  let step : Term 0 := .lam .once .index N (.lam .once lin (goal (.var 0))
    (.lam .once .index family (.lam .once lin X
      (.app (.app (.var 2) (.lam .many .index N (wk (wk X)))) (.var 0)))))
  .elim natK recN (.lam .many .index N (goal (.var 0))) (both base step) v

def extra (ds : List Decl) (k : Key) : E Unit := do
  let pr := inductionAt (num 4) false
  expect ds (.app (.app pr (constM natK N)) (num 7)) N (num 7)
  reject ds (inductionAt zero true) "no common reduct within budget"
  let mut ok := 0
  for m in List.range 64 do
    let p := maskFor k m
    for b in List.range 32 do
      let c : Tag k.decl → YutaUsage.Q := fun j => if b.testBit j.val then 1 else 0
      let wanted := decide (∀ j, B52.calls (ops k p j) ≤ 1 ∧
        count (c j) = 1 - B52.calls (ops k p j))
      unless (grade k p c == 1) == wanted do throw "linear criterion"
      if wanted then ok := ok+1
  unless ok == 24 do throw s!"linear count {ok}"
  -- Redundant routing syntax changes conversion on neutral terms.
  let u ← rawRebuild natK []
  let v ← rawRebuild natK [[],[false]]
  if (same u v).isOk then throw "route counterexample changed"
  same (← rebuild natK []) (← rebuild natK [[],[false]])
  same (← rebuild k []) (← rebuild k [[true],[true],[true,false,true]])
  for f in [u,v] do expect ds (.app f (num 3)) N (num 3)
  unless !(node (n := 0) k 4 []).isOk && !(node (n := 0) k 5 []).isOk do throw "boundary"

def test : E Unit := do
  let ds := (← B52.Examples.read B52.Examples.src).map (·.decl)
  let [_,l,_,d] := ds | throw "families"
  let L : Key := ⟨1,l⟩
  let P : Key := ⟨3,d⟩
  extra ds P
  let a ← node P 1 [num 2]
  let b ← node P 2 [num 4,a]
  let c ← node P 3 [b,← node P 0 []]
  let packet ← node P 4 [c,zero,a,num 1,b]
  let tree := fork (fork (leaf zero) (leaf (num 1))) (fork (leaf (num 2)) (leaf (num 3)))
  let list ← node L 1 [num 3,← node L 0 []]
  let mut tested := 0
  for (k,v) in [(natK,num 3),(L,list),(T,tree),(P,packet)] do
    for m in List.range (2^(B52.Examples.positions k.decl).length) do
      let f ← rebuild k (maskFor k m)
      let t := Term.app f v
      expect ds t (.ref k) v
      same (reduce 80 t) v
      tested := tested + 1
  unless tested == 72 do throw "coverage"
  expect ds (.app (turn 1) tree) (.ref T)
    (fork (fork (leaf (num 2)) (leaf (num 3))) (fork (leaf (num 1)) (leaf zero)))
  reject ds (turn 0) "binder usage"
  reject ds (turn 2) "binder usage"
  reject ds (.ref ⟨3,T.decl⟩) "unknown family"
  reject (ds ++ [T.decl]) (.app (turn 1) (← node ⟨4,T.decl⟩ 0 [zero])) "no common reduct within budget"
  reject ds (← node L 1 [tree,list]) "no common reduct within budget"
  reject ds (replicate lin) "binder usage"
  reject ds (addCase true) "binder usage"
  for n in List.range 7 do
    expect ds (.app (.app (replicate many) (num 2)) (num n)) (vec (num n)) (tuples 2 n)
    for m in List.range 7 do
      expect ds (.app (.app plus (num n)) (num m)) N (num (n+m))
      expect ds (.app (.app (addCase false) (num n)) (num m)) N (num (n-1+m))
  return ()

#eval test
#guard test.isOk
end B53.Examples
