import research.B53.Bridge
import research.B54.Lower
import research.B53.Thread
import research.ExecutionReview.Interface

namespace B54.Differential
open B53 B53.Examples
open YutaRun.Direct (Decl row)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Decode tags by running the selector against distinct atoms. No knowledge of
-- the lambda representation or closure environment is required.
def tag (n : Nat) (sel : YutaRun.Value) : E Nat := do
  let xs := List.range n
  let env := sel :: xs.map (fun i => YutaRun.Value.atom (.input i) 0)
  let observe := xs.foldl (fun c i => YutaRun.Code.app c (.slot (i+1))) (.slot 0)
  let .atom (.input j) _ ← YutaRun.eval (n+8) env observe | throw "selector"
  return j

def data : Nat → Term 0 → YutaRun.Value → E Unit
  | n+1,.node k j xs,.pair sel payload => do
    unless (← tag k.decl.shape.rows.length sel) == j.val do throw "wrong tag"
    let mut rest := payload
    for i in List.finRange (row k.decl j).length do
      let .pair v more := rest | throw "too few fields"
      data n (xs i) v
      rest := more
    let .pair .absent .absent := rest | throw "unexpected fields"
  | n+1,.pack _ x y,.pair u v => do data n x u; data n y v
  | _,_,_ => .error "not expected data"

def compare (ds : List Decl) (t w : Term 0) : E Unit := do
  let a ← checked ds t
  let ref ← quoteData 256 (← run 256 [] a.code)
  unless ref == w do throw "reference"
  let vm ← compile ds t
  data 256 w (← YutaRun.eval 1024 [] vm)

def pureTest : E Unit := do
  let ds := [natK.decl]
  for b in [YutaUsage.Mode.index,many] do
    let f := ExecutionReview.Interface.outer b
    let .lam flag (.lam true (.slot 0)) ← compile ds f | throw "ABI"
    unless flag == b.live do throw "flag"
    compare ds (ExecutionReview.Interface.applyTwice b) (num 7)
  let .error "no runtime representation" := compile ds (.univ 0) | throw "universe"
  let .error "no runtime representation" := compile ds (ExecutionReview.Interface.callType many)
    | throw "unrepresented live argument"
  compare ds (.app (ExecutionReview.Interface.callType .index) (num 2)) (num 2)
  let code ← compile ds (.app Capture.pairClos (num 5))
  let .pair l r ← YutaRun.eval 128 [] code | throw "closures"
  for i in List.range 8 do
    let v ← YutaRun.eval 128 [] (← compile ds (num i))
    for (f,expected) in [(l,i+5),(r,i)] do
      let out ← YutaRun.eval 256 [f,v] (.app (.slot 0) (.slot 1))
      data 64 (num expected) out
  return ()

def test : E Unit := do
  pureTest
  let via ← Bridge.build Bridge.src
  let direct ← Bridge.build (Bridge.src.replace "join(Give(l, x, r))" "Node(r, x, l)")
  for t in (List.range 4).flatMap B50Replay.all do
    let x := Bridge.tree t
    let y := Bridge.tree (B50Replay.expected t)
    for a in [via,direct] do
      compare Bridge.ds (.app a x) y
      for b in [via,direct] do
        compare Bridge.ds (.app b (.app a x)) x
  let ds := (← B52.Examples.read B52.Examples.src).map (·.decl)
  let [_,l,_,d] := ds | throw "families"
  let L : Key := ⟨1,l⟩
  let P : Key := ⟨3,d⟩
  let a ← node P 1 [num 2]
  let b ← node P 2 [num 4,a]
  let c ← node P 3 [b,← node P 0 []]
  let packet ← node P 4 [c,zero,a,num 1,b]
  let tree := fork (fork (leaf zero) (leaf (num 1))) (fork (leaf (num 2)) (leaf (num 3)))
  let list ← node L 1 [num 3,← node L 0 []]
  let mut count := 0
  for (k,v) in [(natK,num 3),(L,list),(T,tree),(P,packet)] do
    for m in List.range (2^(B52.Examples.positions k.decl).length) do
      compare ds (.app (← rebuild k (maskFor k m)) v) v
      count := count + 1
  unless count == 72 do throw "coverage"
  compare ds (.app (turn 1) tree)
    (fork (fork (leaf (num 2)) (leaf (num 3))) (fork (leaf (num 1)) (leaf zero)))
  for i in [0,2] do
    let .error "binder usage" := compile ds (turn i) | throw "duplicated or erased"
  for n in List.range 7 do
    compare ds (.app (.app (replicate many) (num 2)) (num n)) (tuples 2 n)
    for m in List.range 7 do
      compare ds (.app (.app plus (num n)) (num m)) (num (n+m))
      compare ds (.app (.app (addCase false) (num n)) (num m)) (num (n-1+m))
  let pr := inductionAt (num 4) false
  compare ds (.app (.app pr (constM natK N)) (num 7)) (num 7)
  for x in (List.range 4).flatMap Thread.trees do
    for (f,ys) in [(Thread.leftFirst,(Thread.leaves x).reverse),(Thread.rightFirst,Thread.leaves x)] do
      compare ds (.app (.app f (Thread.term x)) (Thread.encode [2])) (Thread.encode (ys ++ [2]))
  return ()

#eval test
#guard test.isOk
end B54.Differential
