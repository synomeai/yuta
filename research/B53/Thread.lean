import research.B53.Capture

namespace B53.Thread
open Examples
def L : Key := ⟨1,Tests.Direct.listD⟩
def ds := [natK.decl,L.decl,T.decl]
def S : Term n := .ref L
def cons (x xs : Term n) : Term n :=
  .node L Tests.Direct.consTag (fun i => if i.val = 0 then x else xs)
def encode : List Nat → Term 0
  | [] => .node L Tests.Direct.nilTag Fin.elim0
  | x::xs => cons (num x) (encode xs)

-- For Fork, right IH = 1 and left IH = 3 under the state lambda.
-- Raw subtrees (2 and 4) are indices. There is no shared state in the arms.
def program (body : Term 6) : Term 0 :=
  .lam .many lin (.ref T)
    (.elim T [[],[true,true]] (constM T (.pi .once lin S S))
      (fun j => if j.val = 0 then
         .lam .once lin N (.lam .once lin S (cons (.var 1) (.var 0)))
       else .lam .once .index (.ref T) (.lam .once lin (.pi .once lin S S)
         (.lam .once .index (.ref T) (.lam .once lin (.pi .once lin S S)
           (.lam .once lin S body))))) (.var 0))

def leftFirst := program (.app (.var 1) (.app (.var 3) (.var 0)))
def rightFirst := program (.app (.var 3) (.app (.var 1) (.var 0)))

inductive Input
  | tip (x : Nat)
  | branch (l r : Input)

def trees : Nat → List Input
  | 0 => [.tip 0,.tip 1]
  | n+1 => (List.finRange (n+1)).flatMap fun i =>
    (trees i.val).flatMap fun l => (trees (n-i.val)).map (.branch l)
termination_by n => n
decreasing_by all_goals omega

def term : Input → Term 0
  | .tip x => leaf (num x)
  | .branch l r => fork (term l) (term r)
def leaves : Input → List Nat
  | .tip x => [x]
  | .branch l r => leaves l ++ leaves r

def thread : Input → List Nat → List Nat
  | .tip x,s => x::s
  | .branch l r,s => thread r (thread l s)

theorem order (t : Input) (s : List Nat) : thread t s = (leaves t).reverse ++ s := by
  induction t generalizing s <;> simp_all [leaves,thread]

def append : Term n :=
  .lam .once lin S (.lam .once lin S
    (.elim L [[],[false,true]] (constM L S) (fun j =>
      if j.val = 0 then .var 0 else .lam .once lin N (.lam .once .index S
        (.lam .once lin S (cons (.var 2) (.var 0))))) (.var 1)))

def test : E Unit := do
  let inputs := (List.range 4).flatMap trees
  unless inputs.length == 102 do throw "coverage"
  for x in inputs do
    for (f,ys) in [(leftFirst,(leaves x).reverse),(rightFirst,leaves x)] do
      let t := Term.app (.app f (term x)) (encode [2])
      let w := encode (ys ++ [2])
      expect ds t S w
      let a ← checked ds t
      unless (← quoteData 256 (← Eval.run Capture.trim 256 [] a.code)) == w do throw "trim"
  -- Both IHs are used but the initial state is supplied twice.
  let _ ← checked ds append
  let dup : Term 6 := .app (.app append
    (.app (.var 1) (.var 0))) (.app (.var 3) (.var 0))
  reject ds (program dup) "binder usage"
  reject ds (program (.app (.var 3) (.var 0))) "binder usage"
  reject ds (program (.app (.var 1) (.app (.var 1) (.var 0)))) "binder usage"

#eval test
#guard test.isOk
end B53.Thread

namespace B53.Thread
-- A leaf may update arbitrary abstract state and emit an ordered trace.
-- This is the specification of the fold, not a theorem about Eval.run.
def sequential (step : σ → Nat → σ) : Input → σ → σ
  | .tip x,s => step s x
  | .branch l r,s => sequential step r (sequential step l s)

theorem sequential_fold (step : σ → Nat → σ) (t : Input) (s : σ) :
    sequential step t s = (leaves t).foldl step s := by
  induction t generalizing s <;> simp_all [sequential,leaves]

example : thread (.branch (.tip 0) (.tip 1)) [2] ≠
    thread (.branch (.tip 1) (.tip 0)) [2] := by decide
end B53.Thread
