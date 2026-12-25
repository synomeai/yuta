import research.B52.Resource
import research.B51.Typing

/- Compare generated binders with the independent B5.1 kernel *on open
   terms*. Its ABI places all recursive results after the original fields.
   Direct interleaves the corresponding slots instead. -/
namespace B52.Bridge
open B51
abbrev Constructor := {n : Nat} → List (Term n) → Term n

def finish (out : Term n) : List (Term n) → Term n
  | [] => out
  | A::As => .pi .once lin A (finish (wk out) (As.map wk))
termination_by xs => xs.length
decreasing_by simp

def telescope (ctor : Constructor) (c : YutaUsage.Calls) (A self M : Term n)
    (fields pending : List (Term n)) : List Op → Term n
  | [] => finish (.app M (ctor fields)) pending
  | o::os =>
    let dom := if o == .payload then A else self
    let pending' := if o == .down then (pending.map wk) ++ [.app (wk M) (.var 0)] else pending.map wk
    .pi c (if o == .down then .index else lin) dom
      (telescope ctor .once (wk A) (wk self) (wk M) (fields.map wk ++ [.var 0]) pending' os)

def applyStep (descend : Term n → Term n) (s : Term n) (os : List Op) (xs : List (Term n)) :=
  let results := (os.zip xs).filterMap fun (o,x) => if o == .down then some (descend x) else none
  (xs ++ results).foldl Term.app s

-- The only shape adapters: which fields inhabit the old fixed slots?
def fields : Shape → List YutaRun.Direct.Field
  | .unit => []
  | .unary => [.child]
  | .chain => [.param,.child]
  | .binary => [.param,.child,.child]

def pack (k : Key) : Constructor := fun xs => match xs with
  | [l] => .node k (.base k) l (.base k)
  | [a,l] => .node k a l (.base k)
  | [a,l,r] => .node k a l r
  | _ => .base k

def unpack (k : Key) (a l r : Term n) := match k.shape with
  | .unit => []
  | .unary => [l]
  | .chain => [a,l]
  | .binary => [a,l,r]

def ops (k : Key) := schedule (fun _ => true) (fields k.shape)
def derive (k : Key) (M : Term n) :=
  telescope (pack k) .many (.ref natK) (.ref k) M [] [] (ops k)

theorem sameType (k : Key) (nz : k.shape ≠ .unit) (M : Term n) :
    derive k M = methodTy k M := by
  cases k with
  | mk slot sh =>
    cases sh <;> first | exact absurd rfl nz | simp [derive,ops,fields,schedule,telescope,finish,pack,methodTy,wk,ren,lin] <;> repeat constructor

theorem sameStep (k : Key) (nz : k.shape ≠ .unit) (M z s a l r : Term n) :
    applyStep (.elim k M z s) s (ops k) (unpack k a l r) = step k M z s a l r := by
  cases k with | mk _ sh => cases sh <;> first | exact absurd rfl nz | rfl

theorem sameCost (k : Key) (z s x : YutaUsage.D) :
    x + (if calls (ops k) > 1 then many.weight else 1) * z + many.weight * s =
      charge k.shape z s x := by
  cases k with | mk _ sh => cases sh <;> rfl

-- Recover substitution stability, not just agreement on closed test data.
theorem stable (k : Key) (e : k.shape ≠ .unit) (M : Term n) (σ : Sub n m) :
    sub σ (derive k M) = derive k (sub σ M) := by
  rw [sameType k e, sameType k e, Logic.subMethod]
end B52.Bridge
