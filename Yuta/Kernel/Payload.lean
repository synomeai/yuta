import Yuta.Kernel.Environment
namespace Yuta.Observation
open Yuta.Term

-- The observation is data only. It includes constructor identity and
-- ordering. It says nothing about timing, allocation or closures.
inductive View where
  | node (family : String) (tag : Nat) (fields : List View)
  | pair (fields : List View)
  deriving Repr

namespace View
mutual
def same : View → View → Bool
  | .node a i xs,.node b j ys => a == b && i == j && allSame xs ys
  | .pair xs,.pair ys => allSame xs ys
  | _,_ => false
def allSame : List View → List View → Bool
  | [],[] => true
  | x::xs,y::ys => same x y && allSame xs ys
  | _,_ => false
end

mutual
theorem same_iff (x y : View) : same x y = true ↔ x = y := by
  cases x <;> cases y <;> simp only [same,allSame_iff,Bool.and_eq_true,beq_iff_eq,
    View.node.injEq,View.pair.injEq,and_assoc] <;> simp
theorem allSame_iff (xs ys : List View) : allSame xs ys = true ↔ xs = ys := by
  cases xs <;> cases ys <;> simp only [allSame,same_iff,allSame_iff,Bool.and_eq_true,
    List.cons.injEq] <;> simp
end
instance : BEq View := ⟨same⟩

instance : LawfulBEq View where
  eq_of_beq := (same_iff ..).mp
  rfl := (same_iff ..).mpr rfl
end View

def visible (m : YutaUsage.Grant) (x : Expr) := if m.live then [x] else []

def retained (xs : List (YutaUsage.Grant × Expr)) :=
  xs.flatMap fun (m,x) => visible m x

def payload (d : Env) : Nat → Expr → E View
  | 0,_ => throw "projection budget"
  | n+1,t => do
    let go := payload d n
    match t with
    | .intro id j xs =>
      let f ← family d id
      let some row := f.rows[j]? | throw "tag"
      unless row.fields.length == xs.length do throw "arity"
      let args := retained ((row.fields.zip xs).map fun (b,x) => ((b.binding id).mode,x))
      return .node id j (← args.mapM go)
    | .pack (.sigma b c _ _) x y =>
      return .pair (← (visible b x ++ visible c y).mapM go)
    | _ => throw "expected first-order data"

end Yuta.Observation
