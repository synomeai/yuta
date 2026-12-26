import Yuta.Kernel.UK2.Request
namespace UK25
open UK2

-- The observation is data only. It includes constructor identity and
-- ordering. It says nothing about timing, allocation or closures.
inductive View where
  | node (family : String) (tag : Nat) (fields : List View)
  | pair (fields : List View)
  deriving BEq, Repr

def visible (m : YutaUsage.Mode) (x : Expr) := if m.live then [x] else []

def retained (xs : List (YutaUsage.Mode × Expr)) :=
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

end UK25
