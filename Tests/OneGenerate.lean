import Surface.Link

/-! The code generator written in yuta (`Examples/One/Codegen`) must give the
same code as `Surface.Machine.gen`, for every function of the other examples.
Its correctness is proved in yuta itself; this checks that the Lean version,
which runs programs today, agrees with it. -/
namespace Tests.OneGenerate
open Surface UK2 UK2.Expr
open Machine (Code Value)

/-- The family and the tag of each constructor, by its name in the source. -/
abbrev Names := List (String × String × Nat)

private def make (n : Names) (c : String) (xs : List Expr) : E Expr := do
  let some (k,j) := n.lookup c | throw s!"no constructor {c}"
  return .intro k j xs

private def nat (n : Names) : Nat → E Expr
  | 0 => make n "Zero" []
  | i+1 => do make n "Suc" [← nat n i]

private def bit (n : Names) (b : Bool) : E Expr := make n (if b then "On" else "Off") []

private def chain (n : Names) (nil cons : String) (xs : List (List Expr)) : E Expr :=
  xs.foldrM (fun x r => make n cons (x ++ [r])) =<< make n nil []

/-- A checked term, as data for the generator in yuta. -/
private partial def quote (n : Names) (d : Env) (t : Expr) : E Expr := do
  let go := quote n d
  match t with
  | .var i => make n "Var" [← nat n i]
  | .lam _ b _ t => make n "Lam" [← bit n b.live,← go t]
  | .app f x => make n "App" [← go f,← go x]
  | .pack (.sigma b c _ _) x y => make n "Pack" [← bit n b.live,← go x,← bit n c.live,← go y]
  | .split x _ t => make n "Split" [← go x,← go t]
  | .intro k j xs =>
    let some row := (← family d k).rows[j]? | throw "unknown constructor"
    let xs ← (row.fields.zip xs).mapM fun (f,x) => do return [← bit n (f.binding k).mode.live,← go x]
    make n "Intro" [← nat n j,← chain n "NoArgs" "Arg" xs]
  | .elim k routes _ bs x =>
    let arms ← (((← family d k).rows.zip routes).zip bs).mapM fun ((row,bits),b) => do
      let fields ← (row.fields.zip bits).mapM fun (f,r) => do return [← bit n (f.binding k).mode.live,← bit n r,← bit n (keep (f.binding k).mode).live]
      let rec strip : Nat → Expr → E Expr
        | 0,t => pure t
        | m+1,.lam _ _ _ t => strip m t
        | _,_ => throw "expected an abstract branch"
      return [← chain n "NoFields" "Field" fields,← go (← strip (bits.map fun r => if r then 2 else 1).sum b)]
    make n "Elim" [← chain n "NoArms" "Arm" arms,← go x]
  | .fam .. | .pi .. | .sigma .. | .univ _ => make n "Type" []
  | _ => throw "not a closed term"

/-- Code of the Lean generator, as data of the one in yuta. The bits of the
fields come from the family; the Lean code keeps only its name. -/
private partial def code (n : Names) (d : Env) (t : Expr) (c : Code) : E Expr := do
  match c,t with
  | .slot i,_ => make n "Slot" [← nat n i]
  | .absent,_ => make n "Absent" []
  | .fn c,.lam _ _ _ t => make n "Fn" [← code n d t c]
  | .call f x,.app g y => make n "Call" [← code n d g f,← code n d y x]
  | .pair x y,.pack _ u v => make n "Pair" [← code n d u x,← code n d v y]
  | .split x b,.split y _ t => make n "Open" [← code n d y x,← code n d t b]
  | .node _ j cs,.intro _ _ ts =>
    make n "Node" [← nat n j,← chain n "NoCodes" "More" (← (cs.zip ts).mapM fun (c,t) => return [← code n d t c])]
  | .elim routes cs x,.elim k _ _ bs y =>
    let arms ← (((← family d k).rows.zip routes).zip (cs.zip bs)).mapM fun ((row,bits),c,b) => do
      let fields ← (row.fields.zip bits).mapM fun (f,r) => do return [← bit n (f.binding k).mode.live,← bit n r,← bit n (keep (f.binding k).mode).live]
      let rec strip : Nat → Expr → E Expr
        | 0,t => pure t
        | m+1,.lam _ _ _ t => strip m t
        | _,_ => throw "expected an abstract branch"
      return [← chain n "NoFields" "Field" fields,← code n d (← strip (bits.map fun r => if r then 2 else 1).sum b) c]
    make n "Fold" [← chain n "NoCases" "Case" arms,← code n d y x]
  | _,_ => throw "the code has another shape than the term"

private partial def same : Value → Expr → Bool
  | .node k j xs,.intro l i ys => k == l && j == i && xs.length == ys.length && (xs.zip ys).all fun (x,y) => same x y
  | _,_ => false

private def load (files : List String) : IO World := do
  let mut all : List Module := []
  for path in files do all := all ++ (← IO.ofExcept (parse path (← IO.FS.readFile path)))
  let r : Err Built := build all
  return (← IO.ofExcept r).world

def run (groups : List (List String)) : IO Unit := do
  let w ← load ["Examples/One/Codegen/Spec.yuta","Examples/One/Codegen/Direct.yuta"]
  let names : Names := w.insts.flatMap fun i => i.ctors.map fun (c,j) => (c,i.family,j)
  let some gen := w.defs.lookup "Direct.gen" | throw (IO.userError "the generator is missing")
  let outer ← IO.ofExcept (make names "Outer" [])
  let mut count := 0
  for files in groups do
    let p ← load files
    for (key,t) in p.defs do
      let made : E Bool := do
        let lean ← Machine.gen p.env [] t
        let mine ← Machine.load w.env (.app (.app gen outer) (← quote names p.env t))
        return same mine (← code names p.env t lean)
      match made with
      | .ok true => count := count + 1
      | .ok false => throw (IO.userError s!"{key}: the two generators differ")
      | .error e => throw (IO.userError s!"{key}: {e}")
  IO.println s!"{count} functions: the generator in yuta and the one in Lean agree"

/-- Every program among the examples, the generator itself included. -/
def programs : List (List String) :=
  (["Words","Laws","Compiler","Desk","Generic","Handler","Guarded","Switch","History","Traversal",
    "Data/Bits","Data/List","Data/Nat","Data/Spine","Data/Tree"].map ([·])) ++
  [["Codegen/Spec","Codegen/Direct"],
   ["Format/Spec","Format/Direct"],["Format/Spec","Format/Rebuild"],
   ["Frame/Spec","Frame/Direct"],["Frame/Spec","Frame/Routed"],
   ["Lending/Spec","Lending/Promise","Lending/Slots"],["Lending/Spec","Lending/Promise","Lending/Slips"],
   ["Machine/Spec","Machine/Counter"],
   ["Policy/Spec","Policy/High"],["Policy/Spec","Policy/Low"],["Policy/Spec","Policy/Recent"],
   ["Queue/Spec","Queue/Chain"],["Queue/Spec","Queue/Tagged"],
   ["Ring/Spec","Ring/Rotation"],["Sort/Spec","Sort/Direct"]]

end Tests.OneGenerate

def main : IO Unit :=
  Tests.OneGenerate.run (Tests.OneGenerate.programs.map (·.map fun f => s!"Examples/One/{f}.yuta"))
