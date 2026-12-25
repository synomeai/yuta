import research.UK35.Bridge

/-! Sequential composition of verified first-order constructor equations.
Only the endpoints survive. Each meeting is checked before projecting. -/
namespace YutaLang.Symbolic
open Rows Laws

structure Clause where
  lhs : Node
  rhs : Node
  vars : List String

abbrev Bindings := List (String × Node)

-- Substitution is simultaneous. Never substitute into a term just inserted.
partial def subst (env : Bindings) : Node → Node
  | .call x [] => (env.lookup x).getD (.call x [])
  | .call c xs => .call c (xs.map (subst env))

private partial def leaves (vars : List String) : Node → List String
  | .call x [] => if vars.contains x then [x] else []
  | .call _ xs => xs.flatMap (leaves vars)

private def validate (c : Clause) : E Unit := do
  let inputs := leaves c.vars c.lhs
  let outputs := leaves c.vars c.rhs
  unique "input leaf" inputs
  unique "output leaf" outputs
  unless inputs.mergeSort == c.vars.mergeSort && outputs.mergeSort == c.vars.mergeSort do
    throw "unresolved: composition requires each symbolic field once on each side"

private def rename (c : Clause) (avoid : List String) : Clause := Id.run do
  let mut next := 0
  let mut env := []
  let mut names := []
  for x in c.vars do
    let mut name := s!"v{next}"
    for _ in [:avoid.length] do
      if !avoid.contains name then break
      next := next+1
      name := s!"v{next}"
    names := name::names
    env := (x,Node.call name [])::env
    next := next+1
  return ⟨subst env c.lhs,subst env c.rhs,names.reverse⟩

-- The two patterns have disjoint variables, each appearing exactly once.
-- Consequently bindings from sibling positions are independent and no
-- variable in the range of one binding is solved by another binding.
private partial def meet (vars : List String) : Node → Node → Option Bindings
  | a@(.call x xs), b@(.call y ys) => do
    if vars.contains y then return [(y,a)]
    if vars.contains x then return [(x,b)]
    guard (x == y && xs.length == ys.length)
    return (← (xs.zip ys).mapM fun (u,v) => meet vars u v).flatten

def join (avoid : List String) (a b : Clause) : E (Option Clause) := do
  validate a
  validate b
  let right := rename b (avoid ++ a.vars)
  let vars := a.vars ++ right.vars
  let some env := meet vars a.rhs right.lhs | return none
  unless subst env a.rhs == subst env right.lhs do throw "inconsistent intermediate substitution"
  let lhs := subst env a.lhs
  let rhs := subst env right.rhs
  let c := Clause.mk lhs rhs (leaves vars lhs)
  validate c
  return some c

partial def showNode : Node → String
  | .call x [] => x
  | .call x xs => x ++ "(" ++ String.intercalate ", " (xs.map showNode) ++ ")"

def emitSpec (s : Contract) (dom cod : Node) (cs : List Clause)
    (avoid : List String) : E String := do
  let some fn := ("composed" :: (List.range (avoid.length+1)).map (fun i => s!"composed{i}")).find?
    (fun x => !avoid.contains x) | throw "cannot choose function name"
  let mut src := "Spec " ++ s.owner ++ "Summary {\n"
  for d in s.types do
    let head := showNode (.call d.name (d.params.map (fun p => .call p [])))
    src := src ++ "  inductive " ++ head ++ " { " ++
      String.intercalate " " (d.ctors.map (fun t => showNode t ++ ";")) ++ " }\n"
  src := src ++ "  fn reuse " ++ fn ++ "(linear input: " ++ showNode dom ++ "): " ++ showNode cod ++ ";\n"
  for c in cs, i in [:cs.length] do
    let a := rename c (fn::avoid)
    src := src ++ s!"  law path{i} : {fn}(" ++ showNode a.lhs ++ ") = " ++ showNode a.rhs ++ ";\n"
  src := src ++ "}\n"
  let _ ← goals (← readSpec src)
  return src

def compose (spec impl proof : String) (chain : List String)
    (pairLimit : Nat := 65536) (clauseLimit : Nat := 4096) : E String := do
  let file := (← UK35.Bridge.verify spec impl (some proof)).source.file
  let s ← readSpec spec
  let gs ← goals s
  let avoid := file.signatures.map (·.fn) ++ file.types.flatMap (fun d =>
    d.name :: d.ctors.map (fun | .call n _ => n))
  let getSig := fun name => do
    let some sig := file.signatures.find? (·.fn == name) | throw s!"unknown operation {name}"
    pure sig
  let rules := fun name => (gs.filter (·.fn == name)).map fun g => Clause.mk g.input g.output g.vars
  let first::second::rest := chain | throw "expected at least two operations in execution order"
  let sig ← getSig first
  let mut result := rules first
  let mut cod := sig.output
  let mut remaining := pairLimit
  for name in second::rest do
    let target ← getSig name
    unless target.input == cod do throw s!"incompatible input to {name}"
    let more := rules name
    if result.length * more.length > remaining then throw "unresolved: symbolic pair budget exhausted"
    remaining := remaining - result.length * more.length
    let mut out := #[]
    for a in result do
      let before := out.size
      for b in more do
        if let some c ← join avoid a b then
          if out.size >= clauseLimit then throw "unresolved: symbolic clause budget exhausted"
          out := out.push c
      if before == out.size then throw "uncovered intermediate pattern"
    result := out.toList
    cod := target.output
  emitSpec s sig.input cod result avoid

end YutaLang.Symbolic
