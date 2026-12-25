import research.UK35.Bridge

namespace YutaGen.Realize
open YutaLang YutaLang.Rows YutaLang.Laws

partial def printNode : Node → String
  | .call x [] => x
  | .call x xs => x ++ "(" ++ String.intercalate ", " (xs.map printNode) ++ ")"

structure Solution where
  arm : Arm
  step : Step

-- Construct the branch and its derivation together. Prefer moving the
-- input when the complete symbolic input occurs as a subtree of the result.
def solve (g : Goal) (arg : String) (reuseInput : Bool) : Solution :=
  let moved := Laws.replace g.input (.call arg []) g.output
  let whole := reuseInput && moved != g.output
  let pat := if whole then
      g.vars.foldl (fun t x => Laws.replace (.call x []) (.call "_" []) t) g.input
    else g.input
  let .call head args := pat
  ⟨⟨head,args,if whole then moved else g.output⟩,⟨whole,g.input⟩⟩

def generate (src : String) (reuseInput : Bool) : E (String × String) := do
  let s ← readSpec src
  let gs ← goals s
  let provider := if reuseInput then "Direct" else "Rebuild"
  let fs ← s.types.foldlM (fun fs dt => do return fs ++ [← declareIn fs dt]) []
  let blocked := fs.flatMap Family.names ++ s.sigs.map (·.fn) ++ gs.flatMap (·.vars)
  let some arg := (List.range (blocked.length+1)).map (fun i => s!"source{i}") |>.find?
    (fun x => !blocked.contains x) | throw "no fresh binder"
  let pairs := gs.map fun g => (g,solve g arg reuseInput)
  let mut impl := "Impl " ++ provider ++ " : Spec." ++ s.owner ++ " {\n"
  for sig in s.sigs do
    impl := impl ++ "  fn " ++ sig.fn ++ "(" ++ arg ++ ") {\n    case " ++ arg ++ " {\n"
    for (_,p) in pairs.filter (·.1.fn == sig.fn) do
      let a := p.arm
      impl := impl ++ "      " ++ printNode (.call a.name a.patterns) ++ " => " ++
        printNode a.body ++ ";\n"
    impl := impl ++ "    }\n  }\n"
  impl := impl ++ "}\n"
  let mut proof := "Proof Laws : Spec." ++ s.owner ++ " for Impl." ++ provider ++ " {\n"
  for l in s.laws do
    proof := proof ++ "  fn " ++ l.name ++ " {\n"
    for (_,p) in pairs.filter (·.1.law == l.name) do
      proof := proof ++ (if p.step.whole then "    whole " else "    fields ") ++
        printNode p.step.input ++ ";\n"
    proof := proof ++ "  }\n"
  proof := proof ++ "}\n"
  let _ ← (UK35.Bridge.verify src impl (some proof)).mapError fun e => s!"unresolved construction: {e}"
  return (impl,proof)

end YutaGen.Realize
