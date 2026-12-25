import YutaLang.Parser

-- Only the body of the already checked proof. The receiving theorem fixes
-- the meaning of equality, the eliminator, and all supplied arguments.
private def params := ["D","X","W","z","s","L","R","next","E","elim",
  "trans","congr","base","left","right"]

private def render (locals : List String) : YutaLang.Expr → Except String String
  | .ref name => do
    unless locals.contains name do throw s!"unknown variable {name}"
    return "v_" ++ name
  | .app f x => do
    return "(" ++ (← render locals f) ++ " " ++ (← render locals x) ++ ")"
  | .bind true _ _ name ty body => do
    unless ["d","x","ih"].contains name && !locals.contains name do throw "unexpected binder"
    return "(fun v_" ++ name ++ " : " ++ (← render locals ty) ++ " => " ++
      (← render (name::locals) body) ++ ")"
  | _ => throw "unsupported proof term"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected proof file")
  let .ok [.spec "Observation" [_], .provider ⟨.proof,"Shared","Observation",[],
      [⟨"agree",names,term⟩]⟩] := YutaLang.parse (← IO.FS.readFile path)
    | throw (IO.userError "expected Proof.Shared")
  unless names == params do throw (IO.userError "unexpected parameters")
  IO.println (← IO.ofExcept (render params term))
