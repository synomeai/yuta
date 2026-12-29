import Tests.SourceMeaning
import research.MeaningRereadRaw

namespace Right.Running11
open Surface Surface.Reread UK2

open Typed11

def pre := "Spec Input { } Proof M : Input {
  data N { Z; S; }
  data At(f: N) { Here(index g: N, N): At(g); }
  law keep: N { Z }
"
def simple := pre ++ "
  law give: At(keep) { Here(keep, Z) }
  fn test: N { let Here(i,n) = give; "
def packed := pre ++ "
  data Box { Pack(At(keep)); }
  law give: Box { Pack(Here(keep, Z)) }
  fn test: N { let Pack(Here(i,n)) = give; "
def hidden := pre ++ "
  data Box { Pack(At(keep)); }
  data E { }
  law give: Box { Pack(Here(keep, Z)) }
  fn h(f: E -> N): N { let Pack(Here(i,n)) = give; n }
  fn test: N { let n = h(fn(x) { match x { } }); "
def program (s x : String) := s ++ x ++ " }
  fn observe: N { test }
}"
def run (s : String) : IO Unit := do
  let ms ← IO.ofExcept (parse "Running11" (program s "n"))
  let alt ← IO.ofExcept (parse "Running11" (program s "S"))
  let b ← IO.ofExcept (Surface.build ms)
  let w : World := b.world
  let src := (Meaning.evalAt ms 400 "M" [] (.name {} "observe" [])).bind Tests.SourceMeaning.text
  let other := (Meaning.evalAt alt 400 "M" [] (.name {} "observe" [])).bind Tests.SourceMeaning.text
  let kernel ← IO.ofExcept (w.run "M.observe" [])
  IO.println s!"kernel={kernel} src={src} alt={other}"
  IO.println s!"own={(everything ms b).isOk} swapped={(everything alt b).isOk}"
  IO.ofExcept (everything ms b)
  unless (Typed11.checkAll w).isSome && src == some "Z" && other == some "S" && kernel == "Z" && !(everything alt b).isOk do
    throw (IO.userError "unexpected result")
  let mut failed := false
  for (key,t) in running w do
    let some e := w.env.globals.find? (fun (e : UK2.Entry) => e.name == key) | throw (IO.userError "missing")
    unless Raw11.test w.env.kernel t e.binding.ty do throw (IO.userError s!"failed before placement {key}")
    match UK2.infer w.env 500 false [] t with
    | .error msg =>
      unless key == "M.give" && msg.contains "type mismatch" do throw (IO.userError msg)
      failed := true
      IO.println s!"raw {key} {msg}"
    | .ok a =>
      if key == "M.give" then
        IO.println s!"raw {w.print [] a.ty}, declared {w.print [] e.binding.ty}"
  unless failed == (s == packed || s == hidden) do throw (IO.userError "unexpected raw inference")

#eval run (pre ++ " fn test: N { let n = Z; let p: n == n = refl; ")
/-- These three programs were possible while a function could take a value from
a law. They are refused before the comparison now. -/
def refused (s : String) : IO Unit := do
  let ms ← IO.ofExcept (parse "Running11" (program s "n"))
  match Surface.build ms with
  | .error msg => unless (msg.splitOn "which gives a value").length == 2 do throw (IO.userError msg)
  | .ok _ => throw (IO.userError "expected rejection")
#eval refused simple
#eval refused packed
#eval refused hidden
#eval show IO Unit from do
  let ms ← IO.ofExcept (parse "Running11" (program (hidden.replace "let Pack(Here(i,n)) = give; n" "f(Z)") "n"))
  if let .error msg := Surface.build ms then IO.println msg else throw (IO.userError "expected rejection")
end Right.Running11
