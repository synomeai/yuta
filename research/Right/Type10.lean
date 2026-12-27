import Tests.SourceMeaning
import Yuta.Surface.Reread

namespace Right.Type10
open Surface Surface.Reread UK2

def src := "Library M {
  data N { Z; S; }
  law witness(f: N -> N): f(Z) == f(Z) { refl }
  fn test(): N {
    let p = witness(fn(x) { match x { Z => S; S => Z; } });
    Z
  }
  fn observe(): N { test() }
}"

def indexed := "Library M {
  data N { Z; S; }
  data At(index f: N -> N) { Here(index g: N -> N, N): At(g); }
  fn witness(index f: N -> N): At(f) { Here(f, Z) }
  fn test(): N {
    let p = witness(fn(x) { match x { Z => S; S => Z; } });
    Z
  }
  fn observe(): N { test() }
}"

def run (src : String) : IO Unit := do
  let ms ← IO.ofExcept (parse "Type10" src)
  let b ← IO.ofExcept (Surface.build ms)
  IO.ofExcept (everything ms b)
  let w := {b.world with defs := running b.world}
  let some (_,d) := Meaning.body ms "M" "test" | throw (IO.userError "no test")
  let some (.bind _ _ _ none call _) := d.body | throw (IO.userError "no let")
  let v : View := {w, all := ms,mods := ["M"]}
  let .ok ((_,a),c) := Reread.term (deep-2) call none v {env := w.env}
    | throw (IO.userError "call failed")
  let names := c.waiting.map (·.name)
  IO.println s!"accepted, table={names}, type={w.print [] a}"
  unless names == [waitName 0] && anyGlobal names.contains a do
    throw (IO.userError "expected a waiting name in the type")
  let kernel ← IO.ofExcept (Surface.run b.world "M.observe" [])
  let source := (Meaning.evalAt ms 400 "M" [] (.name {} "observe" [])).bind Tests.SourceMeaning.text
  IO.println s!"kernel={kernel}, source={source}"
  unless kernel == "Z" && source == some "Z" do throw (IO.userError "result")
#eval run src
#eval run indexed
end Right.Type10
