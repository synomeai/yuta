import Tests.SourceMeaning

open Surface Surface.Reread

namespace Right.EtaGap

def program (b : String) : String := "Library M {
  data N { Z; S; }
  fn test(): N -> N -> N { " ++ b ++ " }
  fn observe(): N { test()(Z)(S) }
}"

def src := program "fn(x) {
    match x {
      Z => fn(y) { match y { Z => Z; S => S; } };
      S => fn(y) { Z };
    }
  }"

def alt := program "fn(x) { fn(y) { Z } }"

def run : IO Unit := do
  let ms ← IO.ofExcept (parse "source" src)
  let k ← IO.ofExcept (parse "kernel" alt)
  let b ← IO.ofExcept (Surface.build k)
  let showR := fun (r : Err Unit) => match r with | .ok _ => "OK" | .error e => e
  IO.println s!"base {showR (everything k b)}, swapped {showR (everything ms b)}, kernel {← IO.ofExcept (Surface.run b.world "M.observe" [])}, source {((Meaning.evalAt ms 400 "M" [] (.name {} "observe" [])).bind Tests.SourceMeaning.text)}"
  let own ← IO.ofExcept (Surface.build ms)
  IO.println s!"own {showR (everything ms own)}, kernel {← IO.ofExcept (Surface.run own.world "M.observe" [])}"

end Right.EtaGap

def main := Right.EtaGap.run
