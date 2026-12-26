import Tests.SourceMeaning
open Surface Surface.Reread
def main : IO Unit := do
  let src ← IO.FS.readFile "research/Right/ThirdGap.yuta"
  for s in [src,src.replace "(x: Z, x)" "(Z, x)",src.replace "(x: Z, x)" "(x: Z, Z)"] do
    let ms ← IO.ofExcept (parse "source" s)
    let k ← IO.ofExcept (parse "kernel" (s.replace "S(k) => S(Z)" "S(k) => Z"))
    let b ← IO.ofExcept (Surface.build k)
    let showR := fun (r : Err Unit) => match r with | .ok _ => "OK" | .error e => e
    IO.println s!"base {showR (everything k b)}, swapped {showR (everything ms b)}, kernel {← IO.ofExcept (Surface.run b.world "M.observe" [])}, source {((Meaning.evalAt ms 400 "M" [] (.name {} "observe" [])).bind Tests.SourceMeaning.text)}"
    let b' ← IO.ofExcept (Surface.build ms)
    IO.println s!"own {showR (everything ms b')}, kernel {← IO.ofExcept (Surface.run b'.world "M.observe" [])}"
