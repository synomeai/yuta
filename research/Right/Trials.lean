import research.Right.Replay
import Tests.SourceGaps

namespace Right.Trials
open Surface Surface.Reread Tests.SourceGaps

/-- Run enter on the actual translation, using the expanded body instead of
its global alias. Also run the complete checker with its own name table. -/
def reverseTest : IO Unit := do
  let src ← IO.FS.readFile "research/Right/Reverse.yuta"
  let ms ← IO.ofExcept (parse "Reverse" src)
  let b ← IO.ofExcept (build ms)
  let full ← IO.ofExcept (b.world.written ms)
  let w := {b.world with defs := running b.world}
  let some mod := full.find? (·.name == "M") | throw (.userError "M")
  let some (e : FnEntry) := w.fns.lookup "M.test" | throw (.userError "M.test")
  let .done f := e.state | throw (.userError "not done")
  let some t := w.defs.lookup f.key | throw (.userError "no term")
  let some (_,decl) := Meaning.body full "M" "test" | throw (.userError "test")
  let some body := decl.body | throw (.userError "no body")
  let v := viewOf full w mod [] false
  let ans := enter decl.pos "test" v body (decl.params.map nameOf) f.ty t [] v (startOf w)
  IO.println s!"Reverse enter: {Replay.result ans}"
  IO.println s!"Reverse everything: {repr (everything ms b)}"
  IO.println s!"Reverse kernel: {repr (Surface.run b.world "M.test" [])}"

def probe : IO Unit := do
  let decl := "data D { A; B0; } fn f(): D -> D { "
  let constant := decl ++ "fn(x) { A } }"
  let split := decl ++ "fn(x) { match x { A => A; B0 => A; } } }"
  for (x,y) in [(constant,split),(split,constant)] do
    let ms ← IO.ofExcept (parse "actual" (head ++ x ++ " }"))
    let b ← IO.ofExcept (build ms)
    IO.println s!"kernel: {repr (b.world.defs.lookup "M.f")}"
    IO.println s!"comparison: {← passes x y}"

#eval reverseTest
#eval probe
end Right.Trials
