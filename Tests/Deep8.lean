import Yuta.Surface.DeepCheck

open Surface.Wasm Deep

/-- The first word is wrapped before signature and ordinary-prefix checks. -/
def main (args : List String) : IO Unit := do
  let [base] := args | throw (IO.userError "output prefix")
  let good := Body.mk 1 1 1 [] (.give [.const 11])
  let wrongArgs := Body.mk 2 1 2 [] (.give [.const 12])
  let wrongResults := Body.mk 1 0 1 [] (.give [])
  for tag in [0,1,2,4] do
    let entry := Body.mk 0 1 2
      [.set 0 (.make [.const (2^32+tag)] none),.callPtr [1] (.var 0) []] (.give [.var 1])
    let fs := #[good,wrongArgs,wrongResults,entry,good]
    let file := base ++ toString tag
    IO.FS.writeBinFile (file ++ ".before") (binary fs [("run",3)] .empty (ordinaryCount := 4))
    for b in [0,1] do
      let p ← IO.ofExcept (Check.checked fs b 4)
      IO.FS.writeBinFile (file ++ "." ++ toString b)
        (binary p.bodies [("run",p.start+3)] .empty p.frames
          (deepFrom := fs.size) (ordinaryCount := 4) (kinds := p.kinds))
