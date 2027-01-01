import Yuta.Surface_DeepCheck

open Surface.Wasm Deep

def missing (i : Nat) := Body.mk 1 1 3
  [.call [] 1 [], .switch (.const 0) [([],[.const 7]),([],[.var i])] [1]] (.give [.var 1])

def sample (tag : Nat) := #[
  Body.mk 1 1 1 [] (.give [.const 7]),
  Body.mk 1 1 3 [] (.switch (.var 0)
    [([.set 1 (.make [.const tag] none),.callPtr [2] (.var 1) []],.give [.var 2]),
     ([],.give [.const 8])])]

def main (args : List String) : IO Unit := do
  let [base] := args | throw (IO.userError "output prefix")
  for i in [0,1,2] do
    let fs := #[missing i,Body.mk 0 0 0 [] (.give [])]
    match Check.checked fs 0 with
    | .error _ => unless i != 0 do throw (IO.userError "parameter rejected")
    | .ok p =>
      unless i == 0 do throw (IO.userError "unbound local accepted")
      IO.FS.writeBinFile (base ++ "param") (binary p.bodies [("run",p.start)] .empty p.frames
        (deepFrom := fs.size) (ordinaryCount := fs.size) (kinds := p.kinds))
  IO.println "parameter retained, unbound local and self-read rejected"
  for tag in [0,2^32,2,2^32+1,2^32-1] do
    let fs := sample tag
    let file := base ++ toString tag
    IO.FS.writeBinFile (file ++ ".before") (binary fs [("run",1)] .empty)
    for b in [0,1] do
      let p ← IO.ofExcept (Check.checked fs b)
      IO.FS.writeBinFile (file ++ "." ++ toString b)
        (binary p.bodies [("run",p.start+1)] .empty p.frames (deepFrom := fs.size) (ordinaryCount := fs.size) (kinds := p.kinds))
