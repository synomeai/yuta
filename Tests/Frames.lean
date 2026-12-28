import Yuta.Surface.Wasm

-- Exercise the actual binary emitter, including the last-local test, two
-- buckets, a two-element chain and restoring a payload after linking.
open Surface.Wasm

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "need wasm output")
  let make := fun n => Body.mk 1 1 2 [.set 1 (.make (.const n::List.replicate (n-1) (.var 0)) none)]
    (.give [.var 1])
  let drop := Body.mk 1 1 2 [.set 1 (.load (.var 0) 8)] (.give [.var 1])
  let driver := Body.mk 0 9 9 [
    .call [0] 0 [.const 11],.call [1] 1 [.const 22],.call [2] 0 [.const 33],
    .call [3] 2 [.var 2],.call [4] 3 [.var 1],.call [5] 2 [.var 0],
    .call [6] 1 [.const 44],.call [7] 0 [.const 55],.call [8] 0 [.const 66]]
    (.give ((List.range 9).map .var))
  let const := fun x => Body.mk 1 1 1 [] (.give [.const x])
  let via := Body.mk 1 1 3 [.set 1 (.make [.var 0] none),.callPtr [2] (.var 1) []] (.give [.var 2])
  IO.FS.writeBinFile out (binary #[make 2,make 3,drop,drop,driver,const 11,const 12,via]
    [("frames",4),("via",7)] .empty [(2,2),(3,3)] (likely := [5]))
