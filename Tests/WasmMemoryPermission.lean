import Yuta.Surface_WasmMemory_Permission
open Surface.Wasm Surface.Wasm.Memory Surface.Wasm.Memory.Path
namespace PermissionTests
def s : State := {heap := initial 2 0 [3] (fun _ => word 0)}
def info : IR.Info := {fields := [(2,1,1,0)]}
def denied (r : Result) := match r with | .violation .freedRead => true | _ => false
def got (r : Result) (v : Nat) := match r with | .ok _ j => v == j | _ => false

#guard match build s 0 [1,42,99] {} with
  | .ok a =>
    match openTag a 1 0 [0,3] with
    | .ok b =>
      let c := arm info b (.var 1) 1
      denied (read b 2 0 1) && denied (read (arm info b (.var 1) 0) 2 0 1) &&
      denied (read c 2 0 0) && denied (read c 2 0 2) && denied (read c 3 0 1) &&
      denied (read (barrier c) 2 0 1) && got (read c 2 0 1) 42 &&
      denied (load c.heap (c.val 0) 1 0) &&
      match build c 4 [7] {} with
      | .ok d => denied (read d 2 0 1) && d.tickets.isEmpty
      | _ => false
    | _ => false
  | _ => false

#guard match build s 0 [1,42,99] {} with
  | .ok a =>
    match openTag {a with heap := enter a.heap} 1 0 [0,3] with
    | .ok b => b.tickets.isEmpty && got (read b 2 0 1) 42
    | _ => false
  | _ => false

#guard match (do
    let a ← build s 0 [1,42,99] {}
    let b ← build a 3 [1,24,98] {}
    let c ← openTag b 1 0 [0,3]
    let d ← openTag c 4 3 [0,3]
    pure (arm {info with fields := [(5,4,1,0)]} (arm info d (.var 1) 1) (.var 4) 1)) with
  | .ok e => got (read e 2 0 1) 42 && got (read e 5 3 1) 24
  | _ => false
end PermissionTests
