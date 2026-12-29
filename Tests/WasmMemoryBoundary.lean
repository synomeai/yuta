import Yuta.Surface.WasmMemory.Reset

open Surface.Wasm.Memory
namespace BoundaryExamples

def s := initial 9 9 [2,3] (fun _ => word 17)
#guard s.start == 16 && s.base == 32 && s.entry == 32
#guard tagWidth [0,2,2] 0 == some 2
#guard tagWidth [0,2,3] 0 == none && tagWidth [0,2,3] 2 == some 3
#guard match tag s 0 0 [0,2,2] with
  | .ok t 0 => t.head 2 == 0 && t.mem 0 == s.mem 0
  | _ => false
#guard match alloc s ((limit-s.top)/8) with
  | .ok t 32 => t.top == limit && t.pages == 65536
  | _ => false
#guard match make s true [2,7,9] with
  | .ok t p =>
    match tag t p 0 [0,2,3] with
    | .ok u 2 =>
      match alloc u 20000 ⟨false,false⟩ with
      | .trap v =>
        let r := reset v
        v.top > v.pages * page && v.head 3 == p && r.head 3 == 0 &&
          r.top == s.base && r.mem (p+8) == word 7 && r.pages == s.pages
      | _ => false
    | _ => false
  | _ => false
#guard match make s true [1,2] with
  | .ok t p =>
    match callPtr t p [2] with
    | .ok u _ => u.head 2 == p && u.mem (p+8) == word 2
    | _ => false
  | _ => false
end BoundaryExamples
