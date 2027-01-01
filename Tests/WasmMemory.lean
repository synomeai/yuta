import Yuta.Surface_WasmMemory_Machine
open Surface.Wasm.Memory
namespace MemoryExamples

-- A pair of words has radix 2^64. A shift by 64 keeps the entire
-- low word instead of returning the zero high word.
open Surface.Wasm in
theorem shift64_ne_div {x : Nat} (hx : x < wordSize) (nz : x ≠ 0) :
    Op.shr.run x 64 ≠ Op.div.run x wordSize := by
  rw [wordSize, Op.div_pow_two hx]
  simpa [Op.run] using nz

def start := initial 2 0 [1,2,3] (fun _ => word 0)
def check (r : Result) (f : Heap → Nat → Bool) :=
  match r with | .ok s v => f s v | _ => false
def fails (r : Result) (e : Fault) :=
  match r with | .violation a => a == e | _ => false

#guard check (make start true [1,42]) fun s p =>
  p == 8 && s.top == 24 && (s.mem 16).val == 42 &&
  check (tag s p 0 [0,2]) fun t j =>
  j == 1 && t.head 2 == 8 && (t.mem 8).val == 0 &&
  check (make (enter t) true [1,99]) fun u q =>
  q == p && u.top == 24 && (u.mem 16).val == 99 &&
  fails (load u p 1 0) .stale &&
  check (callPtr u p [2]) fun v _ => v.head 2 == 0 &&
  check (resume v p 2) fun w _ => w.head 2 == p

#guard check (tag start 1 0 [2,0]) fun s j => j == 1 && s.head 2 == 0
#guard check (alloc start 16384) fun s _ => s.pages == 3
#guard check (alloc {start with pages := 4} 32768) fun s _ => s.pages == 6
#guard check (alloc {start with pages := 4} 32768 {extra := false}) fun s _ => s.pages == 5
#guard match alloc start 16384 ⟨false,false⟩ with
  | .trap t => t.top == 131080 && t.pages == 2 && t.mem 8 == start.mem 8
  | _ => false
#guard match alloc start (limit/8) with | .trap t => t.top == limit+8 | _ => false
#guard fails (alloc start (modulus/8-1)) .overflow
#guard fails (pop start 1) .empty
#guard fails (spend start 4) .badSize
#guard fails (load start (limit+8) 0 0) .bounds
#guard addr (limit+8) 1 == 16 && (word (modulus+7)).val == 7
#guard check (make start false [1]) fun s p =>
  fails (load s p 1 0) .bounds &&
  fails (park {s with outside := fun _ => true} p 1) .borrowed &&
  check (park s p 1) fun t _ =>
  fails (park t p 1) .doubleFree && fails (load t p 0 0) .freedRead &&
  fails (write t p 0 [0]) .freedWrite && fails (pop {t with free := fun _ => []} 1) .badHead
#guard check (make start true [1]) fun s p =>
  check (make s true [2]) fun t q =>
  check (park t p 1) fun u _ =>
  check (park u q 1) fun v _ =>
  (v.mem q).val == p && check (pop v 1) fun w r => r == q && w.head 1 == p
end MemoryExamples
