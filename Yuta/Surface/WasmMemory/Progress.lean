import Yuta.Surface.WasmMemory.Allocation

namespace Surface.Wasm.Memory
variable {s t : Heap} {p n k : Nat} {g : Grow} {xs : List Nat}

theorem initial_good (count bytes : Nat) (sizes : List Nat) (image : Nat → Word)
    (fits : (initial count bytes sizes image).pages ≤ 65536) :
    Good (initial count bytes sizes image) := by
  refine ⟨?_,?_,Nat.le_refl _,Nat.le_refl _,?_,?_,fits,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [initial,dataStart,page,Links] <;> omega

theorem enter_good (h : Good s) : Good (enter s) :=
  {h with entry := Nat.le_trans h.entry h.floor, floor := Nat.le_refl _}

theorem make_bound (h : Good s) (size : n < limit) : s.top + 8*n < modulus := by
  have := h.small
  unfold modulus
  unfold limit at *
  omega

-- Wasm.lean:777-778,797,851. The third argument is one or the sum of
-- prefix length and the number of traversed cells.
theorem room_bound (h : Good s) (piece request : Nat)
    (a : piece ≤ limit) (b : request ≤ 2*limit) :
    s.top + (request + 4096 + 3*piece + 7) < modulus := by
  have := h.small
  unfold modulus
  unfold limit at *
  omega

-- The monitored operation cannot reject a well formed request.
def Reserve (s : Heap) (n : Nat) : Result → Prop
  | .ok t p => Fresh s t p n ∧ t.mem = s.mem ∧ t.base = s.base ∧ t.entry = s.entry
  | .trap t => t.mem = s.mem ∧ t.pages = s.pages ∧ t.top = s.top + 8*n ∧ s.pages*page < t.top
  | .violation _ => False

theorem alloc_progress (h : Good s) (pos : 0 < n) (size : n < limit) :
    Reserve s n (alloc s n g) := by
  have ok := make_bound h size
  generalize e : alloc s n g = r
  cases r with
  | ok t p =>
    refine ⟨alloc_fresh h e,?_⟩
    simp only [alloc,Nat.not_le_of_lt ok,Nat.ne_of_gt pos,↓reduceIte] at e
    split at e <;> cases e
    exact ⟨rfl,rfl,rfl⟩
  | trap t =>
    obtain ⟨m,b,u⟩ := alloc_trap e
    refine ⟨m,b,u,?_⟩
    rw [u]
    apply Nat.lt_of_not_ge
    intro d
    simp [alloc,capacity,d,Nat.not_le_of_lt ok,Nat.ne_of_gt pos] at e
  | violation f =>
    simp only [alloc,Nat.not_le_of_lt ok,Nat.ne_of_gt pos,↓reduceIte] at e
    split at e <;> contradiction

theorem spend_progress (h : Good s) (pos : 0 < n) (size : n < limit) (r : n ∈ s.sizes) :
    Reserve s n (spend s n g) := by
  simp only [spend,r,not_true_eq_false,↓reduceIte]
  split
  · exact alloc_progress h pos size
  next nz =>
    have l := h.links n
    cases d : s.free n with
    | nil => rw [d] at l; exact False.elim (nz l)
    | cons p ps =>
      rw [d,Links] at l
      obtain ⟨_,_,w,_⟩ := h.listed n p (by simp [d])
      have e : pop s n = .ok (takeHead s n p) p := by
        simp [pop,r,l.1,h.valid pos w,d,show p ≠ 0 by rwa [← l.1]]
      rw [e]
      exact ⟨take_fresh h d,rfl,rfl,rfl⟩

theorem write_progress (h : Good s) (a : Owned s p xs.length) :
    write s p (s.epoch p) xs = .ok {s with mem := stores s.mem p 0 xs} p := by
  obtain ⟨⟨pos,w,f⟩,o⟩ := a
  simp [write,h.valid pos w,f,o]

def Made (s : Heap) (xs : List Nat) : Result → Prop
  | .ok t p => Fresh s t p xs.length ∧ UnchangedOff s t p xs.length ∧
      t.mem = stores s.mem p 0 xs ∧ t.base = s.base ∧ t.entry = s.entry
  | .trap t => t.mem = s.mem ∧ t.pages = s.pages ∧ t.top = s.top + 8*xs.length ∧
      s.pages*page < t.top
  | .violation _ => False

theorem make_safe (h : Good s) (pos : 0 < xs.length) (size : xs.length < limit)
    (eligible : Bool) (g : Grow) : Made s xs (make s eligible xs g) := by
  unfold make
  have a : Reserve s xs.length (if eligible && xs.length ∈ s.sizes then
      spend s xs.length g else alloc s xs.length g) := by
    split
    · next b =>
        simp at b
        exact spend_progress h pos size b.2
    · exact alloc_progress h pos size
  generalize (if eligible && xs.length ∈ s.sizes then spend s xs.length g
    else alloc s xs.length g) = r at a ⊢
  cases r with
  | violation f => exact False.elim a
  | trap t => exact a
  | ok t p =>
    obtain ⟨⟨good,own,prev,rest⟩,mem,base,entry⟩ := a
    have eq := write_progress good own
    obtain ⟨g',loc⟩ := write_local good eq
    simp only [eq,Made]
    refine ⟨⟨g',own,prev,rest⟩,?_,?_,base,entry⟩
    · intro q b
      exact (loc q b).trans (congrFun mem q)
    · exact congrArg (fun m => stores m p 0 xs) mem

end Surface.Wasm.Memory
