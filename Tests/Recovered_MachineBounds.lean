import Yuta.Surface_WasmMemory_Effects
import Yuta.Surface_IRCheck

/-! Sharp conditions for three old machine optimizations. -/
namespace Surface.Wasm.Recovered

/-- Rows.until? tests only the byte square. The byte premise on the
    invariant stopping parameter is necessary and sufficient for *all*
    tests passing that finite check to agree on every input. -/
theorem scanDomain (k : Nat) :
    (∀ test : Nat → Nat → Bool,
      (∀ x ∈ List.range 256, ∀ y ∈ List.range 256, test x y = (x != y)) →
      ∀ bytes : List UInt8, bytes.takeWhile (fun x => test x.toNat k) =
        bytes.takeWhile (fun x => x.toNat != k)) ↔ k < 256 := by
  constructor
  · intro agrees
    apply Classical.byContradiction
    intro bad
    have h := agrees (fun x y => if y < 256 then x != y else false)
      (fun x _ y hy => ite_eq_left (List.mem_range.mp hy)) [0]
    have ne : 0 ≠ k := by omega
    simp [bad, ne] at h
  · intro byte test tested bytes
    have h : (fun x : UInt8 => test x.toNat k) = (fun x : UInt8 => x.toNat != k) :=
      funext fun x => tested x.toNat (List.mem_range.mpr (UInt8.toNat_lt _))
        k (List.mem_range.mpr byte)
    rw [h]

theorem checkedScan (c : IR.Check.Context) (k : Nat) :
    IR.Check.has c .byte (.const k) = true ↔ k < 256 := by
  simp [IR.Check.has]

/-- The first value outside the table has low byte zero. -/
theorem seekBoundary :
    ((0 : Nat) != (256 % 256)) = false ∧ ((0 : Nat) != 256) = true := by decide

/-- A dispatch with n real arms and one rejecting arm selects i exactly
    when the wrapped i32 index is i. No upper bound on the header. -/
theorem dispatch {n i : Nat} (inside : i < n) (header : Nat) :
    branch (n+1) (header % 2^32) = i ↔ header % 2^32 = i := by
  unfold branch
  omega

/-- Raw numeric address tests can observe one extra continuation word. -/
theorem addressObservable :
    Op.run .lt 1024 1032 = some 1 ∧ Op.run .lt (1024 + 8) 1032 = some 0 := by decide

open Memory in
/-- No ordinary load with the released generation can succeed, including
    after reuse. Frame.trans composes any number of intermediate frames.
    This concerns load, not the separately authorized ticket read. -/
theorem noRevival {s t u : Heap} {p n i v : Nat} (good : Good t)
    (steps : Path.Frame s t) (freed : p ∈ s.free n) :
    load t p i (s.epoch p) ≠ .ok u v := by
  intro hit
  have same := (load_inv hit).2.1
  have listed := steps.free p n freed same
  have width := (good.listed n p listed).2.2.1
  unfold load at hit
  simp [width, listed] at hit
  split at hit <;> contradiction

#print axioms scanDomain
#print axioms checkedScan
#print axioms seekBoundary
#print axioms dispatch
#print axioms addressObservable
#print axioms noRevival

end Surface.Wasm.Recovered
