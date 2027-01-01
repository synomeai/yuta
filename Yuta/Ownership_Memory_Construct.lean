import Yuta.Ownership_Memory_Path
import Yuta.Ownership_Memory_Prefix

namespace Yuta.Memory
open Model

variable {s : Nat → Prop} {p : Program} {h : World} {a : History}
  {o : Object} {k : Kind} {fs xs : List Slot}

structure Corresponds (s : Nat → Prop) (p : Program) (h : World) (a : History) : Prop where
  size : a.length = h.length
  records : Records s p h a

theorem Corresponds.push (rel : Corresponds s p h a) (shape : Shape p o k)
    (slots : fs = o.slots) (grant : Grant s h.length o) :
    Corresponds s p (h ++ [o]) (a ++ [(k,fs)]) := by
  refine ⟨by simp [rel.size],?_⟩
  intro i l ys e
  by_cases lt : i < a.length
  · rw [List.getElem?_append_left lt] at e
    obtain ⟨b,z,rest⟩ := rel.records _ _ _ e
    rw [rel.size] at lt
    exact ⟨b,by rw [List.getElem?_append_left lt,z],rest⟩
  · rw [List.getElem?_append_right (by omega)] at e
    cases eq : i-a.length with
    | succ => simp [eq] at e
    | zero =>
      have r : i = a.length := by omega
      subst i
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      rw [rel.size]
      exact ⟨o,by simp,shape,slots,grant⟩

def temps (vs : List Value) := vs.map (Slot.mk linear)

theorem SlotsOK.temps (ok : SlotsOK s xs) (vs : List Value) :
    SlotsOK s (Yuta.Memory.temps vs ++ xs) := by
  intro x m
  rcases List.mem_append.mp m with q | q
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp q
    exact fun eq => absurd eq (show linear ≠ reuse by decide)
  · exact ok _ q

theorem paintTemps (ms : List YutaUsage.Grant) (vs : List Value) :
    paint ms (temps vs) = ms.zipWith Slot.mk vs := by
  induction ms generalizing vs with
  | nil => rfl
  | cons m ms ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact congrArg (List.cons ⟨m,v⟩) (ih vs)

end Yuta.Memory
