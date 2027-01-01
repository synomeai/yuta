import Yuta.Ownership_Memory_Segment
namespace Yuta.Memory
open Frag Model
def dense (r : Rho) : Env := r.zipIdx.map fun (x,i) =>
  x.map (fun y => ((r.take i).filterMap id |>.length,y.mode))

variable {g : Env} {r caps out : Rho} {f : Nat → Bool} {x y : Slot}
  {m : YutaUsage.Grant} {i : Nat} {xs : Stack}

theorem zipTail {α : Type} (l : List α) :
    l.zipIdx 1 = l.zipIdx.map (fun (x,i) => (x,i+1)) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [List.getElem_zipIdx,Nat.add_comm]

theorem captures_cons (u : Option (Nat × YutaUsage.Grant)) (g : Env) (f : Nat → Bool) :
    captures (u::g) f = (if f 0 then u else none).toList ++ captures g (fun i => f (i+1)) := by
  simp only [captures,List.zipIdx_cons,Nat.zero_add,zipTail,List.filterMap_cons,List.filterMap_map]
  cases h : f 0 <;> cases u <;> rfl

theorem compact_cons (u : Option (Nat × YutaUsage.Grant)) (g : Env) (f : Nat → Bool) :
    compact (u::g) f =
      (if f 0 then u.map (fun z => (0,z.2)) else none) ::
      shift (if f 0 && u.isSome then 1 else 0) (compact g (fun i => f (i+1))) := by
  simp only [compact,List.zipIdx_cons,Nat.zero_add,zipTail,List.map_cons,List.map_map,shift]
  congr 1
  apply List.map_congr_left
  rintro ⟨a,i⟩ _
  simp only [Function.comp_apply,List.take_succ_cons,captures_cons,List.length_append]
  cases e : f 0 <;> cases a <;> cases u <;> simp [Nat.add_comm]

theorem dense_cons (u : Option Slot) (r : Rho) :
    dense (u::r) = u.map (fun z => (0,z.mode)) ::
      shift (if u.isSome then 1 else 0) (dense r) := by
  simp only [dense,List.zipIdx_cons,Nat.zero_add,zipTail,List.map_cons,List.map_map,shift]
  congr 1
  apply List.map_congr_left
  rintro ⟨a,i⟩ _
  cases a <;> cases u <;> simp

@[simp] theorem shift_zero (g : Env) : shift 0 g = g := by
  induction g with
  | nil => rfl
  | cons o g ih => cases o <;> exact congrArg (List.cons _) ih

theorem dense_segment (r : Rho) : Segment (dense r) r (r.filterMap id) := by
  induction r with
  | nil => exact ⟨⟨.nil,by simp [dense]⟩,by simp⟩
  | cons x r ih =>
    rw [dense_cons]
    cases x with
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,shift_zero]
      exact ⟨⟨.cons .hole ih.fit,ih.distinct⟩,ih.covers⟩
    | some x =>
      have one : Segment [some (0,x.mode)] [some x] [x] :=
        ⟨⟨.cons (.present rfl (.inl rfl)) .nil,by simp⟩,by simp⟩
      exact one.append ih

theorem Gather.compacted (a : Gather f r caps out) (l : Layout g r xs) :
    compact g f = dense caps ∧ (captures g f).map Prod.snd = (caps.filterMap id).map Slot.mode := by
  induction a generalizing g with
  | nil => cases l.fit; exact ⟨rfl,rfl⟩
  | skip no _ ih =>
    obtain ⟨fit,d⟩ := l
    cases fit with
    | cons z rest =>
      have ⟨q,p⟩ := ih ⟨rest,by cases z; exact d; exact (List.nodup_cons.mp d).2⟩
      simp [compact_cons,captures_cons,dense_cons,no,q,p]
  | take yes hit _ ih =>
    obtain ⟨fit,d⟩ := l
    cases fit with
    | cons z rest =>
      cases z with
      | present _ mode =>
        have ⟨q,p⟩ := ih ⟨rest,(List.nodup_cons.mp d).2⟩
        have eq := mode.resolve_right (by cases hit <;> simp [linear,reuse])
        simp [compact_cons,captures_cons,dense_cons,yes,q,p,eq]

theorem gather_cons (i m cs n) :
    gather ((i,m)::cs) n = gather cs n ++ [.load (i+n+cs.length),.bind m] := by
  simp [gather,List.zipIdx_append]

end Yuta.Memory
