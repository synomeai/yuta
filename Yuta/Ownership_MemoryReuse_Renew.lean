import Yuta.Ownership_MemoryReuse_SizedStore
import Yuta.Ownership_MemoryReuse_Overwrite
namespace Yuta.Memory.Sized
open Model
open Recycling (Store)

/-- The target keeps its original physical capacity and gets a new handle. -/
def replace (i n : Nat) (b : Box) : List Bin → List Bin
  | [] => []
  | x :: xs =>
    match x.data with
    | some (j,_) => if i = j then ⟨x.capacity,some (n,b)⟩ :: xs else x :: replace i n b xs
    | none => x :: replace i n b xs

theorem replace_raw (i n : Nat) (b : Box) (xs : List Bin) :
    raw (replace i n b xs) = Store.replace i n b (raw xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨c,_ | ⟨j,v⟩⟩ := x
    · exact congrArg (none :: ·) ih
    · by_cases e : i = j <;> simp [replace,Store.replace,raw,e] <;>
        exact ih

def Pool.renew (s : Pool) (i : Nat) (b : Box) : Pool :=
  ⟨s.next+1,replace i s.next b s.bins,by rw [replace_raw]; exact (Store.replaced s.ok i b).1⟩

theorem renew_view {s : Pool} {i old} (hit : cell s.view i = some old) (b : Box) :
    (s.renew i b).view = s.view.set i none ++ [some b] := by
  let z : Recycling.Pool := ⟨s.store,s.ok⟩
  have same : (s.renew i b).store = (z.overwrite i b).val := by
    simp [Pool.store,Pool.renew,replace_raw,Recycling.Pool.overwrite,z]
  change (s.renew i b).store.view = _
  rw [same]
  change (z.overwrite i b).view = _
  exact Recycling.view_overwrite (s := z) hit b

def capacityAt (i : Nat) : List Bin → Nat
  | [] => 0
  | x :: xs =>
    match x.data with
    | some (j,_) => if i = j then x.capacity else capacityAt i xs
    | none => capacityAt i xs

theorem target {xs : List Bin} {i old} (hit : Store.lookup i (raw xs) = some old) (n : Nat) (b : Box) :
    ∃ pre x post, xs = pre ++ x :: post ∧ x.data = some (i,old) ∧ capacityAt i xs = x.capacity ∧
      replace i n b xs = pre ++ ⟨x.capacity,some (n,b)⟩ :: post := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases head : ∃ p, x.data = some (i,p)
    · obtain ⟨p,e⟩ := head
      simp [raw,e,Store.lookup] at hit
      subst p
      exact ⟨[],x,xs,rfl,e,by simp [capacityAt,e],by simp [replace,e]⟩
    · have facts : Store.lookup i (raw xs) = some old ∧
          capacityAt i (x::xs) = capacityAt i xs ∧
          replace i n b (x::xs) = x :: replace i n b xs := by
        cases e : x.data with
        | none => simp [raw,e,Store.lookup,replace,capacityAt] at hit ⊢; exact hit
        | some p =>
          obtain ⟨j,v⟩ := p
          have ne : i ≠ j := by rintro rfl; exact head ⟨_,e⟩
          simp [raw,e,ne,Store.lookup,replace,capacityAt] at hit ⊢; exact hit
      obtain ⟨p,y,q,eq,e,c,w⟩ := ih facts.1
      exact ⟨x::p,y,q,by simp [eq],e,facts.2.1.trans c,by rw [facts.2.2,w]; rfl⟩

theorem fits_target {s : Pool} {i old} (e : cell s.view i = some old)
    (b : Box) (fit : b.fields.length ≤ capacityAt i s.bins) :
    ∃ pre x post, s.bins = pre ++ x :: post ∧ x.data = some (i,old) ∧
      b.fields.length ≤ x.capacity ∧ (s.renew i b).bins =
        pre ++ ⟨x.capacity,some (s.next,b)⟩ :: post := by
  have hit := Store.lookup_of_cell (s := s.store) e
  obtain ⟨p,x,q,w,h,c,a⟩ := target hit s.next b
  exact ⟨p,x,q,w,h,c ▸ fit,a⟩

#print axioms fits_target
#print axioms renew_view
end Yuta.Memory.Sized
