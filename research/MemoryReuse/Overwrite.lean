import research.MemoryReuse.RecycleVM
import research.MemoryReuse.InPlace
namespace Yuta.Memory.Recycling
open Model

namespace Store
/-- Give the chosen physical slot a fresh logical generation in one pass. -/
def replace (i n : Nat) (b : Box) : Slots → Slots
  | [] => []
  | none :: xs => none :: replace i n b xs
  | some (j,v) :: xs =>
    if i = j then some (n,b) :: xs else some (j,v) :: replace i n b xs

theorem find_replace {xs n} (ok : Good n xs) (i j : Nat) (b : Box) :
    lookup j (replace i n b xs) =
      if j = n then (lookup i xs).map (fun _ => b)
      else if j = i then none else lookup j xs := by
  induction xs with
  | nil => simp [replace,lookup]
  | cons x xs ih =>
    cases x with
    | none => exact ih ok
    | some p =>
      obtain ⟨k,v⟩ := p
      obtain ⟨lt,absent,rest⟩ := ok
      by_cases ik : i = k
      · subst k
        by_cases ji : j = i
        · subst j; simp [replace,lookup,absent,Nat.ne_of_lt lt]
        · simp [replace,lookup,ji]
      · by_cases jk : j = k
        · subst j; simp [replace,lookup,ik,Ne.symm ik,Nat.ne_of_lt lt]
        · simp [replace,lookup,ik,jk,ih rest]

theorem good_replace {xs n} (ok : Good n xs) (i : Nat) (b : Box) :
    Good (n+1) (replace i n b xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | none => exact ih ok
    | some p =>
      obtain ⟨k,v⟩ := p
      obtain ⟨lt,absent,rest⟩ := ok
      rw [replace]
      split
      · exact ⟨by omega,lookup_next rest,grow rest⟩
      · exact ⟨by omega,by simp [find_replace rest,Nat.ne_of_lt lt,absent],ih rest⟩

theorem same_slot {i n b xs old} (ok : Good n xs) (hit : lookup i xs = some old) :
    ∃ before after : Slots, xs = before ++ some (i,old) :: after ∧
      replace i n b xs = before ++ some (n,b) :: after := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | none =>
      obtain ⟨p,q,h,e⟩ := ih ok hit
      exact ⟨none :: p,q,congrArg (none :: ·) h,congrArg (none :: ·) e⟩
    | some p =>
      obtain ⟨k,v⟩ := p
      by_cases ik : i = k
      · subst k
        simp [lookup] at hit
        subst v
        exact ⟨[],xs,rfl,by simp [replace]⟩
      · obtain ⟨p,q,h,e⟩ := ih ok.2.2 (by simpa [lookup,ik] using hit)
        exact ⟨some (k,v) :: p,q,by simp [h],by simp [replace,ik,e]⟩
end Store

def Pool.overwrite (s : Pool) (i : Nat) (b : Box) : Pool :=
  ⟨⟨s.val.next+1, Store.replace i s.val.next b s.val.slots⟩,
   Store.good_replace (show Store.Good s.val.next s.val.slots from s.property) i b⟩

theorem view_overwrite {s : Pool} {i old} (e : cell s.view i = some old) (b : Box) :
    (s.overwrite i b).view = ((s.set i none).push b).view := by
  have ok : Store.Good s.val.next s.val.slots := s.property
  obtain ⟨_,found⟩ := List.getElem?_eq_some_iff.mp (getCell e)
  have hit : Store.lookup i s.val.slots = some old := by simpa [Pool.view,Store.view] using found
  have edited := Store.valid_edit ok i none
  apply List.ext_getElem
  · simp [Pool.view,Pool.overwrite,Pool.push,Pool.set,Store.put,Store.push]
  · intro j _ _
    simp [Pool.view,Store.get_view,Pool.overwrite,Pool.push,Pool.set,Store.put,Store.push,
      Store.find_replace ok,Store.lookup_insert edited,Store.lookup_edit,hit]

/-- The continuation only needs the logical view. -/
theorem resume (s : RState) (n : Nat) :
    (continueWith (fun _ _ => false) s n).view = run n s.view := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [continueWith,step_eq,ih,Model.run_add]
    exact fastStep_eq (by intros; contradiction)

def swapCode (tail : List Op) : List Op :=
  .split linear linear :: .load 0 :: .load 2 :: .pack linear linear :: .drop 1 :: .drop 1 :: tail

def swapBox (x y : Value) : Box := ⟨.pair,[⟨linear,y⟩,⟨linear,x⟩],none⟩

def swapped (s : Pool) (bs : List (List Op)) (ops : List Op) (xs : List Slot)
    (i : Nat) (x y : Value) : RState :=
  .active ⟨bs,ops,⟨linear,.ptr s.val.next⟩ :: xs,s.overwrite i (swapBox x y),[]⟩

/-- Fuse the compiler’s pair reversal, including both pending tomb releases. The old slot is written once without an
    intermediate free. No condition is imposed on the remaining code. -/
theorem fuse {s : Pool} {i x y}
    (e : cell s.view i = some ⟨.pair,[⟨linear,x⟩,⟨linear,y⟩],none⟩)
    (bs : List (List Op)) (ops : List Op) (xs : List Slot) (n : Nat) :
    (continueWith (fun _ _ => false) (swapped s bs ops xs i x y) n).view =
      run (8+n) (.active ⟨bs,swapCode ops,⟨linear,.ptr i⟩ :: xs,s.view,[]⟩) := by
  have un : unpack s.view (.ptr i) = .ok (s.view.set i none,⟨.pair,[⟨linear,x⟩,⟨linear,y⟩],none⟩) := by
    simp [unpack,Yuta.Memory.unpackWith,Yuta.Memory.read,Yuta.Memory.release,getCell e,bind,Except.bind,pure,Except.pure]
  rw [resume,Model.run_add]
  congr 1
  have put : (s.set i none).view = s.view.set i none := Store.view_put s.property e none
  have len : s.view.length = s.val.next := Store.length_view _
  simp only [swapped,RState.view,RFrame.view,view_overwrite e,push_eq,put,swapCode]
  have filt : [linear,linear].filter YutaUsage.Mode.live = [linear,linear] := rfl
  have moved (v : Value) : ∃ a, tomb v = .moved a := by cases v <;> exact ⟨_,rfl⟩
  obtain ⟨_,tx⟩ := moved x
  obtain ⟨_,ty⟩ := moved y
  simp [run,Yuta.Memory.step,Yuta.Memory.advance,Yuta.Memory.advanceWith,
    Yuta.Memory.execute,Yuta.Memory.executeWith,un,bind,Except.bind,pure,Except.pure,
    Yuta.Memory.alloc,filt,swapBox,len,tx,ty,
    show ¬ xs.length + 1 + 1 + 1 + 1 < 2 by omega]

/-- The compiler may select any occurrence, even inside another call.
    The ownership test is a type condition, not a hypothesis on the count. -/
def Eligible (sig : _root_.Yuta.Typing.Sig) (t : Yuta.Term.Expr) (p : Program) :=
  ∃ names ty, Origin sig t p names ty ∧
  ∀ n bs ops xs (s : Pool) i x y refs,
    (runPool p n).1 = .active ⟨bs,swapCode ops,⟨linear,.ptr i⟩ :: xs,s,[]⟩ →
    cell s.view i = some ⟨.pair,[⟨linear,x⟩,⟨linear,y⟩],refs⟩ → ¬ shareAt sig ty i →
    refs = none ∧
    (∃ before after : Store.Slots,
      s.val.slots = before ++ some (i,⟨.pair,[⟨linear,x⟩,⟨linear,y⟩],refs⟩) :: after ∧
      (s.overwrite i (swapBox x y)).val.slots =
        before ++ some (s.val.next,swapBox x y) :: after) ∧
    ∀ fuel, (continueWith (fun _ _ => false) (swapped s bs ops xs i x y) fuel).view =
      run (n+(8+fuel)) (Yuta.Memory.init p)

theorem eligible {sig t p} (g : Guarantees sig t p) : Eligible sig t p := by
  obtain ⟨names,ty,origin,policy⟩ := g.2.2.2.2
  obtain ⟨_,_,_,_,eq⟩ := automatic g
  refine ⟨names,ty,origin,?_⟩
  intro n bs ops xs s i x y refs atStep get no
  have seen := (eq n).1.symm
  rw [atStep] at seen
  have priv := (policy n).2.2
  rw [seen] at priv
  have ex : refs = none := (priv i _ get no).1
  obtain ⟨_,found⟩ := List.getElem?_eq_some_iff.mp (getCell get)
  have hit : Store.lookup i s.val.slots = some ⟨.pair,[⟨linear,x⟩,⟨linear,y⟩],refs⟩ :=
    by simpa [Pool.view,Store.view] using found
  refine ⟨ex,Store.same_slot (show Store.Good s.val.next s.val.slots from s.property) hit,?_⟩
  intro fuel
  rw [Model.run_add,seen]
  subst refs
  exact fuse get bs ops xs fuel

open Yuta.Term Yuta.Admission
theorem checked {d : Surface.Kernel} {t A : Expr}
    (ok : d.accepts t A = true) (whole : Whole d.module.items) :
    AllResults d.fams.sig ((scope d.module.items).at_ (d.entry t))
      (fun p => Agreement d.fams.sig ((scope d.module.items).at_ (d.entry t)) p ∧
       Eligible d.fams.sig ((scope d.module.items).at_ (d.entry t)) p ∧
       InPlace.LocalReuse d.fams.sig ((scope d.module.items).at_ (d.entry t)) p) :=
  (Surface.Kernel.memory ok whole).map fun _ g => ⟨automatic g,eligible g,InPlace.localReuse g⟩

#print axioms checked
#print axioms fuse
end Yuta.Memory.Recycling
