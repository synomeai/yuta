import Yuta.Ownership_MemoryReuse_RecycleVM
import Yuta.Ownership_MemoryReuse_InPlace
namespace Yuta.Memory.Recycling
open Model

namespace Store
/-- Give the chosen physical slot a fresh logical generation in one pass. -/
def replace (i n : Nat) (b : Box) : Slots → Slots
  | [] => []
  | none :: xs => none :: replace i n b xs
  | some (j,v) :: xs =>
    if i = j then some (n,b) :: xs else some (j,v) :: replace i n b xs

/-- A replacement retires one handle and publishes the new one in a
single pass. A missing target publishes nothing. -/
theorem replaced {xs n} (ok : Good n xs) (i : Nat) (b : Box) :
    Good (n+1) (replace i n b xs) ∧ ∀ j,
      lookup j (replace i n b xs) =
        if j = n then (lookup i xs).map (fun _ => b)
        else if j = i then none else lookup j xs := by
  induction xs with
  | nil => exact ⟨trivial,fun j => by simp [replace,lookup]⟩
  | cons x xs ih =>
    match x with
    | none => exact ih ok
    | some (k,v) =>
      obtain ⟨lt,absent,rest⟩ := ok
      have ne := Nat.ne_of_lt lt
      rw [replace]
      by_cases ik : i = k
      · rw [ite_eq_left ik]
        subst k
        refine ⟨⟨Nat.lt_succ_self _,fresh rest⟩,fun j => ?_⟩
        by_cases e : j = i <;> simp [lookup,e,absent,ne]
      · rw [ite_eq_right ik]
        obtain ⟨good,get⟩ := ih rest
        refine ⟨⟨Nat.lt_succ_of_lt lt,by simp [get,ne,absent],good⟩,fun j => ?_⟩
        by_cases e : j = k
        · subst j; simp [lookup,Ne.symm ik,ne]
        · simp [lookup,ik,e,get]

theorem same_slot {i n b xs old} (hit : lookup i xs = some old) :
    ∃ before after : Slots, xs = before ++ some (i,old) :: after ∧
      replace i n b xs = before ++ some (n,b) :: after := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | none =>
      obtain ⟨p,q,h,e⟩ := ih hit
      exact ⟨none :: p,q,congrArg (none :: ·) h,congrArg (none :: ·) e⟩
    | some p =>
      obtain ⟨k,v⟩ := p
      by_cases ik : i = k
      · subst k
        simp [lookup] at hit
        subst v
        exact ⟨[],xs,rfl,by simp [replace]⟩
      · obtain ⟨p,q,h,e⟩ := ih (by simpa [lookup,ik] using hit)
        exact ⟨some (k,v) :: p,q,by simp [h],by simp [replace,ik,e]⟩
end Store

def Pool.overwrite (s : Pool) (i : Nat) (b : Box) : Pool :=
  ⟨⟨s.val.next+1, Store.replace i s.val.next b s.val.slots⟩,
   (Store.replaced (show Store.Good s.val.next s.val.slots from s.property) i b).1⟩

theorem view_overwrite {s : Pool} {i old} (e : cell s.view i = some old) (b : Box) :
    (s.overwrite i b).view = s.view.set i none ++ [some b] := by
  have hit := Store.lookup_of_cell (s := s.val) e
  change _ = s.val.view.set i none ++ [some b]
  rw [← Store.view_put (s := s.val) e none]
  apply Store.view_insert (s := s.val.put i none) (xs := Store.replace i s.val.next b s.val.slots)
  intro j
  simp [Store.put,(Store.replaced (show Store.Good s.val.next s.val.slots from s.property) i b).2,
    Store.lookup_edit,hit]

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
  have len : s.view.length = s.val.next := Store.length_view _
  simp only [swapped,Pooled.RState.view,Pooled.RFrame.view,
    show Pooled.Storage.view (P := Pool) = Pool.view from rfl,view_overwrite e,swapCode]
  have filt : [linear,linear].filter YutaUsage.Grant.live = [linear,linear] := rfl
  have moved (v : Value) : ∃ a, tomb v = .moved a := by cases v <;> exact ⟨_,rfl⟩
  obtain ⟨_,tx⟩ := moved x
  obtain ⟨_,ty⟩ := moved y
  simp [run,Yuta.Memory.step,Yuta.Memory.advance,Yuta.Memory.advanceWith,
    Yuta.Memory.execute,Yuta.Memory.executeWith,un,bind,Except.bind,pure,Except.pure,
    Yuta.Memory.alloc,filt,swapBox,len,tx,ty,show linear.runtime = .once from rfl,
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
  obtain ⟨_,_,_,eq⟩ := Pooled.automatic (P := Pool) g
  refine ⟨names,ty,origin,?_⟩
  intro n bs ops xs s i x y refs atStep get no
  have seen := (eq n).1.symm
  rw [atStep] at seen
  have priv := (policy n).2.2
  rw [seen] at priv
  have ex : refs = none := (priv i _ get no).1
  have hit := Store.lookup_of_cell (s := s.val) get
  refine ⟨ex,Store.same_slot hit,?_⟩
  intro fuel
  rw [Model.run_add,seen]
  subst refs
  exact fuse get bs ops xs fuel

#print axioms fuse

/-- The pattern is the exact instruction sequence generated by Frag.split.
    Only exclusive pairs are eligible. -/
def trySwap : RState → Option RState
  | .active ⟨bs,.split (.linear) (.linear) :: .load 0 :: .load 2 ::
      .pack (.linear) (.linear) :: .drop 1 :: .drop 1 :: ops,
      ⟨.linear,.ptr i⟩ :: xs,s,[]⟩ =>
    match s.get i with
    | some (some ⟨.pair,[⟨.linear,x⟩,⟨.linear,y⟩],none⟩) =>
      some (swapped s bs ops xs i x y)
    | _ => none
  | _ => none

theorem trySwap_eq {s t} (ok : trySwap s = some t) :
    t.view = run 8 s.view := by
  unfold trySwap at ok
  split at ok
  · rename_i bs ops i xs pool
    split at ok
    · rename_i x y e
      cases ok
      have h : cell pool.view i = some ⟨.pair,[⟨linear,x⟩,⟨linear,y⟩],none⟩ := by
        simp [cell,get_eq,e] <;> rfl
      exact fuse h bs ops xs 0
    · contradiction
  · contradiction

/-- Budget uses reference VM steps. A short budget falls back to the
    individual instructions so observations at intermediate steps agree. -/
def optimized := Pooled.accelerate
  (fun n s => if 7 ≤ n then trySwap s else none) (fun _ => 7) id

theorem optimized_eq (s : RState) (fuel : Nat) :
    (optimized s fuel).view = run fuel s.view := by
  apply Pooled.accelerate_eq
  intro n s t hit
  split at hit
  · exact ⟨by assumption,trySwap_eq hit⟩
  · contradiction

#print axioms optimized_eq

#print axioms eligible
end Yuta.Memory.Recycling
