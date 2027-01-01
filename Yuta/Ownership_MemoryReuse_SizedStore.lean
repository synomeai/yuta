import Yuta.Ownership_MemoryReuse_RecycleVM

namespace Yuta.Memory.Sized
open Model
open Recycling (Store)

/-- Capacity is measured in live field slots with one fixed header per box.
    A retired slot keeps its capacity, never the previous pointer. -/
structure Bin where
  reserve : Nat
  data : Option (Nat × Box)
  deriving Repr, DecidableEq

def Bin.capacity (x : Bin) : Nat :=
  max x.reserve ((x.data.map (fun p => p.2.fields.length)).getD 0)

def Bin.fits (need : Nat) (x : Bin) : Bool :=
  x.data.isNone && decide (need ≤ x.capacity)

def raw (xs : List Bin) := xs.map Bin.data

def edit (i : Nat) (b : Option Box) (x : Bin) : Bin :=
  match x.data with
  | none => x
  | some (j,_) =>
    if i = j then ⟨x.capacity,b.map (j,·)⟩ else x

theorem edit_raw (xs : List Bin) (i : Nat) (b : Option Box) :
    raw (xs.map (edit i b)) = Store.edit i b (raw xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨c,_ | ⟨j,v⟩⟩ := x
    · exact congrArg (none :: ·) ih
    · change (edit i b _).data :: raw _ = Store.edit i b (some (j,v) :: raw xs)
      rw [ih,Store.edit]
      by_cases eq : i = j <;> simp [edit,eq]

/-- Single pass, first empty bin with sufficient capacity. -/
def place (n : Nat) (b : Box) : List Bin → List Bin
  | [] => [⟨b.fields.length,some (n,b)⟩]
  | x :: xs => if x.fits b.fields.length then ⟨x.capacity,some (n,b)⟩ :: xs
               else x :: place n b xs

def Available (need : Nat) (xs : List Bin) :=
  ∃ x ∈ xs, x.data = none ∧ need ≤ x.capacity

theorem fits_iff {need x} :
    Bin.fits need x = true ↔ x.data = none ∧ need ≤ x.capacity := by
  simp [Bin.fits]

/-- An allocation is appended iff there is no legal physical slot. -/
theorem selection (xs : List Bin) (n : Nat) (b : Box) :
    (Available b.fields.length xs ∧
      ∃ pre x post, xs = pre ++ x :: post ∧
        (∀ y ∈ pre, y.fits b.fields.length = false) ∧
        x.data = none ∧ b.fields.length ≤ x.capacity ∧
        place n b xs = pre ++ ⟨x.capacity,some (n,b)⟩ :: post) ∨
    (¬ Available b.fields.length xs ∧
      place n b xs = xs ++ [⟨b.fields.length,some (n,b)⟩]) := by
  induction xs with
  | nil => right; exact ⟨by simp [Available],rfl⟩
  | cons x xs ih =>
    rw [place]
    split
    · rename_i hit
      obtain ⟨e,le⟩ := fits_iff.mp hit
      exact .inl ⟨⟨x,.head _,e,le⟩,[],x,xs,rfl,by simp,e,le,rfl⟩
    · rename_i miss
      rcases ih with ⟨⟨y,m,h⟩,pre,z,post,e,p,a,l,q⟩ | ⟨empty,e⟩
      · exact .inl ⟨⟨y,.tail _ m,h⟩,x::pre,z,post,by simp [e],
          by simp [Bool.eq_false_iff.mpr miss]; exact p,a,l,by simp [q]⟩
      · right
        refine ⟨?_,by simp [e]⟩
        rintro ⟨y,m,h⟩
        rcases List.mem_cons.mp m with rfl | tail
        · exact miss (fits_iff.mpr h)
        · exact empty ⟨_,tail,h⟩

theorem placed {xs n} (ok : Store.Good n (raw xs)) (b : Box) :
    Store.Added n b (raw xs) (raw (place n b xs)) := by
  induction xs with
  | nil => exact Store.Added.here ok
  | cons x xs ih =>
    change Store.Good n (x.data :: raw xs) at ok
    rw [place]
    split
    · rename_i hit
      change Store.Added n b (x.data :: raw xs) _
      rw [(fits_iff.mp hit).1] at ok ⊢
      exact Store.Added.here (xs := raw xs) ok
    · exact Store.Added.skip ok ih

structure Pool where
  next : Nat
  bins : List Bin
  ok : Store.Good next (raw bins)

def Pool.store (s : Pool) : Store := ⟨s.next,raw s.bins⟩
def Pool.view (s : Pool) := s.store.view
def Pool.get (s : Pool) (i : Nat) : Option (Option Box) :=
  if i < s.next then some (Store.lookup i (raw s.bins)) else none
def Pool.set (s : Pool) (i : Nat) (b : Option Box) : Pool :=
  ⟨s.next,s.bins.map (edit i b),by rw [edit_raw]; exact Store.valid_edit s.ok i b⟩
def Pool.push (s : Pool) (b : Box) : Pool :=
  ⟨s.next+1,place s.next b s.bins,(placed s.ok b).1⟩
def emptyPool : Pool := ⟨0,[],trivial⟩

@[simp] theorem length_view (s : Pool) : s.view.length = s.next := Store.length_view s.store

theorem get_eq (s : Pool) (i : Nat) : s.view[i]? = s.get i := by
  exact Recycling.get_eq ⟨s.store,s.ok⟩ i

theorem set_eq {s : Pool} {i old} (hit : s.get i = some (some old)) (x : Option Box) :
    (s.set i x).view = s.view.set i x := by
  have eq : (s.set i x).store = s.store.put i x := by
    simp [Pool.store,Pool.set,Store.put,edit_raw]
  unfold Pool.view
  rw [eq]
  exact Store.view_put (s := s.store) (old := old)
    (by change cell s.view i = _; simp [cell,get_eq,hit]) x

theorem push_eq (s : Pool) (b : Box) : (s.push b).view = s.view ++ [some b] :=
  Store.view_insert (s := s.store) (placed s.ok b).2

theorem gap_after_release {x : Bin} {i : Nat} {b : Box} (e : x.data = some (i,b)) :
    (edit i none x).data = none ∧ (edit i none x).capacity = x.capacity ∧
      b.fields.length ≤ x.capacity := by
  simp [edit,e,Bin.capacity]
  exact Nat.le_max_right _ _

#print axioms selection
#print axioms push_eq

instance storage : Pooled.Storage Pool where
  empty := emptyPool
  next := Pool.next
  get := Pool.get
  set := Pool.set
  push := Pool.push
  view := Pool.view
  empty_eq := rfl
  length_view := length_view
  get_eq := get_eq
  set_eq := set_eq
  push_eq := push_eq

abbrev RState := Pooled.RState Pool
abbrev RFrame := Pooled.RFrame Pool
abbrev init := Pooled.init (P := Pool)
export Pooled (step step_eq observation)

end Yuta.Memory.Sized
