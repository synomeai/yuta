import Yuta.Ownership_Memory_Acceptance

namespace Yuta.Memory.Recycling
open Model

/-- Logical allocation numbers increase monotonically. The physical list
    need not grow when a previously retired slot can hold the new box. -/
structure Store where
  next : Nat
  slots : List (Option (Nat × Box))

namespace Store
abbrev Slots := List (Option (Nat × Box))

def lookup (i : Nat) : Slots → Option Box
  | [] => none
  | none :: xs => lookup i xs
  | some (j,b) :: xs => if i = j then some b else lookup i xs

def view (s : Store) : Heap :=
  List.ofFn (fun i : Fin s.next => lookup i.val s.slots)

def edit (i : Nat) (b : Option Box) : Slots → Slots
  | [] => []
  | none :: xs => none :: edit i b xs
  | some (j,v) :: xs =>
    (if i = j then b.map (fun w => (j,w)) else some (j,v)) :: edit i b xs

def put (s : Store) (i : Nat) (b : Option Box) : Store :=
  ⟨s.next,edit i b s.slots⟩

def insertAtGap (i : Nat) (b : Box) : Slots → Slots
  | [] => [some (i,b)]
  | none :: xs => some (i,b) :: xs
  | some x :: xs => some x :: insertAtGap i b xs

def push (s : Store) (b : Box) : Store :=
  ⟨s.next+1,insertAtGap s.next b s.slots⟩

def Good (n : Nat) : Slots → Prop
  | [] => True
  | none :: xs => Good n xs
  | some (i,_) :: xs => i < n ∧ lookup i xs = none ∧ Good n xs

def Valid (s : Store) := Good s.next s.slots

@[simp] theorem length_view (s : Store) : s.view.length = s.next := by simp [view]
theorem empty_valid : Store.Valid ⟨0,[]⟩ := by trivial

theorem lookup_edit (i j : Nat) (b : Option Box) (xs : Slots) :
    lookup j (edit i b xs) =
      if j = i then (lookup j xs).bind (fun _ => b) else lookup j xs := by
  induction xs with
  | nil => simp [lookup,edit]
  | cons x xs ih =>
    match x with
    | none => exact ih
    | some (k,v) =>
      by_cases h : i = k
      · subst k
        by_cases g : j = i
        · subst j
          cases b <;> simp [edit,lookup,ih]
        · cases b <;> simp [edit,lookup,ih,g]
      · by_cases g : j = k
        · subst j; simp [edit,lookup,h,Ne.symm h]
        · simp [edit,lookup,ih,h,g]

theorem valid_edit {n : Nat} {xs : Slots} (ok : Good n xs) (i : Nat) (b : Option Box) :
    Good n (edit i b xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    match x with
    | none => exact ih ok
    | some (k,v) =>
      obtain ⟨lt,absent,good⟩ := ok
      have z : lookup k (edit i b xs) = none := by simp [lookup_edit,absent]
      specialize ih good
      by_cases h : i = k
      · cases b <;> simp only [edit,ite_eq_left h,Option.map_none,Option.map_some,Good]
        · exact ih
        · exact ⟨lt,z,ih⟩
      · rw [edit,ite_eq_right h]
        exact ⟨lt,z,ih⟩

variable {s : Store}

theorem valid_put (ok : s.Valid) (i : Nat) (b : Option Box) : (s.put i b).Valid :=
  valid_edit ok i b

/-- The next handle is unused and increasing the bound preserves every slot. -/
theorem fresh {n xs} (ok : Good n xs) : lookup n xs = none ∧ Good (n+1) xs := by
  induction xs with
  | nil => exact ⟨rfl,trivial⟩
  | cons x xs ih =>
    match x with
    | none => exact ih ok
    | some (k,v) =>
      obtain ⟨lt,h,g⟩ := ok
      obtain ⟨miss,rest⟩ := ih g
      exact ⟨(ite_eq_right (Nat.ne_of_gt lt)).trans miss,Nat.lt_succ_of_lt lt,h,rest⟩

/-- Placement may skip any prefix, including free but undersized bins. -/
def Added (n : Nat) (b : Box) (xs ys : Slots) : Prop :=
  Good (n+1) ys ∧ ∀ j, lookup j ys = if j = n then some b else lookup j xs

theorem Added.here {n xs b} (ok : Good n xs) : Added n b xs (some (n,b)::xs) :=
  ⟨⟨Nat.lt_succ_self _,fresh ok⟩,fun _ => rfl⟩

theorem Added.skip {n b x xs ys} (ok : Good n (x::xs))
    (tail : Good n xs → Added n b xs ys) : Added n b (x::xs) (x::ys) := by
  match x with
  | none => exact tail ok
  | some (k,v) =>
    obtain ⟨lt,h,g⟩ := ok
    obtain ⟨valid,get⟩ := tail g
    have ne := Nat.ne_of_lt lt
    refine ⟨⟨Nat.lt_succ_of_lt lt,by rw [get,ite_eq_right ne,h],valid⟩,fun j => ?_⟩
    by_cases e : j = k
    · subst j; simp [lookup,ne]
    · simp [lookup,e,get]

theorem insert {n xs} (ok : Good n xs) (b : Box) : Added n b xs (insertAtGap n b xs) := by
  induction xs with
  | nil => exact Added.here ok
  | cons x xs ih =>
    cases x with
    | none => exact Added.here (xs := xs) ok
    | some p => exact Added.skip ok ih

theorem valid_push (ok : s.Valid) (b : Box) : (s.push b).Valid :=
  (insert ok b).1

theorem lookup_of_cell {i old} (e : cell s.view i = some old) : lookup i s.slots = some old := by
  obtain ⟨_,found⟩ := List.getElem?_eq_some_iff.mp (getCell e)
  simpa [view] using found

theorem view_put {i : Nat} {old : Box} (e : cell s.view i = some old) (b : Option Box) :
    (s.put i b).view = s.view.set i b := by
  have hit := lookup_of_cell e
  apply List.ext_getElem
  · simp [put]
  · intro j hj hj'
    by_cases h : j = i
    · subst j; simp [view,put,lookup_edit,hit]
    · simp [view,put,lookup_edit,h,Ne.symm h]

theorem get_view (s : Store) (j : Nat) (hj : j < s.view.length) :
    s.view[j] = lookup j s.slots := by simp [view]

/-- Logical allocation only depends on lookup, regardless of the physical slot chosen. -/
theorem view_insert {xs : Slots} {b : Box}
    (h : ∀ j, lookup j xs = if j = s.next then some b else lookup j s.slots) :
    (Store.mk (s.next+1) xs).view = s.view ++ [some b] := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    by_cases lt : j < s.next
    · rw [List.getElem_append_left (by simpa using lt)]
      simp [get_view,h,Nat.ne_of_lt lt]
    · have eq : j = s.next := by simp at hj; omega
      subst j
      rw [List.getElem_append_right (by simp)]
      simp [get_view,h]

theorem view_push (ok : s.Valid) (b : Box) :
    (s.push b).view = s.view ++ [some b] :=
  view_insert (s := s) (insert ok b).2

@[simp] theorem length_edit (i : Nat) (b : Option Box) (xs : Slots) :
    (edit i b xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    match x with
    | none | some (_,_) => simp [edit,ih]

@[simp] theorem length_put (s : Store) (i : Nat) (b : Option Box) :
    (s.put i b).slots.length = s.slots.length := length_edit i b s.slots

theorem gap_after_free {i : Nat} {v : Box} {xs : Slots}
    (e : lookup i xs = some v) : none ∈ edit i none xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    match x with
    | none => exact .head _
    | some (j,b) =>
      by_cases eq : i = j
      · simp [edit,eq]
      · rw [lookup,ite_eq_right eq] at e
        exact .tail _ (ih e)

theorem length_insert (i : Nat) (b : Box) (xs : Slots) :
    (insertAtGap i b xs).length = if none ∈ xs then xs.length else xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    match x with
    | none => simp [insertAtGap]
    | some (_,_) => simp [insertAtGap,ih]; split <;> rfl

theorem length_push (s : Store) (b : Box) :
    (s.push b).slots.length =
      if none ∈ s.slots then s.slots.length else s.slots.length+1 :=
  length_insert _ _ _

/-- Overwriting a retired cell need not grow the physical list, even
    though the new object has a fresh logical address. -/
theorem free_push {i : Nat} {old : Box} (e : cell s.view i = some old) (b : Box) :
    ((s.put i none).push b).slots.length = s.slots.length ∧
    ((s.put i none).push b).next = s.next + 1 := by
  have gap : none ∈ (s.put i none).slots := gap_after_free (lookup_of_cell e)
  rw [length_push,ite_eq_left gap,length_put]
  exact ⟨rfl,rfl⟩

#print axioms view_put
#print axioms view_push
#print axioms valid_push
#print axioms valid_put
#print axioms free_push
end Store
end Yuta.Memory.Recycling
