import Yuta.Kernel.OneContext.Reorder

/-! An edge points from a prerequisite to its user. Orders run oldest
first, while the kernel stores entries newest first. -/
namespace OneContext.Dependency
variable {α : Type} {edge : α → α → Prop} {xs ys zs : List α}

abbrev Before (edge : α → α → Prop) (x y : α) :=
  x ≠ y ∧ ¬ Relation.TransGen edge y x

def Topological (edge : α → α → Prop) (xs : List α) :=
  (∀ x ∈ xs, ¬ Relation.TransGen edge x x) ∧ xs.Pairwise (Before edge)

def Independent (edge : α → α → Prop) (x y : α) :=
  Before edge x y ∧ Before edge y x

/-- A finite sequence of adjacent exchanges, each with a local witness. -/
inductive Swaps (edge : α → α → Prop) : List α → List α → Prop where
  | refl (xs : List α) : Swaps edge xs xs
  | step (pre post : List α) {x y} (free : Independent edge x y) :
      Swaps edge (pre ++ x :: y :: post) (pre ++ y :: x :: post)
  | trans {a b c} : Swaps edge a b → Swaps edge b c → Swaps edge a c

theorem Swaps.cons (x : α) (s : Swaps edge xs ys) : Swaps edge (x::xs) (x::ys) := by
  induction s with
  | refl => exact .refl _
  | step pre post h => exact .step (x::pre) post h
  | trans _ _ a b => exact a.trans b

private theorem moveFront (x : α) (pre post : List α)
    (free : ∀ y ∈ pre, Independent edge y x) :
    Swaps edge (pre ++ x :: post) (x :: (pre ++ post)) := by
  induction pre with
  | nil => exact .refl _
  | cons y pre ih =>
    exact ((ih (fun z hz => free z (List.mem_cons_of_mem _ hz))).cons y).trans
      (.step [] _ (free y (by simp)))

/-- Move the next required vertex left across precisely the vertices
which are later in the target order. The two orders exclude both paths. -/
theorem Topological.swaps (a : Topological edge xs) (b : Topological edge ys)
    (same : xs.Perm ys) : Swaps edge xs ys := by
  induction ys generalizing xs with
  | nil => rw [same.eq_nil]; exact .refl _
  | cons y ys ih =>
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem (same.mem_iff.mpr List.mem_cons_self)
    have rest := (List.perm_middle.symm.trans same).cons_inv
    obtain ⟨lp,rp,cross⟩ := List.pairwise_append.mp a.2
    obtain ⟨first,last⟩ := List.pairwise_cons.mp b.2
    have short : Topological edge (pre ++ post) := by
      refine ⟨fun x hx => b.1 x (List.mem_cons_of_mem _ (rest.subset hx)),?_⟩
      exact List.pairwise_append.mpr ⟨lp,(List.pairwise_cons.mp rp).2,
        fun x hx z hz => cross x hx z (List.mem_cons_of_mem _ hz)⟩
    refine (moveFront y pre post ?_).trans
      ((ih short ⟨fun x hx => b.1 x (List.mem_cons_of_mem _ hx),last⟩ rest).cons y)
    intro x hx
    exact ⟨cross x hx y List.mem_cons_self,first x (rest.subset (List.mem_append_left _ hx))⟩

theorem Swaps.perm (s : Swaps edge xs ys) : xs.Perm ys := by
  induction s with
  | refl => exact .refl _
  | step pre post _ => exact (List.Perm.swap _ _ post).append_left pre
  | trans _ _ a b => exact a.trans b

theorem Swaps.preserves (s : Swaps edge xs ys) (a : Topological edge xs) :
    Topological edge ys := by
  induction s with
  | refl => exact a
  | trans _ _ l r => exact r (l a)
  | @step pre post x y free =>
    have same := (Swaps.step pre post free).perm
    refine ⟨fun z hz => a.1 z (same.symm.subset hz),?_⟩
    obtain ⟨lp,rp,cross⟩ := List.pairwise_append.mp a.2
    obtain ⟨fx,h⟩ := List.pairwise_cons.mp rp
    obtain ⟨fy,tail⟩ := List.pairwise_cons.mp h
    exact List.pairwise_append.mpr ⟨lp,List.pairwise_cons.mpr
      ⟨by simpa only [List.forall_mem_cons] using And.intro free.2 fy,
       List.pairwise_cons.mpr ⟨fun z hz => fx z (List.mem_cons_of_mem _ hz),tail⟩⟩,
       fun z hz w hw => cross z hz w ((List.Perm.swap x y post).subset hw)⟩

theorem Topological.iff_swaps (a : Topological edge xs) :
    Topological edge ys ∧ xs.Perm ys ↔ Swaps edge xs ys :=
  ⟨fun h => a.swaps h.1 h.2,fun s => ⟨s.preserves a,s.perm⟩⟩

/-- The graph must account for scope, including types and hidden bodies.
The two entries are checked over the same base. The later clients need
only be renamed, not assumed well typed in either of the two orders. -/
def Realizes (D : Fams) (edge : α → α → Prop) (place : List α → List Item)
    (vertices : List α) :=
  ∀ pre post x y, vertices.Perm (pre ++ x :: y :: post) →
    Topological edge (pre ++ x :: y :: post) → Independent edge x y →
    ∃ base a b late, Built D base ∧ ItemOK D (scope base) a ∧ ItemOK D (scope base) b ∧
      place (pre ++ x :: y :: post) = late ++ pairOver base a b ∧
      place (pre ++ y :: x :: post) = renamed Ren.exchange late ++ pairOver base b a

variable {D : Fams} {place : List α → List Item} {vertices : List α}

theorem Swaps.reorders (s : Swaps edge xs ys) (a : Topological edge xs)
    (ok : Realizes D edge place vertices) (all : vertices.Perm xs) : Reorders D (place xs) (place ys) := by
  induction s with
  | refl => exact .refl _
  | step pre post free =>
    obtain ⟨base,i,j,late,h,hi,hj,l,r⟩ := ok pre post _ _ all a free
    rw [l,r]
    exact .step late h hi hj
  | trans s _ left right => exact (left a all).trans (right (s.preserves a) (all.trans s.perm))

theorem Topological.built_iff (t : Table D) (ok : Realizes D edge place xs)
    (a : Topological edge xs) (b : Topological edge ys) (same : xs.Perm ys) :
    Built D (place xs) ↔ Built D (place ys) :=
  ((a.swaps b same).reorders a ok (.refl xs)).built_iff t

#print axioms Topological.iff_swaps
#print axioms Topological.built_iff
end OneContext.Dependency
