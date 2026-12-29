import Yuta.Kernel.Memory.Layout
namespace Yuta.Memory
open Frag Model
open YutaUsage (Mode)
variable {g : Env} {r : Rho} {xs ys zs : Stack} {s : Nat → Prop} {n : Nat}

theorem sites_shift (n : Nat) (g : Env) :
    sites (shift n g) = (sites g).map (· + n) := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    cases x with
    | none => exact ih
    | some x => exact congrArg (List.cons (x.1+n)) ih

theorem shifted {i : Nat} (h : i ∈ sites (shift n g)) : n ≤ i := by
  rw [sites_shift] at h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  omega

theorem Layout.shiftedBy (q : Layout g r xs) (pre : Stack) :
    Layout (shift pre.length g) r (pre ++ xs) := by
  obtain ⟨f,d⟩ := q
  constructor
  · clear d
    induction f with
    | nil => exact .nil
    | cons z _ ih =>
      cases z with
      | hole => exact .cons .hole ih
      | @present i x m e mode =>
        exact .cons (.present (i := i+pre.length) (by
          rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]; exact e) mode) ih
  · rw [sites_shift]
    rw [List.Nodup,List.pairwise_map]
    exact d.imp (fun a h => a (Nat.add_right_cancel h))

theorem Layout.unshift (q : Layout (shift xs.length g) r (xs ++ ys)) :
    Layout g r ys := by
  obtain ⟨f,d⟩ := q
  constructor
  · clear d
    induction g generalizing r with
    | nil => cases f; exact .nil
    | cons u g ih =>
      cases f with
      | cons z rest =>
        cases u with
        | none => cases z; exact .cons .hole (ih rest)
        | some u =>
          obtain ⟨i,m⟩ := u
          cases z with
          | present e mode =>
            rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel] at e
            exact .cons (.present e mode) (ih rest)
  · rw [sites_shift] at d
    rw [List.Nodup,List.pairwise_map] at d
    exact d.imp (fun a h => a (congrArg (· + xs.length) h))

theorem Fixed.peel (q : Fixed (shift xs.length g) (xs ++ ys) zs) :
    ∃ z, zs = xs ++ z ∧ Fixed g ys z := by
  have le : xs.length ≤ zs.length := by rw [q.size,List.length_append]; omega
  have pre : zs.take xs.length = xs := by
    apply List.ext_getElem?; intro i
    by_cases l : i < xs.length
    · rw [List.getElem?_take_of_lt l,q.outside i (fun h => (Nat.not_le.mpr l) (shifted h)),
        List.getElem?_append_left l]
    · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
  refine ⟨zs.drop xs.length,by rw [← pre] <;> simp [List.length_take,le],?_,?_⟩
  · simp [q.size]
  · intro i out
    rw [List.getElem?_drop,q.outside _ ?_,List.getElem?_append_right (by omega)]
    · simp
    · rw [sites_shift]
      intro e
      obtain ⟨j,m,z⟩ := List.mem_map.mp e
      exact out (by rwa [show i = j by omega])

theorem Fixed.strip (q : Fixed (shift xs.length g) (xs ++ ys) zs)
    {r} (l : Layout (shift xs.length g) r zs) :
    ∃ z, zs = xs ++ z ∧ Fixed g ys z ∧ Layout g r z := by
  obtain ⟨z,rfl,f⟩ := q.peel
  exact ⟨z,rfl,f,l.unshift⟩

theorem Layout.cover {i} (q : Layout g r xs) (hit : i ∈ sites g) :
    ∃ x, xs[i]? = some x ∧ some x ∈ r := by
  have f := q.fit
  clear q
  induction f with
  | nil => simp at hit
  | cons z _ ih =>
    cases z with
    | hole =>
      obtain ⟨x,e,m⟩ := ih hit
      exact ⟨x,e,.tail _ m⟩
    | present e _ =>
      rcases List.mem_cons.mp hit with rfl|h
      · exact ⟨_,e,.head _⟩
      obtain ⟨x,p,m⟩ := ih h
      exact ⟨x,p,.tail _ m⟩

def Clean (xs : Stack) := ∀ x ∈ xs, x.mode = reuse ∨ x.mode = .index

theorem Layout.clean (q : Layout g r (xs ++ ys)) (clear : Clear r)
    (all : ∀ i < xs.length, i ∈ sites g) : Clean xs := by
  intro x m
  obtain ⟨i,l,e⟩ := List.getElem_of_mem m
  obtain ⟨z,f,mem⟩ := q.cover (all i l)
  rw [List.getElem?_append_left l,List.getElem?_eq_getElem l,e] at f
  cases f
  exact clear _ mem

theorem Clean.path {a v tail bs} (c : Clean xs) (ok : SlotsOK s (xs ++ ys)) :
    Path s bs ⟨a,⟨linear,v⟩::(xs ++ ys),cleanup xs.length ++ tail⟩
      ⟨a,⟨linear,v⟩::ys,tail⟩ := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have rest : SlotsOK s (xs ++ ys) := fun _ m => ok _ (.tail _ m)
    rw [List.length_cons,cleanup,List.replicate_succ,List.cons_append]
    exact .cons (.drop (pre := [⟨linear,v⟩]) (c x (.head _))) (rest.temp v)
      (ih (fun _ m => c _ (.tail _ m)) rest)

end Yuta.Memory
