import Yuta.Kernel.Memory.Shift
namespace Yuta.Memory
open Frag Model
open YutaUsage (Mode)
variable {g e : Env} {r u : Rho} {xs ys zs : Stack} {s : Nat → Prop} {n : Nat}

theorem sites_append (g e : Env) : sites (g ++ e) = sites g ++ sites e :=
  List.filterMap_append

theorem FitsAt.append (l : FitsAt xs g r) (q : FitsAt xs e u) :
    FitsAt xs (g ++ e) (r ++ u) := by
  induction l with
  | nil => exact q
  | cons z _ ih => exact .cons z ih

theorem FitsAt.cut (q : FitsAt xs (g ++ e) (r ++ u)) (len : g.length = r.length) :
    FitsAt xs g r ∧ FitsAt xs e u := by
  induction g generalizing r with
  | nil => have := List.length_eq_zero_iff.mp len.symm; subst r; exact ⟨.nil,q⟩
  | cons z g ih =>
    cases r with
    | nil => simp at len
    | cons x r =>
      cases q with
      | cons a b =>
        obtain ⟨l,t⟩ := ih b (by simpa using len)
        exact ⟨.cons a l,t⟩

theorem FitsAt.length (q : FitsAt xs g r) : g.length = r.length := by
  induction q <;> simp_all

theorem Layout.bound (q : Layout g r xs) {i} (m : i ∈ sites g) : i < xs.length := by
  obtain ⟨x,z,_⟩ := q.cover m
  exact (List.getElem?_eq_some_iff.mp z).choose

structure Segment (g : Env) (r : Rho) (xs : Stack) : Prop extends Layout g r xs where
  covers : ∀ i < xs.length, i ∈ sites g

theorem Segment.join (q : Segment g r xs) (l : Layout e u ys) :
    Layout (g ++ shift xs.length e) (r ++ u) (xs ++ ys) := by
  have z := l.shiftedBy xs
  have left : Layout g r (xs ++ ys) := q.toLayout.change
    (fun _ m => List.getElem?_append_left (q.toLayout.bound m))
  refine ⟨left.fit.append z.fit,?_⟩
  rw [sites_append,List.Nodup,List.pairwise_append]
  exact ⟨q.distinct,z.distinct,fun _ m _ k eq => by
    subst eq; exact Nat.not_le.mpr (q.toLayout.bound m) (shifted k)⟩

theorem Segment.append (q : Segment g r xs) (l : Segment e u ys) :
    Segment (g ++ shift xs.length e) (r ++ u) (xs ++ ys) := by
  refine ⟨q.join l.toLayout,?_⟩
  intro i lt
  rw [sites_append,List.mem_append,sites_shift]
  by_cases h : i < xs.length
  · exact .inl (q.covers i h)
  · rw [List.length_append] at lt
    exact .inr (List.mem_map.mpr ⟨i-xs.length,l.covers _ (by omega),by omega⟩)

theorem Segment.cut {spent out : Rho} (q : Segment g r xs)
    (l : Layout (g ++ shift xs.length e) (spent ++ out) zs) (len : spent.length = r.length)
    (fix : Fixed (g ++ shift xs.length e) (xs ++ ys) zs) (clear : Clear spent) :
    ∃ pre post, zs = pre ++ post ∧ pre.length = xs.length ∧ Clean pre ∧
      Layout e out post ∧ Fixed e ys post := by
  obtain ⟨a,b⟩ := l.fit.cut (q.fit.length.trans len.symm)
  have nd := l.distinct
  rw [sites_append,List.Nodup,List.pairwise_append] at nd
  have sz := fix.size
  rw [List.length_append] at sz
  have eq : zs = zs.take xs.length ++ zs.drop xs.length := (List.take_append_drop _ _).symm
  have le : (zs.take xs.length).length = xs.length := by simp; omega
  refine ⟨_,_,eq,le,?_,?_,?_⟩
  · apply Layout.clean (ys := zs.drop xs.length) (g := g) _ clear (by rw [le]; exact q.covers)
    rw [← eq]
    exact ⟨a,nd.1⟩
  · apply Layout.unshift (xs := zs.take xs.length)
    rw [← eq,le]
    exact ⟨b,nd.2.1⟩
  · constructor
    · simp [sz]
    intro i n
    rw [List.getElem?_drop,fix.outside _ ?_,List.getElem?_append_right (by omega)]
    · simp
    rw [sites_append,List.mem_append,sites_shift]
    rintro (h | h)
    · have := q.toLayout.bound h; omega
    · obtain ⟨j,m,w⟩ := List.mem_map.mp h
      exact n (by rwa [show i = j by omega])

theorem Segment.done (q : Segment g r xs) (l : Layout g u zs)
    (fix : Fixed g (xs ++ ys) zs) (clear : Clear u) :
    ∃ pre, zs = pre ++ ys ∧ pre.length = xs.length ∧ Clean pre := by
  have sz := fix.size
  rw [List.length_append] at sz
  have eq : zs.drop xs.length = ys := by
    apply List.ext_getElem?; intro i
    rw [List.getElem?_drop,fix.outside _ ?_,List.getElem?_append_right (by omega)]
    · simp
    · intro m; have := q.toLayout.bound m; omega
  have z : zs = zs.take xs.length ++ ys := by rw [← eq,List.take_append_drop]
  have le : (zs.take xs.length).length = xs.length := by simp; omega
  refine ⟨_,z,le,?_⟩
  apply Layout.clean (ys := ys) (g := g) _ clear (by rw [le]; exact q.covers)
  rw [← z]
  exact l

end Yuta.Memory
