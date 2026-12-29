import Yuta.Surface.ReadIndex

/-! Restrict a long list of spellings to a short scope, in source order. -/
namespace Surface.Reread.Index
open List

private theorem gathered (xs : List (String × Nat)) (keys : List String) (h : keys.Nodup) :
    (keys.flatMap (groups Prod.fst xs).get).Perm (xs.filter (fun x => keys.contains x.1)) := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨a,b⟩ := nodup_cons.mp h
    rw [flatMap_cons,groups_eq]
    apply Perm.trans (Perm.append_left _ (ih b))
    have e := filter_append_perm (fun x => x.1 == k) (xs.filter fun x => (k::ks).contains x.1)
    rw [filter_filter,filter_filter] at e
    refine Perm.trans (Perm.of_eq ?_) e
    congr 1
    · apply filter_congr
      intro x _
      by_cases p : x.1 = k <;> simp [p]
    · apply filter_congr
      intro x _
      by_cases p : x.1 = k <;> simp [p,a]

private def ordered (idx : Search (List (String × Nat))) (keys : List String) :=
  ((keys.flatMap idx.get).mergeSort fun a b => decide (a.2 ≤ b.2)).map Prod.fst

private theorem ordered_eq (xs keys : List String) (h : keys.Nodup) :
    ordered (groups Prod.fst xs.zipIdx) keys = xs.filter keys.contains := by
  let le := fun a b : String × Nat => decide (a.2 ≤ b.2)
  let ys := keys.flatMap (groups Prod.fst xs.zipIdx).get
  have perm := (mergeSort_perm ys le).trans (gathered xs.zipIdx keys h)
  have p : Pairwise (fun a b => le a b = true) xs.zipIdx := by
    simp only [le,decide_eq_true_eq]
    rw [← pairwise_map (f := Prod.snd),zipIdx_map_snd]
    exact pairwise_le_range'
  have q := Perm.eq_of_pairwise (le := fun a b => le a b = true) (fun a b ha hb i j => by
    have a' := mem_zipIdx_iff_getElem?.mp (mem_filter.mp (perm.mem_iff.mp ha)).1
    have b' := mem_zipIdx_iff_getElem?.mp (mem_filter.mp hb).1
    have e := Nat.le_antisymm (of_decide_eq_true i) (of_decide_eq_true j)
    rw [e] at a'
    exact Prod.ext (Option.some.inj (a'.symm.trans b')) e)
    (pairwise_mergeSort (le := le) (by simp [le]; omega) (by simp [le]; omega) ys)
    (p.filter _) perm
  change (ys.mergeSort le).map Prod.fst = _
  rw [q]
  simpa only [zipIdx_map_fst,Function.comp_def] using
    (filter_map (f := Prod.fst) (p := keys.contains) (l := xs.zipIdx)).symm

structure Positions where
  find : List String → List String

@[noinline] def positions (xs : List String) : Positions :=
  let idx := groups Prod.fst xs.zipIdx
  ⟨fun ks => if ks.length ≤ 16 && ks.eraseDups.Nodup then ordered idx ks.eraseDups
    else xs⟩

theorem positions_eq (xs ks) {f : String → Option α} (h : ∀ x y, f x = some y → x ∈ ks) :
    ((positions xs).find ks).filterMap f = xs.filterMap f := by
  simp only [positions]
  split
  · rename_i e
    simp at e
    rw [ordered_eq _ _ e.2]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases a : f x with
      | some y => simp [h x y a,a,ih]
      | none =>
        rw [List.filter_cons]
        split <;> simp [a,ih]
  · rfl

end Surface.Reread.Index
