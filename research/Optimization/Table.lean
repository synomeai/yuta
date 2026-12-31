import Tests.Host.Fast

namespace Surface.Fast
open Yuta.Term

/-- One successful traversal justifies all later lookups, including misses. -/
theorem lookup_map {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) (i : Nat) : ys[i]? = xs[i]?.bind f := by
  induction xs generalizing ys i with
  | nil => simp at h; subst ys; simp
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    cases i with
    | zero => simp [ha]
    | succ i => simpa using ih hb i

/-- The actual Fast.tabled result, with the same evaluator and depth used
to make it. Every valid numeric argument hits; other indices miss. -/
theorem tabled_run {s : Shapes} {m : Tables} {f : Value} {op : Op}
    {k : String} {t n : Nat} {cs : Array Digits} {calls mode b}
    (idx : s.findIdx? (fun x => x.name == k) = some t)
    (kind : (s.getD t default).kind = .num (n+1) cs)
    (made : tabled s m f (.pi calls mode (.fam k []) b) = some op) (i : Nat) :
    op.run [.num t i] = (List.range (n+1))[i]?.bind
      (fun j => (enter m limit f (.num t j)).toOption) := by
  simp at kind
  unfold tabled at made
  simp only [idx] at made
  split at made
  · simp [kind] at made
  · simp [Option.bind_eq_some_iff,kind] at made
    obtain ⟨_,ys,h,_,rfl⟩ := made
    simpa [table] using lookup_map h i

theorem tabled_correct {s : Shapes} {m : Tables} {f : Value} {op : Op}
    {k : String} {t n : Nat} {cs : Array Digits} {calls mode b}
    (idx : s.findIdx? (fun x => x.name == k) = some t)
    (kind : (s.getD t default).kind = .num (n+1) cs)
    (made : tabled s m f (.pi calls mode (.fam k []) b) = some op)
    {i : Nat} (inside : i < n+1) (v : Value) :
    op.run [.num t i] = some v ↔ enter m limit f (.num t i) = .ok v := by
  rw [tabled_run idx kind made, List.getElem?_range inside]
  change (enter m limit f (.num t i)).toOption = some v ↔ _
  cases enter m limit f (.num t i) <;> simp [Except.toOption]

#print axioms tabled_correct
end Surface.Fast
