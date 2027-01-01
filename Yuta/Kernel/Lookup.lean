import Init

/-! Lookup in association lists with possibly repeated keys. -/
namespace List
variable {κ α : Type} [BEq κ] [LawfulBEq κ] {k : κ} {v : α} {xs : List (κ × α)}

theorem mem_of_lookup (h : xs.lookup k = some v) : (k,v) ∈ xs := by
  obtain ⟨_,_,rfl,_⟩ := lookup_eq_some_iff.mp h
  exact mem_append_right _ (.head _)

/-- Permuting the entries can select exactly the values recorded for the key. -/
theorem exists_perm_lookup_iff : (∃ ys, xs.Perm ys ∧ ys.lookup k = some v) ↔ (k,v) ∈ xs := by
  constructor
  · rintro ⟨ys,p,e⟩
    exact p.mem_iff.mpr (mem_of_lookup e)
  · intro h
    obtain ⟨l,r,rfl⟩ := mem_iff_append.mp h
    exact ⟨(k,v)::(l ++ r),(perm_cons_append_cons _ (.refl _)).symm,lookup_cons_self⟩

end List
