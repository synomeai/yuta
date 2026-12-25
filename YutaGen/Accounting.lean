import YutaGen.Search

namespace YutaGen
open YutaCore YutaUsage

/-- Only the variable leaves of the constructed value. Type annotations
do not count as resource consumption. -/
def leaves : Term n → List (Fin n)
  | .var i => [i]
  | .pack _ a b => leaves a ++ leaves b
  | _ => []

theorem accounting {g : Ctx n} {d : Nat} {t : Term n} {xs : List (Fin n)}
    {p : PartialTerm n} (h : p ∈ construct g d t xs) :
    xs.Perm (leaves p.term ++ p.left) := by
  induction d generalizing t xs p with
  | zero => simp [construct] at h
  | succ d ih =>
    have varCase {q : Term n} (v : p ∈ xs.filterMap (fun i =>
        if lookup g i == q then some (PartialTerm.mk (.var i) (xs.erase i)) else none)) :
        xs.Perm (leaves p.term ++ p.left) := by
      obtain ⟨i,mem,e⟩ := List.mem_filterMap.mp v
      split at e <;> cases e
      exact List.perm_cons_erase mem
    cases t <;> simp only [construct] at h
    all_goals try exact varCase h
    rcases List.mem_append.mp h with v | pairs
    · exact varCase v
    obtain ⟨x,hx,ys⟩ := List.mem_flatMap.mp pairs
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ys
    simpa only [leaves,List.append_assoc] using
      (ih hx).trans ((ih hy).append_left (leaves x.term))

theorem noDuplicate {g : Ctx n} {d : Nat} {t : Term n} {xs : List (Fin n)}
    {p : PartialTerm n} (h : p ∈ construct g d t xs) (u : xs.Nodup) :
    (leaves p.term).Nodup :=
  (List.nodup_append.mp ((accounting h).nodup_iff.mp u)).1

end YutaGen
