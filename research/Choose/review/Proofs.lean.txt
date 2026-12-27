open Surface Surface.Choose
namespace Review

theorem proofPair (ms : List Surface.Module) (p : Surface.Module)
    (hp : p ∈ ms) (hr : p.role = .proof) :
    (⟨p.via, some p.name⟩ : Candidate) ∈ Choose.candidates ms := by
  unfold Choose.candidates
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by rw [hr]; rfl⟩, rfl⟩

theorem onlyPair (ms : List Surface.Module) (i p : String)
    (h : (⟨some i, some p⟩ : Candidate) ∈ Choose.candidates ms) :
    ∃ m ∈ ms, m.role = .proof ∧ m.name = p ∧ m.via = some i := by
  simp [Choose.candidates] at h
  obtain ⟨m, ⟨hmem, hr⟩, hv, hn⟩ := h
  exact ⟨m,hmem,by cases hrole : m.role <;> rw [hrole] at hr <;> first | rfl | contradiction,hn,hv⟩

theorem erased (ms : List Surface.Module) (keep : List String)
    (m : Surface.Module) (h : m ∈ project ms keep) : m.adoption = none := by
  obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp h
  split at ha
  · cases ha
    rfl
  · contradiction

theorem complete (s m : Surface.Module) (h : missing s m = []) (i : Item)
    (hi : i ∈ s.items) (hole : isHole i = true)
    (role : lawHole i = (m.role == .proof)) : (itemOf m i.name).isSome = true := by
  cases he : itemOf m i.name with
  | some _ => rfl
  | none =>
    have hm : s!"{m.pos.show}: {m.name}: nothing fills {s.name}.{i.name} (declared at {i.pos.show})" ∈ missing s m :=
      List.mem_filterMap.mpr ⟨i,hi,by simp [hole,role,he,guard]⟩
    simp [h] at hm
#print axioms proofPair
#print axioms onlyPair
#print axioms erased
#print axioms complete
end Review
