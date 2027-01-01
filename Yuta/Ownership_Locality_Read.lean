import Yuta.Ownership_Locality_Heap

namespace Locality.Memory
open Research.Ownership CompositionOrigin.Incidence

/-- Dual to the external test in Heap.lean. The observer is the local
program itself. Fixing rights lets the observer see only owned cells. -/
def inside (a : Rights) (h : Heap) (d : Addr × Cell) :=
  (∃ g, a d.1 = some g) ∧ h d.1 = d.2

def Private (a f : Rights) (get : Heap → Option Nat) :=
  ∀ h j, Valid h a f → Valid j a f → le (inside a) h j → get h = get j

/-- Exact read authority for a live address, restricting both inputs
to the same valid split. The counterfactual heap is constructed here. -/
theorem readIff {a f : Rights} {h : Heap} {p : Addr} {g : Gen}
    (ok : Valid h a f) (live : active h p = some g) :
    Private a f (fun j => (j p).value) ↔ a p = some g := by
  constructor
  · intro priv
    rcases ok p with ⟨z,_⟩ | ⟨_,e⟩
    · obtain ⟨v,hv⟩ : ∃ v, (h p).value = some v := by
        cases e : (h p).value with
        | none => simp [active,e] at live
        | some v => exact ⟨v,rfl⟩
      let j := write h p (v+1)
      have valid : Valid j a f := by
        have same : active j = active h := by
          funext i
          by_cases e : i = p
          · subst i; simp [active,j,write,put,hv]
          · simp [active,j,write,put,e]
        unfold Valid
        rw [same]
        exact ok
      have hidden : le (inside a) h j := by
        rintro ⟨i,c⟩ ⟨⟨k,hk⟩,e⟩
        change a i = some k at hk
        have ne : i ≠ p := by rintro rfl; rw [z] at hk; contradiction
        exact ⟨⟨k,hk⟩,by simpa [j,write,put,ne] using (show h i = c from e)⟩
      have bad := priv h j ok valid hidden
      simp [hv,j,write,put] at bad
    · exact e.trans live
  · intro own j k _ _ l
    exact congrArg Cell.value (l (p,j p) ⟨⟨g,own⟩,rfl⟩).2.symm

/-- The two directions of information flow coincide for whole cells.
This implication does not assume a read/write permission axiom. -/
theorem duality {a f : Rights} {h : Heap} {p : Addr} {g : Gen}
    (ok : Valid h a f) (live : active h p = some g) :
    Private a f (fun j => (j p).value) ↔
      ∀ v, le test (h,a) (write h p v,a) :=
  (readIff ok live).trans (writeIff ok live).symm

/-- Returning a secret leaves every cell and ticket unchanged. -/
theorem leak :
    (∀ s : State, le test s s) ∧
    ¬ Private noneHeld (fun _ => some 0) (fun j => (j 0).value) := by
  refine ⟨fun _ _ e => e,fun priv => ?_⟩
  have bad := (readIff (h := fun _ => ⟨0,some 0⟩) (g := 0) (p := 0)
    (a := noneHeld) (f := fun _ => some 0) (fun _ => .inl ⟨rfl,rfl⟩) rfl).mp priv
  contradiction
end Locality.Memory
