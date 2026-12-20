import research.Acquisition

namespace Yuta.K2.Conv.Acquisition
open Mixed K1 ReuseBoundary

variable {n : Nat} {Γ : Ctx n} {b : Mode} {A X x : Term n}
  {t T : Term (n+1)} {p : Plan (n+1)} {d : Demand (n+1)} {r : Plan n}

-- A result with no remaining demand may be inserted while the body still
-- owns other slots. It may refer to the outer context in its types.
theorem openHandoff (h : Summary (.bind Γ b A) t T d p)
    (ty : Typed Γ x X) (j : Join X A) (f : Flow Γ x (fun _ => 0) r) :
    ∃ U, Join U (inst T x) ∧
      Summary Γ (inst t x) U (outer d) (p.sub (Fin.cases r Plan.var)) := by
  have fit : Fits (modes Γ) b (fun _ => 0) := by
    apply fitsIff.mpr
    intro u ok q _
    simp only [Rig.mc q (0 : D),Rig.zm,Rig.ac _ (0 : D),Rig.za]
    exact ok
  have z := ReuseBoundary.insert h ty j f fit
  rw [plugAct] at z
  simp only [Rig.mc _ (0 : D),Rig.zm,Rig.ac _ (0 : D),Rig.za] at z
  exact z

theorem linearDelivery (h : Summary (.bind Γ b A) t T d p)
    (lin : b = .linear ∨ b = .erased) : d 0 = lo b :=
  Within.exact (fun c => ⟨h.ok.1 0 c,h.ok.2 0 c⟩) lin

-- No projection of the incoming witness is required. Even the original
-- body may have retained free slots; the runtime layout is packed.
theorem ghostHandoff (h : Summary (.bind Γ b A) t T d p)
    (ty : Typed Γ x X) (j : Join X A) (f : Flow Γ x (fun _ => 0) r)
    (ghost : live b = false) {c : Code (width Γ)}
    (body : emit (drop (layout Γ)) p = some c) :
    ∃ U q, Join U (inst T x) ∧ Summary Γ (inst t x) U (outer d) q ∧
      emit (layout Γ) q = some c := by
  obtain ⟨_,eq,s⟩ := openHandoff h ty j f
  have pre : emit (layout Γ) (applyPlan b (.bind (live b) p) r) = some c := by
    simpa [applyPlan,ghost,emit] using body
  obtain ⟨z,e,hz⟩ := projectBeta b p r _ _ pre
  simp [ghost] at hz
  exact ⟨_,_,eq,s,hz.symm ▸ e⟩

end Yuta.K2.Conv.Acquisition
