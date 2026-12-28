import Yuta.Kernel.Memory.Values

/-! The kernel boundary. Only the settled case supplies a complete
stack derivation so far. Normalizing and then compiling is a different
execution from compiling a term that still has redexes. -/
namespace Yuta.Memory
open OneContext UK2 UK3 Model
variable {D : Fams} {is : List Item} {t a w : Expr} {u : Uses} {p : Program}

theorem checkedValue (T : Table D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u) (red : Star ((scope is).at_ t) w)
    (nf : Compute.settled w = true) (gen : Compiles D.sig w p) :
    ∃ hist v, Finishes p hist v := by
  have j := (b.safe T ok red).1
  rw [wholeCtx full] at j
  exact settles T.closed ⟨⟨_,j⟩,nf⟩ gen

theorem checkedScheduled (T : Table D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u) (nf : Compute.settled ((scope is).at_ t) = true)
    (gen : Compiles D.sig ((scope is).at_ t) p) : Scheduled p := by
  obtain ⟨_,_,tr⟩ := checkedValue T b full ok .refl nf gen
  exact tr.scheduled

theorem checkedSafe (T : Table D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u) (nf : Compute.settled ((scope is).at_ t) = true)
    (gen : Compiles D.sig ((scope is).at_ t) p) (n : Nat) (f : Fault) :
    run n (init p) ≠ .failed f :=
  Model.safe (checkedScheduled T b full ok nf gen) n f

theorem checkedNoLeaks (T : Table D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u) (nf : Compute.settled ((scope is).at_ t) = true)
    (gen : Compiles D.sig ((scope is).at_ t) p) {n h v}
    (stop : run n (init p) = .done h v) (i : Nat) :
    (∃ box, cell h i = some box) ↔ Reach h [v] i :=
  Model.noLeaks (checkedScheduled T b full ok nf gen) stop i

theorem checkedTerminates (T : Table D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u) (nf : Compute.settled ((scope is).at_ t) = true)
    (gen : Compiles D.sig ((scope is).at_ t) p) :
    ∃ n h v, run n (init p) = .done h v := by
  obtain ⟨_,v,tr⟩ := checkedValue T b full ok .refl nf gen
  obtain ⟨n,h,s,_⟩ := tr.terminates
  exact ⟨n,h,v,s⟩

theorem normalImage (T : Table D) (b : Built D is) (full : Whole is)
    (ok : TermOK D (scope is) t a u) :
    ∃ k w, Star ((scope is).at_ t) w ∧ (∀ m ≥ k, computeAt m ((scope is).at_ t) = .ok w) ∧
      (∃ p, Compiles D.sig w p) ∧ ∀ p, Compiles D.sig w p → ∃ hist v, Finishes p hist v := by
  obtain ⟨k,w,f⟩ := Compute.ends (T.ready.strong (b.stands T).formed ok.typed)
  obtain ⟨red,nf⟩ := Compute.correct (f k (Nat.le_refl _))
  obtain ⟨_,j,_⟩ := (b.safe T ok red).2.2
  rw [wholeCtx full] at j
  obtain ⟨e,z,_⟩ := erases (by simp [Param.flat,T.closed]) j
  exact ⟨k,w,red,f,⟨_,e,z,rfl⟩,fun _ => checkedValue T b full ok red nf⟩

end Yuta.Memory
