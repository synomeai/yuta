import K2.Preservation

namespace Yuta.K2.Conv
open Mixed K1
variable {n : Nat} {Γ : Ctx n} {t u a : Term n} {d : Demand n} {p q : Plan n}

-- The label is the argument mode of the contracted redex.
inductive Head : Term n → Mode → Term n → Prop where
  | beta : Head (.app (.lam k b A body) x) b (inst body x)
  | fn : Head f b g → Head (.app f x) b (.app g x)

theorem Simulates.fn (h : Simulates b p q) (m : Mode) (r : Plan n) :
    Simulates b (applyPlan m p r) (applyPlan m q r) := by
  unfold applyPlan
  split
  · intro l ρ c e
    obtain ⟨f,hf,x,hx,rfl⟩ := appParts e
    obtain ⟨g,hg,st⟩ := h ρ _ hf
    refine ⟨.app g x,by simp [emit,hg,hx],?_⟩
    split at st
    · rename_i liveB
      simp only [liveB,ite_true]
      cases f <;> simp [Code.step] at st ⊢ <;> simp [st]
    · subst g
      split <;> first | rfl | contradiction
  · exact h

def Framed (Γ : Ctx n) (extra v : Demand n) := OK (modes Γ) (fun i => extra i + v i)

theorem framedApp {extra v : Demand n} :
    Framed Γ extra (combine b d v) ↔
    Framed Γ (fun i => extra i + hi b * v i) d := by
  have h (i : Fin n) : extra i + combine b d v i = extra i + hi b * v i + d i := by
    rw [combine,Rig.ac (d i),Rig.aa]
  simp only [Framed,h]

theorem Head.preserve (s : Head t b u) (ty : Typed Γ t a) (f : Flow Γ t d p)
    {extra : Demand n} (ok : Framed Γ extra d) :
    ∃ A e q, Typed Γ u A ∧ Join A a ∧ Flow Γ u e q ∧
      Framed Γ extra e ∧ Below e d ∧ Simulates b p q := by
  induction s generalizing a d p extra with
  | beta =>
    obtain ⟨_,h,j⟩ := ty.beta
    obtain ⟨_,_,g,o,l,r⟩ := f.betaFrame ty ok
    exact ⟨_,_,_,h,j,g,o,l,r⟩
  | fn _ ih =>
    cases ty with
    | app tf path tx eq =>
      cases f with
      | app other path' ff fx =>
        obtain ⟨_,rfl⟩ := (path'.asJoin.symm.trans ((other.unique tf).trans path.asJoin)).contracts
        obtain ⟨_,_,_,new,j,g,o,l,r⟩ := ih tf ff (framedApp.mp ok)
        obtain ⟨_,_,h,s,t⟩ := (j.trans path.asJoin).expose
        exact ⟨_,_,_,.app new h tx (eq.trans s.asJoin),t.asJoin.symm.subst (single _),
          .app new h g fx,framedApp.mpr o,
          fun i c => addMono _ _ _ _ (l i c) (Nat.le_refl _),r.fn _ _⟩

inductive Heads : Term n → Nat → Term n → Prop where
  | refl : Heads src 0 src
  | more : Head src b mid → Heads mid k v → Heads src (if live b then k+1 else k) v

inductive Steps : Code n → Nat → Code n → Prop where
  | refl : Steps c 0 c
  | more : c.step = some z → Steps z k out → Steps c (k+1) out

theorem Heads.forward (s : Heads t k u) (h : Summary Γ t a d p)
    {c : Code (width Γ)} (em : emit (layout Γ) p = some c) :
    ∃ A e q z, Summary Γ u A e q ∧ Join A a ∧ Below e d ∧
      emit (layout Γ) q = some z ∧ Steps c k z := by
  induction s generalizing a d p c with
  | refl => exact ⟨_,_,_,_,h,.refl _,fun _ _ => Nat.le_refl _,em,.refl⟩
  | more st _ ih =>
    have ok : Framed Γ (fun _ => 0) d := by simpa only [Framed,Rig.za] using h.ok
    obtain ⟨_,_,_,ty,j,f,o,l,r⟩ := st.preserve h.typed h.flow ok
    obtain ⟨_,e,step⟩ := r _ _ em
    obtain ⟨_,_,_,_,g,j',l',out,rest⟩ :=
      ih ⟨h.context,ty,f,by simpa only [Framed,Rig.za] using o⟩ e
    refine ⟨_,_,_,_,g,j'.trans j,l'.trans l,out,?_⟩
    split at step
    · rename_i b; simp only [b,ite_true]; exact .more step rest
    · rename_i b; simp only [b,step]; exact rest

theorem Steps.run {c z : Code n} (s : Steps c k z) (fuel : Nat) :
    c.run (fuel+k) = z.run fuel := by
  induction s with
  | refl => rfl
  | more e _ ih => rw [← Nat.add_assoc,Code.run,e]; exact ih

-- Once the projected endpoint is terminal, the count is sufficient for run.
-- A source lambda alone need not have a terminal projection.
theorem Heads.runTo (s : Heads t k u) (h : Summary Γ t a d p)
    {c z : Code (width Γ)} (em : emit (layout Γ) p = some c)
    (endFlow : Flow Γ u e q) (out : emit (layout Γ) q = some z)
    (halt : z.step = none) : c.run k = some z := by
  obtain ⟨_,_,_,_,g,_,_,eq,path⟩ := s.forward h em
  obtain ⟨_,rfl⟩ := g.flow.unique endFlow
  rw [out] at eq
  cases eq
  simpa [Code.run,halt] using path.run 0

end Yuta.K2.Conv
