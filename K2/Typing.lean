import K2.Reduction

/-! K2b. Exact typing without conversion or resource permissions.
    Use Checked at the boundary: Has assumes a well-formed context. -/
namespace Yuta.K2
open Mixed

inductive Has : {n : Nat} → Ctx n → Term n → Term n → Prop where
  | univ : Has Γ (.univ i) (.univ (i+1))
  | var (i) : Has Γ (.var i) (lookup Γ i)
  | pi : Has Γ A (.univ i) → Has (.bind Γ b A) B (.univ j) →
      Has Γ (.pi k b A B) (.univ (max i j))
  | lam : Has Γ A (.univ i) → Has (.bind Γ b A) t B → Has Γ (.lam k b A t) (.pi k b A B)
  | app : Has Γ f (.pi k b A B) → Has Γ x A → Has Γ (.app f x) (inst B x)

inductive WF : {n : Nat} → Ctx n → Prop where
  | nil : WF .nil
  | bind : WF Γ → Has Γ A (.univ i) → WF (.bind Γ b A)

variable {n m p : Nat} {Γ : Ctx n} {Δ : Ctx m} {Θ : Ctx p}
  {A t x : Term n} {b : Mode} {k : Calls} {B body : Term (n+1)} {σ : Sub n m}

def Checked (Γ : Ctx n) (t A : Term n) := WF Γ ∧ Has Γ t A

theorem ren_inst (ρ : Ren n m) (t : Term (n+1)) (a : Term n) :
    ren ρ (inst t a) = inst (ren (up ρ) t) (ren ρ a) := by
  unfold inst; rw [ren_sub,sub_ren]
  apply congrArg (fun f => sub f t)
  funext i; cases i using Fin.cases <;> rfl

theorem Has.rename (h : Has Γ t A) {ρ : Ren n m} (w : Preserves Γ Δ ρ) :
    Has Δ (ren ρ t) (ren ρ A) := by
  induction h generalizing m with
  | univ => exact .univ
  | var i => rw [← w.ty]; exact .var _
  | pi _ _ a c => exact .pi (a w) (c (w.lifted _ _))
  | lam _ _ a c => exact .lam (a w) (c (w.lifted _ _))
  | app _ _ f a => rw [ren_inst]; exact .app (f w) (a w)

def Images (Γ : Ctx n) (Δ : Ctx m) (σ : Sub n m) :=
  ∀ i, Has Δ (σ i) (sub σ (lookup Γ i))

theorem Images.lifted (h : Images Γ Δ σ) (b : Mode) (A : Term n) :
    Images (.bind Γ b A) (.bind Δ b (sub σ A)) (under σ) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change Has _ (.var 0) (sub (under σ) (wk A))
    rw [sub_wk]; exact .var _
  | succ i =>
    change Has _ (wk (σ i)) (sub (under σ) (wk (lookup Γ i)))
    rw [sub_wk]; exact (h i).rename (weaken _ _ _)

theorem Has.subst (h : Has Γ t A) (w : Images Γ Δ σ) :
    Has Δ (sub σ t) (sub σ A) := by
  induction h generalizing m with
  | univ => exact .univ
  | var i => exact w i
  | pi _ _ a c => exact .pi (a w) (c (w.lifted _ _))
  | lam _ _ a c => exact .lam (a w) (c (w.lifted _ _))
  | app _ _ f a => rw [sub_inst]; exact .app (f w) (a w)

theorem Images.comp {τ : Sub m p} (s : Images Γ Δ σ) (r : Images Δ Θ τ) :
    Images Γ Θ (sub τ ∘ σ) := by
  intro i; rw [← sub_sub]; exact (s i).subst r

theorem plug (h : Has Γ x A) : Images (.bind Γ b A) Γ (single x) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change Has Γ x (inst (wk A) x)
    rwa [inst_wk]
  | succ i =>
    change Has Γ (.var i) (inst (wk (lookup Γ i)) x)
    rw [inst_wk]; exact .var _

theorem beta (h : Has Γ (.app (.lam k b A body) x) t) : Has Γ (inst body x) t := by
  cases h with
  | app f a =>
    cases f with
    | lam _ h => exact h.subst (plug a)

theorem WF.slot (w : WF Γ) (i : Fin n) : ∃ l, Has Γ (lookup Γ i) (.univ l) := by
  induction w with
  | nil => exact Fin.elim0 i
  | bind _ a ih =>
    cases i using Fin.cases with
    | zero => exact ⟨_,a.rename (weaken _ _ _)⟩
    | succ i =>
      obtain ⟨l,h⟩ := ih i
      exact ⟨l,h.rename (weaken _ _ _)⟩

-- In particular, lambda formation need not ask for an extra codomain proof.
theorem regular (w : WF Γ) (h : Has Γ t A) : ∃ l, Has Γ A (.univ l) := by
  induction h with
  | univ => exact ⟨_,.univ⟩
  | var i => exact w.slot i
  | pi => exact ⟨_,.univ⟩
  | lam a _ _ ih =>
    obtain ⟨_,c⟩ := ih (.bind w a)
    exact ⟨_,.pi a c⟩
  | app _ a ih _ =>
    obtain ⟨_,f⟩ := ih w
    cases f with
    | pi _ c => exact ⟨_,c.subst (plug a)⟩

end Yuta.K2
