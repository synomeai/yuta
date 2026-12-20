import K7.Context

/-! Exact typing without conversion or resource permissions.
    Use Checked at the boundary: Has assumes a well-formed context. -/
namespace Yuta.K7
open Mixed

inductive Has : {n : Nat} → Ctx n → Term n → Term n → Prop where
  | univ : Has Γ (.univ i) (.univ (i+1))
  | var (i) : Has Γ (.var i) (lookup Γ i)
  | pi : Has Γ A (.univ i) → Has (.bind Γ b A) B (.univ j) →
      Has Γ (.pi k b A B) (.univ (max i j))
  | lam : Has Γ A (.univ i) → Has (.bind Γ b A) t B → Has Γ (.lam k b A t) (.pi k b A B)
  | app : Has Γ f (.pi k b A B) → Has Γ x A → Has Γ (.app f x) (inst B x)

  | sigma : Has Γ A (.univ i) → Has (.bind Γ b A) B (.univ j) →
      Has Γ (.sigma b c A B) (.univ (max i j))
  | pack : Has Γ (.sigma b c A B) (.univ i) → Has Γ x A → Has Γ y (inst B x) →
      Has Γ (.pack (.sigma b c A B) x y) (.sigma b c A B)
  | split : Has Γ r (.sigma b c A B) →
      Has (.bind Γ .linear (.sigma b c A B)) M (.univ i) →
      Has (.bind (.bind Γ b A) c B) body (expose (.sigma b c A B) M) →
      Has Γ (.split r M body) (inst M r)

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
  | sigma _ _ a c => exact .sigma (a w) (c (w.lifted _ _))
  | pack _ _ _ ty x y =>
    refine .pack (ty w) (x w) ?_
    simpa only [ren_inst] using y w
  | split _ _ _ r motive body =>
    rw [ren_inst]
    refine .split (r w) (motive (w.lifted _ _)) ?_
    simpa only [ren_expose,ren] using body ((w.lifted _ _).lifted _ _)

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
  | sigma _ _ a c => exact .sigma (a w) (c (w.lifted _ _))
  | pack _ _ _ ty x y =>
    refine .pack (ty w) (x w) ?_
    simpa only [sub_inst] using y w
  | split _ _ _ r motive body =>
    rw [sub_inst]
    refine .split (r w) (motive (w.lifted _ _)) ?_
    simpa only [sub_expose,sub] using body ((w.lifted _ _).lifted _ _)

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

theorem plugBoth {y : Term n} {c : Mode} (first : Has Γ x A) (second : Has Γ y (inst B x)) :
    Images (.bind (.bind Γ b A) c B) Γ (both x y) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change Has Γ y (unpack (wk B) x y)
    rwa [both_wk]
  | succ j =>
    change Has Γ (single x j) (unpack (wk (lookup (.bind Γ b A) j)) x y)
    rw [both_wk]; exact plug first j

theorem splitBeta {S y : Term n} {M : Term (n+1)} {r : Term (n+2)}
    (h : Has Γ (.split (.pack S x y) M r) t) : Has Γ (unpack r x y) t := by
  cases h with
  | split pair _ body =>
    cases pair with
    | pack _ a z =>
      have p := body.subst (plugBoth a z)
      rw [← unpack_expose]
      exact p

end Yuta.K7
