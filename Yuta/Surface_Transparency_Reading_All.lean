import Yuta.Surface_Transparency_Reading_Branches

namespace Surface.Reread.Reduce
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Declared)
variable {D : Language} {hs : Hints}
  (decl : Declared D.sig) (full : D.sig.holes = [])
include decl full

theorem allBindings {p u pat ty x b} (first : Broad D hs x) (body : Broad D hs b) :
    Broad D hs (.bind p u pat ty x b) := by
  intro v θ L scope n c d want t a H w q
  obtain _|n := n
  · cases q
  have rest : ∀ {t₁ a₁ e}, Here D.sig D.marks L θ v e → Is D.sig (One θ) L t₁ a₁ →
      Annotation D [] (inputs θ v.vars) ty (θ.act a₁) →
      Reads D [] (inputs θ v.vars) x (θ.act t₁) (θ.act a₁) → (do
        let some vars ← bindPat hs n pat t₁ a₁ | Reread.wrong pat.pos "the pattern does not fit"
        Reread.within vars (term hs n b want) : R (Expr × Expr)) v e = .ok ((t,a),d) →
      Reads D [] (inputs θ v.vars) (.bind p u pat ty x b) (θ.act t) (θ.act a) := by
    intro t₁ a₁ e H₁ j ann J q
    obtain ⟨r,e₂,p₂,q₂⟩ := runBind.mp q
    have H₂ := H₁.on ((keep hs n).bindPat _ _ _ _ _ _ _ p₂)
    cases r with
    | none => cases q₂
    | some vars =>
      have vs := Here.pattern decl full H₁ j p₂
      have step := body (v := {v with vars := vars ++ v.vars}) (θ := θ) (L := L)
        scope (H₂.within vs) w q₂
      refine .bind ann J ((extractPatterns decl full n).one H₁ j p₂) ?_
      simpa only [Judgement.inputs,List.map_append] using step
  unfold Reread.term at q
  dsimp only at q
  cases ty with
  | some ty =>
    dsimp only at q
    obtain ⟨a₂,e₂,p₂,q₂⟩ := runBind.mp q
    obtain ⟨t₂,e₃,p₃,q₃⟩ := runBind.mp q₂
    have k := TypeIs.at ((reads decl full hs n).type _ H.made) H p₂
    have H₂ := H.on ((keep hs n).type _ _ _ _ _ p₂)
    exact rest (H₂.on ((keep hs n).check _ _ _ _ _ _ p₃)) (typedCheck decl full H₂ k p₃)
      (.checked H p₂ (k.mean θ rfl)) (extractCheck decl full (first scope) H₂ k p₃) q₃
  | none =>
    dsimp only at q
    obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁⟩ := runBind.mp q
    exact rest (H.on ((keep hs n).term _ _ _ _ _ _ p₁)) (typedTerm decl full H .none p₁)
      .none (first scope H .none p₁) q₁

/-- Structural induction on the actual syntax. Only a successful term
reading is required. No execution, fragment or comparison certificate. -/
theorem allTerms (e : Syn) : Broad D hs e := by
  refine Syn.rec (motive_1 := Broad D hs)
    (motive_2 := fun a => ∀ x, a.ty = some x → Broad D hs x)
    (motive_3 := fun xs => ∀ e ∈ xs, Broad D hs e)
    (motive_4 := fun _ => True)
    (motive_5 := fun arms => ∀ a ∈ arms, Broad D hs a.2)
    (motive_6 := fun ty => ∀ x, ty = some x → Broad D hs x)
    (motive_7 := fun a => Broad D hs a.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e
  · intro t v θ L scope n c d want t a H w q; cases n <;> cases q
  · intro p x ts _; exact allNames decl full
  · intro p f xs head args v θ L scope
    by_cases h : ∃ q x ts, f = .name q x ts
    · obtain ⟨q,x,ts,rfl⟩ := h; exact allNamedCalls decl full args scope
    · exact extractOther decl full (fun q x ts r => h ⟨q,x,ts,r⟩) (head scope) (fun e i => args e i scope)
  · intro p x y _ _ v θ L scope n c d want t a H w q; cases n <;> cases q
  · intro p once ps out _ _ v θ L scope n c d want t a H w q; cases n <;> cases q
  · intro p a b first second v θ L scope
    cases ax : a.ty with
    | some x => exact extractTuple decl full ax (first _ ax scope) (second scope)
    | none =>
      intro n c d want t a H w q
      cases n with
      | zero => cases q
      | succ n => unfold term at q; dsimp only at q; rw [ax] at q; cases q
  · intro p ps body _ child v θ L scope n c d want t a H w q
    refine extractLambda decl full ?_ H w q
    intro vars η K ext _
    exact child (v := {v with vars}) (scope.on H ext)
  · intro p x eq arms first rest; exact allCases decl full first rest
  · intro p u pat ty x b _ first rest; exact allBindings decl full first rest
  · intro p back e b first rest v θ L scope
    exact extractRewrite decl full (first scope) (rest scope)
  · intro p x v θ L scope n c d want t a H w q; cases n <;> cases q
  · intro p usage name ty ih; exact ih
  · simp
  · intro x xs h k y i; rcases List.mem_cons.mp i with rfl | i; exact h; exact k y i
  · trivial
  · intros; trivial
  · simp
  · intro x xs h k y i; rcases List.mem_cons.mp i with rfl | i; exact h; exact k y i
  · simp
  · intro y h x e; cases e; exact h
  · intro p e h; exact h

#print axioms allTerms
end Surface.Reread.Reduce
