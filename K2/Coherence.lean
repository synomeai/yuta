import K2.Confluence
import K2.Flow

namespace Yuta.K2
open Mixed
variable {n m : Nat} {a b c : Term n} {k : Calls} {u : Mode} {t : Term (n+1)}

theorem Path.asJoin (p : Path a b) : Join a b := ⟨_,p,.refl⟩

theorem Path.universe (p : Path (.univ i) a) : a = .univ i := by
  cases p with
  | refl => rfl
  | step s => cases s

theorem Join.toUniverse (p : Join a (.univ i)) : Path a (.univ i) := by
  obtain ⟨_,h,g⟩ := p
  rwa [g.universe] at h

theorem Path.parts (p : Path (.pi k u a t) b) :
    ∃ A B, b = .pi k u A B ∧ Path a A ∧ Path t B := by
  generalize eq : Term.pi k u a t = x at p
  induction p generalizing a t with
  | refl => exact ⟨_,_,eq.symm,.refl,.refl⟩
  | step s _ ih =>
    cases eq
    cases s with
    | domainPi h =>
      obtain ⟨_,_,e,l,r⟩ := ih rfl
      exact ⟨_,_,e,.step h l,r⟩
    | bodyPi h =>
      obtain ⟨_,_,e,l,r⟩ := ih rfl
      exact ⟨_,_,e,l,.step h r⟩

theorem Join.expose (p : Join b (.pi k u a t)) :
    ∃ A B, Path b (.pi k u A B) ∧ Path a A ∧ Path t B := by
  obtain ⟨_,h,g⟩ := p
  obtain ⟨_,_,rfl,l,r⟩ := g.parts
  exact ⟨_,_,h,l,r⟩

theorem Join.components {s : Term (n+1)} (p : Join (.pi k u a t) (.pi j v b s)) :
    Join a b ∧ Join t s := by
  obtain ⟨_,_,h,l,r⟩ := p.expose
  obtain ⟨_,_,e,x,y⟩ := h.parts
  cases e
  exact ⟨⟨_,x,l⟩,⟨_,y,r⟩⟩

theorem Path.universeAux (p : Path a (.univ i)) (q : Path a (.univ j)) : i = j := by
  exact Term.univ.inj ((confluence p q).toUniverse.universe.symm)

namespace Conv
variable {Γ : Ctx n} {Δ : Ctx m} {x A B : Term n} {σ : Sub n m}

theorem Typed.unique (h : Typed Γ x A) (g : Typed Γ x B) : Join A B := by
  induction h with
  | var | univ => cases g; exact .refl _
  | pi _ i _ _ j l r =>
    cases g with
    | pi a i' _ b j' =>
      cases (((l a).trans i'.asJoin).toUniverse.universeAux i)
      cases (((r b).trans j'.asJoin).toUniverse.universeAux j)
      exact .refl _
  | lam _ _ _ _ _ ih =>
    cases g with
    | lam _ _ _ body => exact .pi (.refl _) (ih body)
  | app _ p _ _ ih _ =>
    cases g with
    | app f q _ _ =>
      exact ((p.asJoin.symm.trans ((ih f).trans q.asJoin)).components.2).subst (single _)

theorem Flow.unique {d e : Demand n} {p q : Plan n}
    (h : Flow Γ x d p) (g : Flow Γ x e q) : d = e ∧ p = q := by
  induction h with
  | var | univ | pi => cases g; exact ⟨rfl,rfl⟩
  | lam _ _ _ ih =>
    cases g with
    | lam a _ _ => obtain ⟨rfl,rfl⟩ := ih a; exact ⟨rfl,rfl⟩
  | app f a _ _ l r =>
    cases g with
    | app g b x y =>
      obtain ⟨_,rfl⟩ := (a.asJoin.symm.trans ((f.unique g).trans b.asJoin)).contracts
      obtain ⟨rfl,rfl⟩ := l x
      obtain ⟨rfl,rfl⟩ := r y
      exact ⟨rfl,rfl⟩

theorem PathRename (p : Path a b) (ρ : Ren n m) : Path (ren ρ a) (ren ρ b) := by
  induction p with
  | refl => exact .refl
  | step s _ ih => exact (s.parallel.renamed ρ).path.trans ih

theorem joinRename (p : Join a b) (ρ : Ren n m) : Join (ren ρ a) (ren ρ b) := by
  obtain ⟨_,x,y⟩ := p
  exact ⟨_,PathRename x ρ,PathRename y ρ⟩

theorem Allows.rename (h : Allows u a) (ρ : Ren n m) : Allows u (ren ρ a) := by
  obtain ⟨z,p,e⟩ := h
  refine ⟨_,PathRename p ρ,?_⟩
  cases u <;> cases z <;> first | rfl | exact e | contradiction | (rename_i k _ _ _; cases k <;> exact e)

theorem Allows.subst (h : Allows u a) (σ : Sub n m) : Allows u (sub σ a) := by
  obtain ⟨z,p,e⟩ := h
  refine ⟨_,p.map (sub σ) (fun s => s.subst σ),?_⟩
  cases u <;> cases z <;> first | rfl | exact e | contradiction | (rename_i k _ _ _; cases k <;> exact e)

theorem Typed.rename (h : Typed Γ x A) {ρ : Ren n m} (w : Preserves Γ Δ ρ) :
    Typed Δ (ren ρ x) (ren ρ A) := by
  induction h generalizing m with
  | univ => exact .univ
  | var i => rw [← w.ty]; exact .var _
  | pi _ i a _ j l r => exact .pi (l w) (PathRename i _) (a.rename _) (r (w.lifted _ _)) (PathRename j _)
  | lam _ i a _ l r => exact .lam (l w) (PathRename i _) (a.rename _) (r (w.lifted _ _))
  | app _ p _ e l r => rw [ren_inst]; exact .app (l w) (PathRename p ρ) (r w) (joinRename e ρ)

def Images (Γ : Ctx n) (Δ : Ctx m) (σ : Sub n m) :=
  ∀ i, ∃ T, Typed Δ (σ i) T ∧ Join T (sub σ (lookup Γ i))

theorem Images.lifted (h : Images Γ Δ σ) (b : Mode) (A : Term n) :
    Images (.bind Γ b A) (.bind Δ b (sub σ A)) (under σ) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change ∃ T, Typed _ (.var 0) T ∧ Join T (sub (under σ) (wk A))
    rw [sub_wk]; exact ⟨_,.var _,.refl _⟩
  | succ i =>
    obtain ⟨_,t,e⟩ := h i
    change ∃ T, Typed _ (wk (σ i)) T ∧ Join T (sub (under σ) (wk (lookup Γ i)))
    rw [sub_wk]; exact ⟨_,t.rename (weaken _ _ _),joinRename e _⟩

theorem Typed.subst (h : Typed Γ x A) (w : Images Γ Δ σ) :
    ∃ T, Typed Δ (sub σ x) T ∧ Join T (sub σ A) := by
  induction h generalizing m with
  | univ => exact ⟨_,.univ,.refl _⟩
  | var i => exact w i
  | pi _ i a _ j l r =>
    obtain ⟨_,d,e⟩ := l w
    obtain ⟨_,f,g⟩ := r (w.lifted _ _)
    exact ⟨_,.pi d (e.trans (i.asJoin.subst σ)).toUniverse (a.subst σ) f
      (g.trans (j.asJoin.subst (under σ))).toUniverse,.refl _⟩
  | lam _ i a _ l r =>
    obtain ⟨_,d,e⟩ := l w
    obtain ⟨_,f,g⟩ := r (w.lifted _ _)
    exact ⟨_,.lam d (e.trans (i.asJoin.subst σ)).toUniverse (a.subst σ) f,.pi (.refl _) g⟩
  | app _ p _ j l r =>
    obtain ⟨_,d,e⟩ := l w
    obtain ⟨_,f,g⟩ := r w
    obtain ⟨_,_,q,s,t⟩ := (e.trans (p.asJoin.subst σ)).expose
    rw [sub_inst]
    exact ⟨_,.app d q f ((g.trans (j.subst σ)).trans s.asJoin),t.asJoin.symm.subst (single _)⟩

end Conv
end Yuta.K2
