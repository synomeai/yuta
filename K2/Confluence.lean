import K2.ConvertCheck

/-! Parallel beta reduction for scoped terms. No termination axiom. -/
namespace Yuta.K2

inductive Par : {n : Nat} → Term n → Term n → Prop where
  | univ : Par (.univ i) (.univ i)
  | var : Par (.var i) (.var i)
  | pi : Par a b → Par t s → Par (.pi k u a t) (.pi k u b s)
  | lam : Par a b → Par t s → Par (.lam k u a t) (.lam k u b s)
  | app : Par f g → Par x y → Par (.app f x) (.app g y)
  | beta : Par t s → Par x y → Par (.app (.lam k u a t) x) (inst s y)

variable {n m : Nat} {a b c x y : Term n} {σ τ : Sub n m}

theorem Par.refl (a : Term n) : Par a a := by induction a <;> constructor <;> assumption

theorem Par.renamed (p : Par a b) (ρ : Ren n m) : Par (ren ρ a) (ren ρ b) := by
  induction p generalizing m with
  | beta _ _ l r => rw [ren_inst]; exact .beta (l _) (r _)
  | _ => simp only [ren]; constructor <;> apply_assumption

theorem parLift (h : ∀ i, Par (σ i) (τ i)) (i : Fin (n+1)) :
    Par (under σ i) (under τ i) := by
  cases i using Fin.cases with
  | zero => exact .var
  | succ i => exact (h i).renamed Fin.succ

theorem Par.subst (p : Par a b) (h : ∀ i, Par (σ i) (τ i)) :
    Par (sub σ a) (sub τ b) := by
  induction p generalizing m with
  | var => exact h _
  | univ => exact .univ
  | pi _ _ l r => exact .pi (l h) (r (parLift h))
  | lam _ _ l r => exact .lam (l h) (r (parLift h))
  | app _ _ l r => exact .app (l h) (r h)
  | beta _ _ l r => rw [sub_inst]; exact .beta (l (parLift h)) (r h)

theorem Par.plug {t s : Term (n+1)} (p : Par t s) (q : Par x y) :
    Par (inst t x) (inst s y) := by
  apply p.subst
  intro i
  cases i using Fin.cases with
  | zero => exact q
  | succ => exact .var

theorem diamond (p : Par a b) (q : Par a c) : ∃ z, Par b z ∧ Par c z := by
  induction p with
  | univ | var => exact ⟨_,q,.refl _⟩
  | pi _ _ l r | lam _ _ l r =>
    cases q
    obtain ⟨_,i,j⟩ := l (by assumption)
    obtain ⟨_,k,m⟩ := r (by assumption)
    exact ⟨_,by constructor <;> first | exact i | exact k,by constructor <;> assumption⟩
  | app lf _ l r =>
    cases q with
    | app f x =>
      obtain ⟨_,i,j⟩ := l f
      obtain ⟨_,k,m⟩ := r x
      exact ⟨_,.app i k,.app j m⟩
    | beta t x =>
      cases lf
      obtain ⟨_,i,j⟩ := l (.lam (.refl _) t)
      obtain ⟨_,k,m⟩ := r x
      cases j with
      | lam _ v =>
        cases i with
        | lam _ o => exact ⟨_,.beta o k,v.plug m⟩
  | beta _ _ l r =>
    cases q with
    | beta t x =>
      obtain ⟨_,i,j⟩ := l t
      obtain ⟨_,k,m⟩ := r x
      exact ⟨_,i.plug k,j.plug m⟩
    | app f x =>
      cases f with
      | lam _ t =>
        obtain ⟨_,i,j⟩ := l t
        obtain ⟨_,k,m⟩ := r x
        exact ⟨_,i.plug k,.beta j m⟩

theorem Step.parallel (s : Step a b) : Par a b := by
  induction s with
  | beta => exact .beta (.refl _) (.refl _)
  | domainPi _ ih => exact .pi ih (.refl _)
  | bodyPi _ ih => exact .pi (.refl _) ih
  | domainLam _ ih => exact .lam ih (.refl _)
  | bodyLam _ ih => exact .lam (.refl _) ih
  | fn _ ih => exact .app ih (.refl _)
  | arg _ ih => exact .app (.refl _) ih

theorem Par.path (p : Par a b) : Path a b := by
  induction p with
  | var | univ => exact .refl
  | pi _ _ l r =>
    exact (l.map (fun a => .pi _ _ a _) Step.domainPi).trans (r.map (.pi _ _ _) Step.bodyPi)
  | lam _ _ l r =>
    exact (l.map (fun a => .lam _ _ a _) Step.domainLam).trans (r.map (.lam _ _ _) Step.bodyLam)
  | app _ _ l r =>
    exact (l.map (fun f => .app f _) Step.fn).trans (r.map (.app _) Step.arg)
  | beta _ _ l r =>
    exact ((l.map (.lam _ _ _) Step.bodyLam).map (fun f => .app f _) Step.fn).trans
      ((r.map (.app _) Step.arg).trans (.step .beta .refl))

theorem strip (p : Path a b) (q : Par a c) : ∃ z, Par b z ∧ Path c z := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl⟩
  | step h _ ih =>
    obtain ⟨_,l,r⟩ := diamond h.parallel q
    obtain ⟨_,s,t⟩ := ih l
    exact ⟨_,s,r.path.trans t⟩

theorem confluence (p : Path a b) (q : Path a c) : Join b c := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl⟩
  | step h _ ih =>
    obtain ⟨_,l,r⟩ := strip q h.parallel
    obtain ⟨_,s,t⟩ := ih r
    exact ⟨_,s,l.path.trans t⟩

theorem Join.symm (p : Join a b) : Join b a := by
  obtain ⟨_,u,v⟩ := p; exact ⟨_,v,u⟩

theorem Join.trans (p : Join a b) (q : Join b c) : Join a c := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,s,t⟩ := q
  obtain ⟨_,i,j⟩ := confluence r s
  exact ⟨_,l.trans i,t.trans j⟩

theorem permits_path (p : Path a b) (h : permits u a = true) : permits u b = true := by
  induction p with
  | refl => exact h
  | step s _ ih => apply ih; cases s <;> cases u <;> first | exact h | contradiction | (rename_i k _ _ _ _ _ _; cases k <;> exact h)

theorem Conv.Allows.move (h : Conv.Allows u a) (e : Join a b) : Conv.Allows u b := by
  obtain ⟨_,l,ok⟩ := h
  obtain ⟨_,p,q⟩ := e
  obtain ⟨_,s,t⟩ := confluence l p
  exact ⟨_,q.trans t,permits_path s ok⟩

theorem Join.refl (a : Term n) : Join a a := ⟨a,.refl,.refl⟩

theorem Join.app (p : Join a b) (q : Join x y) : Join (.app a x) (.app b y) := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,s,t⟩ := q
  exact ⟨_,(l.map (fun f => .app f _) Step.fn).trans (s.map (.app _) Step.arg),
    (r.map (fun f => .app f _) Step.fn).trans (t.map (.app _) Step.arg)⟩

theorem Join.pi {t s : Term (n+1)} (p : Join a b) (q : Join t s) :
    Join (.pi k u a t) (.pi k u b s) := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,v,w⟩ := q
  exact ⟨_,(l.map (fun A => .pi _ _ A _) Step.domainPi).trans (v.map (.pi _ _ _) Step.bodyPi),
    (r.map (fun A => .pi _ _ A _) Step.domainPi).trans (w.map (.pi _ _ _) Step.bodyPi)⟩

theorem Join.lam {t s : Term (n+1)} (p : Join a b) (q : Join t s) :
    Join (.lam k u a t) (.lam k u b s) := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,v,w⟩ := q
  exact ⟨_,(l.map (fun A => .lam _ _ A _) Step.domainLam).trans (v.map (.lam _ _ _) Step.bodyLam),
    (r.map (fun A => .lam _ _ A _) Step.domainLam).trans (w.map (.lam _ _ _) Step.bodyLam)⟩

theorem Join.allows (p : Join a b) : Conv.Allows u a ↔ Conv.Allows u b :=
  ⟨fun h => h.move p,fun h => h.move p.symm⟩

end Yuta.K2
