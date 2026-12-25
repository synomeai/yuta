import YutaCore.Typing

/-! Subject reduction for the type layer, including reductions under binders.
Neither resource admissibility nor preservation of emitted code is claimed. -/
namespace YutaCore
open YutaUsage
variable {n m : Nat} {Γ Δ : Ctx n} {t u A B : Term n}

theorem Maps.identity (Γ : Ctx n) : Maps Γ Γ Term.var := by
  intro i
  rw [sub_id]
  exact ⟨_,.var _,Path.refl.join⟩

theorem Maps.extendId (w : Maps Γ Δ Term.var) (b : Mode) (p : Path A B) :
    Maps (.bind Γ b A) (.bind Δ b B) Term.var := by
  have e : Path (sub Term.var A) B := by rwa [sub_id]
  simpa only [under_var] using w.lift b e

theorem AtType.convert (a : AtType Γ t A) (e : Join A B) : AtType Γ t B := by
  obtain ⟨_,h,q⟩ := a
  exact ⟨_,h,q.trans e⟩

theorem AtType.substitute {Ξ : Ctx m} {σ : Sub n m} (a : AtType Γ t A)
    (w : Maps Γ Ξ σ) : AtType Ξ (sub σ t) (sub σ A) := by
  obtain ⟨_,h,q⟩ := a
  exact (h.substitute w).convert (q.replace σ)

theorem AtType.transport (a : AtType Γ t A) (w : Maps Γ Δ Term.var) :
    AtType Δ t A := by simpa only [sub_id] using a.substitute w

theorem Path.instantiate {M N : Term (n+1)} (p : Path M N) (q : Path t u) :
    Path (inst M t) (inst N u) :=
  (p.subst (single t)).trans (q.slot Term.var N)

theorem Path.exposed {M N : Term (n+1)} (p : Path M N) (q : Path A B) :
    Path (expose A M) (expose B N) := by
  unfold expose
  apply Path.trans (p.subst _)
  exact Path.slot (.pack ((q.rename Fin.succ).rename Fin.succ) .refl .refl) _ _

theorem Typed.preserve (p : Path t u) (h : Typed Γ t A) : AtType Γ u A := by
  induction p with
  | refl => exact ⟨_,h,Path.refl.join⟩
  | trans _ _ l r =>
    obtain ⟨_,a,e⟩ := l h
    exact (r a).convert e
  | beta => exact h.beta
  | openPair => exact h.openPair
  | pi p _ l r =>
    cases h with
    | pi a i b j =>
      obtain ⟨_,x,u⟩ := l a
      obtain ⟨_,y,v⟩ := (r b).transport ((Maps.identity _).extendId _ p)
      exact ⟨_,.pi x (u.universe i) y (v.universe j),Path.refl.join⟩
  | sigma p _ l r =>
    cases h with
    | sigma a i b j =>
      obtain ⟨_,x,u⟩ := l a
      obtain ⟨_,y,v⟩ := (r b).transport ((Maps.identity _).extendId _ p)
      exact ⟨_,.sigma x (u.universe i) y (v.universe j),Path.refl.join⟩
  | lam p _ l r =>
    cases h with
    | lam a i b =>
      obtain ⟨_,x,u⟩ := l a
      obtain ⟨_,y,_,v,w⟩ := (r b).transport ((Maps.identity _).extendId _ p)
      exact ⟨_,.lam x (u.universe i) y,_,.pi .refl v,.pi p w⟩
  | app _ q l r =>
    cases h with
    | app f head x eq =>
      obtain ⟨_,a,e⟩ := l f
      obtain ⟨_,b,d⟩ := r x
      obtain ⟨_,z,g⟩ := e.trans head.join
      obtain ⟨_,_,rfl,i,j⟩ := piHead g
      exact ⟨_,.app a z b ((d.trans eq).trans i.join),(j.instantiate q).join.flip⟩
  | pack p q _ l r s =>
    cases h with
    | pack a i head x eq y ey =>
      obtain ⟨_,b,d⟩ := l a
      obtain ⟨_,x',e⟩ := r x
      obtain ⟨_,y',v⟩ := s y
      obtain ⟨_,z,g⟩ := confluence p head
      obtain ⟨_,_,rfl,j,k⟩ := sigmaHead g
      exact ⟨_,.pack b (d.universe i) z x' ((e.trans eq).trans j.join)
        y' ((v.trans ey).trans (k.instantiate q).join),p.join.flip⟩
  | split p q _ l r s =>
    cases h with
    | split a head b i c eq =>
      obtain ⟨_,a',e⟩ := l a
      obtain ⟨_,z,g⟩ := e.trans head.join
      obtain ⟨_,_,rfl,j,k⟩ := sigmaHead g
      obtain ⟨_,b',u⟩ := (r b).transport ((Maps.identity _).extendId _ g)
      obtain ⟨_,c',v⟩ := (s c).transport (((Maps.identity _).extendId _ j).extendId _ k)
      exact ⟨_,.split a' z b' (u.universe i) c' ((v.trans eq).trans (q.exposed g).join),
        (q.instantiate p).join.flip⟩

end YutaCore
