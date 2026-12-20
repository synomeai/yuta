import K2.Projection

namespace Yuta.K2.Conv
open Mixed K1
variable {n m : Nat} {Γ : Ctx n} {Δ : Ctx m} {t A B x : Term n}
  {d e : Demand n} {p q : Plan n} {σ : Sub n m} {M : Mat D m n} {P : Fin n → Plan m}

structure Summary (Γ : Ctx n) (t A : Term n) (d : Demand n) (p : Plan n) : Prop where
  context : Context Γ
  typed : Typed Γ t A
  flow : Flow Γ t d p
  ok : OK (modes Γ) d

theorem summary_iff : Accepted Γ t A p ↔ ∃ d, Summary Γ t A d p := by
  constructor
  · rintro ⟨g,h,d,f,o⟩; exact ⟨d,g,h,f,o⟩
  · rintro ⟨d,g,h,f,o⟩; exact ⟨g,h,d,f,o⟩

theorem Summary.unique (h : Summary Γ t A d p) (g : Summary Γ t B e q) :
    Join A B ∧ d = e ∧ p = q := ⟨h.typed.unique g.typed,h.flow.unique g.flow⟩

theorem Summary.subst (h : Summary Γ t A d p) (ctx : Context Δ)
    (w : Transport Γ Δ σ M P) (fit : OK (modes Δ) (act M d)) :
    ∃ U, Join U (sub σ A) ∧ Summary Δ (sub σ t) U (act M d) (p.sub P) := by
  obtain ⟨_,ty,j⟩ := h.typed.subst w.types
  exact ⟨_,j,ctx,ty,h.flow.subst w,fit⟩

theorem Summary.projectSub (h : Summary Γ t A d p) (ctx : Context Δ)
    (w : Transport Γ Δ σ M P) (budget : Maps (modes Γ) (modes Δ) M)
    {c : Code (width Γ)} {s : Fin (width Γ) → Code (width Δ)}
    (src : emit (layout Γ) p = some c) (imgs : Projects (layout Γ) (layout Δ) P s) :
    ∃ U, Join U (sub σ A) ∧ Summary Δ (sub σ t) U (act M d) (p.sub P) ∧
      emit (layout Δ) (p.sub P) = some (c.replace s) := by
  obtain ⟨_,j,g⟩ := h.subst ctx w (budget _ h.ok)
  exact ⟨_,j,g,emitSub src imgs⟩

variable {k : Calls} {b : Mode} {body : Term (n+1)}

theorem plugImages (arg : Typed Γ x B) (eq : Join B A) :
    Images (.bind Γ b A) Γ (single x) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change ∃ T, Typed Γ x T ∧ Join T (inst (wk A) x)
    rw [inst_wk]; exact ⟨_,arg,eq⟩
  | succ j =>
    change ∃ T, Typed Γ (.var j) T ∧ Join T (inst (wk (lookup Γ j)) x)
    rw [inst_wk]; exact ⟨_,.var _,.refl _⟩

theorem Typed.beta (h : Typed Γ (.app (.lam k b A body) x) B) :
    ∃ U, Typed Γ (inst body x) U ∧ Join U B := by
  cases h with
  | app f path arg eq =>
    cases f with
    | lam _ _ _ term =>
      have parts := path.asJoin.components
      have w := plugImages (b := b) arg (eq.trans parts.1.symm)
      obtain ⟨_,ty,j⟩ := term.subst w
      exact ⟨_,ty,j.trans (parts.2.subst (single x))⟩

def plugMatrix (v : Demand n) : Mat D n (n+1) := fun i => Fin.cases (v i) (eye i)

theorem plugAct (u : Demand (n+1)) (v : Demand n) :
    act (plugMatrix v) u = fun i => u i.succ + u 0 * v i := by
  funext i
  change total (fun j => Fin.cases (v i) (eye i) j * u j) = _
  rw [total]
  simp only [Fin.cases_zero,Fin.cases_succ]
  rw [Rig.ac,Rig.mc (v i)]
  exact congrArg (· + u 0 * v i) (congrFun (identity (outer u)) i)

theorem plugTransport (ty : Images (.bind Γ b A) Γ (single x)) (f : Flow Γ x d p)
    (dup : (hi b).get 0 = .many → Dup (modes Γ) d) :
    Transport (.bind Γ b A) Γ (single x) (plugMatrix d) (Fin.cases p Plan.var) := by
  refine ⟨ty,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact f
    | succ j => exact .var _
  · intro j many i
    cases j using Fin.cases with
    | zero => exact dup many i
    | succ j =>
      by_cases e : i = j
      · subst i; exact .inl many
      · right; simp [plugMatrix,eye,basis,e]; rfl

theorem Code.replaceId (c : Code n) : c.replace Code.var = c := by
  induction c with
  | var => rfl
  | app _ _ f x => simp [Code.replace,f,x]
  | @lam n t ih =>
    have e : (Fin.cases (Code.var (0 : Fin (n+1))) (fun i => (Code.var i).rename Fin.succ)
        : Fin (n+1) → Code (n+1)) = Code.var := by
      funext i; cases i using Fin.cases <;> rfl
    simp only [Code.replace,e,ih]

def Simulates (b : Mode) (p q : Plan n) :=
  ∀ {l} (ρ : Layout n l) c, emit ρ p = some c →
    ∃ z, emit ρ q = some z ∧ (if live b then c.step = some z else c = z)

theorem projectBeta (b : Mode) (f : Plan (n+1)) (x : Plan n) :
    Simulates b (applyPlan b (.bind (live b) f) x) (f.sub (Fin.cases x Plan.var)) := by
  intro l ρ c h
  unfold applyPlan at h
  cases k : live b with
  | false =>
    simp only [k,Bool.false_eq_true,ite_false,emit] at h ⊢
    have w : Projects (drop ρ) ρ (Fin.cases x Plan.var) Code.var := by
      intro i j
      cases i using Fin.cases with
      | zero => intro e; contradiction
      | succ i =>
        change ρ i = some j → emit ρ (.var i) = _
        intro e; simp [emit,e]
    exact ⟨c,by simpa only [Code.replaceId] using emitSub h w,rfl⟩
  | true =>
    simp only [k,ite_true] at h ⊢
    obtain ⟨_,a,y,g,rfl⟩ := appParts h
    simp [emit] at a
    obtain ⟨_,e,rfl⟩ := a
    have w : Projects (keep ρ) ρ (Fin.cases x Plan.var) (Fin.cases y Code.var) := by
      intro i j
      cases i using Fin.cases with
      | zero =>
        intro z
        change some 0 = some j at z
        cases z; exact g
      | succ i =>
        simp only [keep,Fin.cases_succ,Option.map_eq_some_iff]
        rintro ⟨_,z,rfl⟩
        simp [emit,z]
    exact ⟨_,emitSub e w,rfl⟩

theorem Flow.betaFrame {frame : Demand n} (h : Flow Γ (.app (.lam k b A body) x) d p)
    (typed : Typed Γ (.app (.lam k b A body) x) B) (ok : OK (modes Γ) (fun i => frame i + d i)) :
    ∃ e q, Flow Γ (inst body x) e q ∧ OK (modes Γ) (fun i => frame i + e i) ∧ Below e d ∧ Simulates b p q := by
  cases typed with
  | app f path arg eq =>
    cases h with
    | app g path' fn fx =>
      have same := (path'.asJoin.symm.trans ((g.unique f).trans path.asJoin)).contracts
      cases f with
      | lam _ _ _ _ =>
        obtain ⟨_,rfl⟩ := path.asJoin.contracts
        obtain ⟨_,rfl⟩ := same
        have w := fun b => plugImages (b := b) arg (eq.trans path.asJoin.components.1.symm)
        cases fn with
        | @lam _ _ _ _ _ v _ _ term range _ =>
          simp only [combine,← Rig.aa] at ok
          have framed : OK (modes Γ) (combine _ (fun i => frame i + outer v i) _) := ok
          have result := term.subst (plugTransport (w _) fx (fun h => argumentDup h (consumptionUpper framed.2)))
          rw [plugAct] at result
          refine ⟨_,_,result,by simpa only [Rig.aa,outer] using combine_safe framed range,?_,projectBeta _ _ _⟩
          intro i c
          exact addMono _ _ _ _ (Nat.le_refl _) (mulMono _ _ _ _ (range c).2 (Nat.le_refl _))

theorem Flow.beta (h : Flow Γ (.app (.lam k b A body) x) d p)
    (typed : Typed Γ (.app (.lam k b A body) x) B) (ok : OK (modes Γ) d) :
    ∃ e q, Flow Γ (inst body x) e q ∧ OK (modes Γ) e ∧ Below e d ∧ Simulates b p q := by
  simpa only [Rig.za] using h.betaFrame (frame := fun _ => 0) typed
    (by simpa only [Rig.za] using ok)

theorem Summary.beta (h : Summary Γ (.app (.lam k b A body) x) B d p) :
    ∃ U e q, Join U B ∧ Summary Γ (inst body x) U e q ∧ Below e d ∧ Simulates b p q ∧
      ∀ i, modes Γ i = .linear ∨ modes Γ i = .erased → e i = d i := by
  obtain ⟨_,ty,j⟩ := h.typed.beta
  obtain ⟨_,_,f,o,l,sim⟩ := h.flow.beta h.typed h.ok
  refine ⟨_,_,_,j,⟨h.context,ty,f,o⟩,l,sim,?_⟩
  intro i lin
  exact (Within.exact (fun c => ⟨o.1 i c,o.2 i c⟩) lin).trans
    (Within.exact (fun c => ⟨h.ok.1 i c,h.ok.2 i c⟩) lin).symm

end Yuta.K2.Conv

namespace Yuta.K2.Conv
open Mixed K1
variable {n m : Nat} {Γ : Ctx n} {t A : Term n}

theorem Executable.beta {k : Calls} {b : Mode} {body : Term (n+1)} {x : Term n}
    (h : Executable Γ (.app (.lam k b A body) x) t) :
    ∃ U, Join U t ∧ Executable Γ (inst body x) U := by
  obtain ⟨p,a,r⟩ := h
  obtain ⟨_,s⟩ := summary_iff.mp a
  obtain ⟨_,_,_,j,g,_,sim,_⟩ := s.beta
  obtain ⟨_,e⟩ := a.projects.mp r
  obtain ⟨_,z,_⟩ := sim _ _ e
  exact ⟨_,j,_,summary_iff.mpr ⟨_,g⟩,emittedReady z⟩

theorem safeOfMaps {G : Env n} {H : Env m} {M : Mat D m n}
    (fit : Maps G H M) : Safe G H M := by
  intro j many i
  have bound : Below (fun k => hi (G j) * basis j k) (hi ∘ G) := by
    intro k c
    by_cases eq : k = j
    · subst k; simp [basis,Rig.mc _ (1 : D),Rig.om]
    · simp [basis,eq,Rig.mc _ (0 : D),Rig.zm]; exact Nat.zero_le _
  have upper := (monotone M bound).trans (((endpoints M).mp fit).2)
  rw [act_scale,act_basis] at upper
  have a : rank ((hi (G j)).get 0 * (M i j).get 0) ≤ rank ((hi (H i)).get 0) := upper i 0
  rw [many] at a
  change (hi (H i)).get 0 = .many ∨ (M i j).get 0 = 0
  generalize (hi (H i)).get 0 = y at *
  generalize (M i j).get 0 = z at *
  cases y <;> cases z <;> first | decide | contradiction

end Yuta.K2.Conv
