import K2.Transport
import K2.Runtime

namespace Yuta.K2.Conv
open K1 Mixed
variable {n m l r : Nat} {ρ : Layout n l} {τ : Layout m r} {p : Plan n} {c : Code l}

-- A property of the retained tree. No reference to the compiler or fuel.
def Ready {n : Nat} : Plan n → Prop
  | .typeOnly => False
  | .var _ => True
  | .bind _ t => Ready t
  | .app f x => Ready f ∧ Ready x

theorem appParts {f x : Plan n} (e : emit ρ (.app f x) = some c) :
    ∃ a, emit ρ f = some a ∧ ∃ b, emit ρ x = some b ∧ c = .app a b := by
  cases h : emit ρ f <;> cases g : emit ρ x <;> simp [emit,h,g] at e ⊢
  exact e.symm

theorem emittedReady (e : emit ρ p = some c) : Ready p := by
  induction p generalizing l with
  | typeOnly => contradiction
  | var => trivial
  | bind b t ih =>
    cases b with
    | false => exact ih (ρ := drop ρ) e
    | true =>
      simp only [emit,Option.map_eq_some_iff] at e
      obtain ⟨_,a,_⟩ := e
      exact ih a
  | app f x a b =>
    have e := appParts e
    obtain ⟨_,h,_,g,_⟩ := e
    exact ⟨a h,b g⟩

theorem Flow.project {Γ : Ctx n} {t : Term n} {d : Demand n} (h : Flow Γ t d p)
    (vis : Visible (modes Γ) d) (ready : Ready p) :
    ∃ c, emit (layout Γ) p = some c := by
  induction h with
  | univ | pi => contradiction
  | @var _ g i =>
    have a : (layout g i).isSome = true := by
      rw [layout_live]
      cases e : live (modes g i) with
      | true => rfl
      | false =>
        have z := vis i e
        simp [basis] at z
    obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp a
    simp [emit,e]
  | @lam _ g b _ _ _ _ _ _ arg _ ih =>
    obtain ⟨c,e⟩ := ih (bodyVisible vis arg) ready
    cases b <;> first | exact ⟨c,e⟩ | exact ⟨.lam c,congrArg (Option.map Code.lam) e⟩
  | @app _ _ _ _ _ b _ _ _ _ _ _ _ _ _ _ _ l r =>
    obtain ⟨vf,vx⟩ := appVisible vis
    unfold applyPlan at *
    split at ready
    · rename_i keep
      obtain ⟨_,a⟩ := l vf ready.1
      obtain ⟨_,z⟩ := r (vx keep) ready.2
      simp [keep,emit,a,z]
    · rename_i drop
      simpa [drop] using l vf ready

def Executable (Γ : Ctx n) (t A : Term n) :=
  ∃ p, Accepted Γ t A p ∧ Ready p

theorem Accepted.projects {Γ : Ctx n} {t A : Term n} (h : Accepted Γ t A p) :
    Ready p ↔ ∃ c, emit (layout Γ) p = some c := by
  obtain ⟨_,f,_,u⟩ := h.use
  exact ⟨f.project (visibleUpper u),fun ⟨_,e⟩ => emittedReady e⟩

theorem compiles_iff {Γ : Ctx n} {t A : Term n}
    (h : check fuel Γ t = some (A,p)) :
    (∃ c, compile fuel Γ t = some c) ↔ Ready p := by
  simp [compile,h,(checkSound h).projects]

theorem emitRename (e : emit ρ p = some c) (a : Ren n m) (b : Ren l r)
    (w : ∀ i j, ρ i = some j → τ (a i) = some (b j)) :
    emit τ (p.rename a) = some (c.rename b) := by
  induction p generalizing m l r with
  | typeOnly => contradiction
  | var i =>
    simp [emit] at e
    obtain ⟨_,h,rfl⟩ := e
    simp [emit,Plan.rename,Code.rename,w _ _ h]
  | app f x left right =>
    have e := appParts e
    obtain ⟨_,h,_,g,rfl⟩ := e
    simp [Plan.rename,emit,left h a b w,right g a b w,Code.rename]
  | bind k t ih =>
    cases k with
    | false =>
      apply ih (ρ := drop ρ) e (up a) b (τ := drop τ)
      intro i j
      cases i using Fin.cases with
      | zero => intro h; contradiction
      | succ i => exact w i j
    | true =>
      simp [emit] at e
      obtain ⟨x,h,rfl⟩ := e
      simp only [Plan.rename,emit,Code.rename]
      suffices emit (keep τ) (t.rename (up a)) = some (Code.rename (up b) x) from by rw [this]; rfl
      apply ih h
      intro i j
      cases i using Fin.cases with
      | zero => simp [keep,up]; rintro rfl; rfl
      | succ i =>
        simp [keep,up]
        rintro k z rfl
        simp [w _ _ z]

-- Indices in the target code count retained binders only.
def Projects (ρ : Layout n l) (τ : Layout m r) (P : Fin n → Plan m)
    (s : Fin l → Code r) := ∀ i j, ρ i = some j → emit τ (P i) = some (s j)

theorem Code.renameId (c : Code n) : c.rename id = c := by
  induction c <;> simp_all [Code.rename,up_id]

theorem emitSub {P : Fin n → Plan m} {s : Fin l → Code r}
    (e : emit ρ p = some c) (w : Projects ρ τ P s) :
    emit τ (p.sub P) = some (c.replace s) := by
  induction p generalizing m l r with
  | typeOnly => contradiction
  | var i =>
    simp [emit] at e
    obtain ⟨_,h,rfl⟩ := e
    exact w _ _ h
  | app f x left right =>
    have e := appParts e
    obtain ⟨_,h,_,g,rfl⟩ := e
    simp [Plan.sub,emit,left h w,right g w,Code.replace]
  | bind k t ih =>
    cases k with
    | false =>
      apply ih (ρ := drop ρ) (τ := drop τ) (P := raisePlan P) e
      intro i j
      cases i using Fin.cases with
      | zero => intro h; contradiction
      | succ i =>
        intro h
        simpa only [Code.renameId,raisePlan,Fin.cases_succ] using emitRename (w i j h) Fin.succ id (τ := drop τ) (fun _ _ a => a)
    | true =>
      simp [emit] at e
      obtain ⟨x,h,rfl⟩ := e
      let u : Fin (_+1) → Code (_+1) := Fin.cases (Code.var (0 : Fin (r+1))) (fun i => (s i).rename Fin.succ)
      have z : Projects (keep ρ) (keep τ) (raisePlan P) u := by
        intro i j
        cases i using Fin.cases with
        | zero =>
          intro a
          change some 0 = some j at a
          cases a; rfl
        | succ i =>
          simp only [keep,Fin.cases_succ,Option.map_eq_some_iff]
          rintro ⟨k,a,rfl⟩
          exact emitRename (w _ _ a) Fin.succ Fin.succ (τ := keep τ)
            (fun i j q => by simp [keep,q])
      simp only [Plan.sub,emit,ih h z]
      rfl

end Yuta.K2.Conv
