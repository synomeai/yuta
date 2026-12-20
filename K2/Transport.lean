import K2.Coherence

namespace Yuta.K2.Conv
open Mixed K1
variable {n m : Nat} {G : Env n} {H : Env m} {M : Mat D m n}
  {Γ : Ctx n} {Δ : Ctx m} {t : Term n} {d : Demand n} {p : Plan n}

def Plan.rename {n m : Nat} (ρ : Ren n m) : Plan n → Plan m
  | .var i => .var (ρ i)
  | .typeOnly => .typeOnly
  | .app f x => .app (f.rename ρ) (x.rename ρ)
  | .bind b x => .bind b (x.rename (up ρ))

def raisePlan (P : Fin n → Plan m) : Fin (n+1) → Plan (m+1) :=
  Fin.cases (.var 0) (fun i => (P i).rename Fin.succ)

def Plan.sub {n m : Nat} (P : Fin n → Plan m) : Plan n → Plan m
  | .var i => P i
  | .typeOnly => .typeOnly
  | .app f x => .app (f.sub P) (x.sub P)
  | .bind b x => .bind b (x.sub (raisePlan P))

-- Local condition for capture, independent of the whole term's lower bounds.
def Safe (G : Env n) (H : Env m) (M : Mat D m n) :=
  ∀ j, (hi (G j)).get 0 = .many → Dup H (fun i => M i j)

theorem Safe.push (s : Safe G H M) (h : Dup G d) : Dup H (act M d) := by
  intro i
  by_cases e : (hi (H i)).get 0 = .many
  · exact .inl e
  right
  rw [show (act M d i).get 0 = _ from congrFun (channel M d 0) i]
  unfold act
  refine Eq.trans (congrArg total ?_) (totalZero (R := Q) n)
  funext j
  change (M i j).get 0 * (d j).get 0 = 0
  rcases h j with top|z
  · rw [show (M i j).get 0 = 0 from (s j top i).resolve_left e,Rig.zm]
  · rw [z,Rig.mc,Rig.zm]

theorem Safe.lifted (s : Safe G H M) (b : Mode) :
    Safe (extendEnv b G) (extendEnv b H) (lift M) := by
  intro j many i
  cases j using Fin.cases with
  | zero =>
    cases i using Fin.cases with
    | zero => exact .inl many
    | succ i => right; simp [lift]; rfl
  | succ j =>
    cases i using Fin.cases with
    | zero => exact .inr rfl
    | succ i => exact s j many i

theorem tailAct (M : Mat D m n) (v : Demand (n+1)) :
    outer (act (lift M) v) = act M (outer v) := by
  funext i
  change total (fun j => Fin.cases (0 : D) (M i) j * v j) = _
  rw [total]
  simp only [Fin.cases_zero,Fin.cases_succ,Rig.zm,Rig.za]
  rfl

theorem zeroAct (M : Mat D m n) : act M (fun _ => 0) = fun _ => 0 := by
  funext i
  simp only [act,Rig.mc _ (0 : D),Rig.zm,totalZero]

theorem combineAct (M : Mat D m n) (b : Mode) (u v : Demand n) :
    act M (combine b u v) = combine b (act M u) (act M v) := by
  unfold combine
  rw [act_add,act_scale]

theorem Flow.rename (h : Flow Γ t d p) {ρ : Ren n m} (w : Preserves Γ Δ ρ) :
    Flow Δ (ren ρ t) (act (matrix ρ) d) (p.rename ρ) := by
  induction h generalizing m with
  | univ => rw [zeroAct]; exact .univ
  | pi => rw [zeroAct]; exact .pi
  | var => rw [act_basis]; exact .var _
  | @lam _ g b a _ v _ _ _ arg cap ih =>
    have body := ih (w.lifted b a)
    rw [matrix_up] at body
    rw [← tailAct]
    refine .lam body (by rw [show act (lift (matrix ρ)) v 0 = v 0 from select v 0]; exact arg) ?_
    rw [tailAct]
    intro k
    refine Safe.push ?_ (cap k)
    intro j many i
    by_cases e : i = ρ j
    · subst i; left; rwa [w.mode]
    · right; simp [matrix,basis,e]; rfl
  | @app _ _ _ _ _ b _ _ _ _ _ _ _ f q _ _ l r =>
    rw [combineAct]
    have h := Flow.app (f.rename w) (PathRename q ρ) (l w) (r w)
    simpa only [applyPlan,apply_ite (Plan.rename ρ),Plan.rename,ren] using h

structure Transport (Γ : Ctx n) (Δ : Ctx m) (σ : Sub n m)
    (M : Mat D m n) (P : Fin n → Plan m) : Prop where
  types : Images Γ Δ σ
  flows : ∀ j, Flow Δ (σ j) (fun i => M i j) (P j)
  safe : Safe (modes Γ) (modes Δ) M

variable {σ : Sub n m} {P : Fin n → Plan m}

theorem Transport.lifted (w : Transport Γ Δ σ M P) (b : Mode) (A : Term n) :
    Transport (.bind Γ b A) (.bind Δ b (sub σ A)) (under σ) (lift M) (raisePlan P) := by
  refine ⟨w.types.lifted b A,?_,w.safe.lifted b⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    have e : (fun i => lift M i 0) = basis 0 := by
      funext i; cases i using Fin.cases <;> simp [lift,basis,Fin.succ_ne_zero]
    rw [e]; exact .var _
  | succ j =>
    have e : (fun i => lift M i j.succ) = act (matrix Fin.succ) (fun i => M i j) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [act,matrix,lift,basis,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),Rig.zm,totalZero]
      | succ i =>
        change M i j = _
        simpa [act,matrix,basis,eq_comm] using (select (fun k => M k j) i).symm
    rw [e]; exact (w.flows j).rename (weaken _ _ _)

theorem Flow.subst (h : Flow Γ t d p) (w : Transport Γ Δ σ M P) :
    Flow Δ (sub σ t) (act M d) (p.sub P) := by
  induction h generalizing m with
  | univ => rw [zeroAct]; exact .univ
  | pi => rw [zeroAct]; exact .pi
  | var i => rw [act_basis]; exact w.flows i
  | @lam _ g b a _ v _ _ _ arg cap ih =>
    rw [← tailAct]
    refine .lam (ih (w.lifted b a)) (by rw [show act (lift M) v 0 = v 0 from select v 0]; exact arg) ?_
    rw [tailAct]
    exact fun k => w.safe.push (cap k)
  | app f q _ _ l r =>
    obtain ⟨_,ty,e⟩ := f.subst w.types
    obtain ⟨_,_,path,_,_⟩ := (e.trans (q.asJoin.subst σ)).expose
    rw [combineAct]
    have h := Flow.app ty path (l w) (r w)
    simpa only [applyPlan,apply_ite (Plan.sub P),Plan.sub,sub] using h

end Yuta.K2.Conv
