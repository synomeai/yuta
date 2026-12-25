import YutaCore.PlanSub

/-! A type-only image need not admit a consuming derivation. All images
still have to respect typing and structural permissions. -/
namespace YutaCore
open YutaUsage
variable {n m k : Nat} {g : Ctx n} {h : Ctx m} {s : Sub n m} {M : Mat D m n}
  {r : Plan.Images n m} {t : Term n} {p : Plan n} {active : Bool}

-- Extra binders above the codomain of a substitution. A variable image
-- has to scan only where it is actually visited (never in an index branch).
inductive Shift : {n m : Nat} → Ctx n → Ctx m → Ren n m → Mat D m n → Prop where
  | same : Shift G G id eye
  | step : Shift (.bind G binder a) H rho N →
      Shift G H (rho ∘ Fin.succ) (fun i j => N i j.succ)

theorem Shift.var {r : Ren n m} (w : Shift g h r M) (j : Fin n) :
    (fun i => M i j) = (basis (r j) : Demand m) := by
  induction w with
  | same => rfl
  | step _ ih => exact ih _

theorem Shift.preserves {r : Ren n m} (w : Shift g h r M) : Preserves g h r := by
  induction w with
  | same => exact .id _
  | step _ ih => exact (weaken _ _ _).comp ih

theorem Shift.upper {r : Ren n m} (w : Shift g h r M) : Upper g h M := by
  induction w with
  | same => intro i c; rw [identity]; exact Nat.le_refl _
  | @step n m g k a h r N _ ih =>
    intro i c
    apply Nat.le_trans _ (ih i c)
    unfold act
    rw [total]
    exact (show ∀ x y : Q, rank y ≤ rank (x+y) from by intro x y; cases x <;> cases y <;> decide) _ _

-- First prove transport with images closed under weakening. Then discharge
-- this premise by specializing the same result to variable substitutions.
private def Stable (h : Ctx m) (x : Term m) (q : Plan m) :=
  ∀ ⦃k⦄ ⦃d : Ctx k⦄ ⦃ρ N⦄, Shift h d ρ N → Uses d true (ren ρ x) (q.rename ρ)

private theorem Stable.up {x : Term m} {q : Plan m} (z : Stable h x q) (b : Mode) (A : Term m) :
    Stable (.bind h b A) (wk x) (q.rename Fin.succ) := by
  intro k d ρ N w
  rw [wk,ren_ren,Plan.rename_comp]
  exact z (.step w)

private def Supply (h : Ctx m) (s : Sub n m) (r : Plan.Images n m) (v : Demand n) :=
  ∀ j, (v j).get 0 ≠ 0 → Stable h (s j) (r j)

private theorem Supply.up {v : Demand (n+1)}
    (z : Supply h s r (fun i => v i.succ)) (b : Mode) (A : Term m) :
    Supply (.bind h b A) (under s) (Plan.raise r) v := by
  intro j nz
  cases j using Fin.cases with
  | zero => intro k d ρ N w; exact .var
  | succ j => exact (z j nz).up b A

private theorem Supply.add {a b : Demand n} (z : Supply h s r (fun i => a i + b i)) :
    Supply h s r a ∧ Supply h s r b := by
  have nz (x y : Q) (e : x ≠ 0 ∨ y ≠ 0) : x + y ≠ 0 := by
    cases x <;> cases y <;> first | decide | contradiction | simp_all
  exact ⟨fun i e => z i (nz _ _ (.inl e)),fun i e => z i (nz _ _ (.inr e))⟩

private theorem Supply.arg {b : Mode} {x : Term n} (u : Uses g b.consumes x p)
    (z : Supply h s r (fun i => b.weight * p.demand i)) : Supply h s r p.demand := by
  intro i nz
  cases b with
  | index => cases u; exact False.elim (nz rfl)
  | pass b =>
    apply z
    change (Mode.pass b).weight.get 0 * (p.demand i).get 0 ≠ 0
    generalize (p.demand i).get 0 = y at *
    cases b <;> cases y <;> first | decide | contradiction

private theorem transportUses (a : Uses g active t p)
    (w : Maps g h s) (u : Upper g h (Plan.columns r)) (z : Supply h s r p.demand) :
    Uses h active (sub s t) (p.replace r) := by
  induction a generalizing m with
  | skip => exact .skip
  | univ => exact .univ
  | pi => exact .pi
  | sigma => exact .sigma
  | var =>
    rename_i j
    simpa only [sub,Plan.replace,ren_id,Plan.rename_id] using z j (by simp [Plan.demand]) Shift.same
  | lam a fit cap ih =>
    refine .lam (ih (w.lift _ .refl) ?_ (Supply.up z _ _)) ?_ ?_
    · rw [Plan.columns_raise]; exact u.up _ _ _
    · rw [Plan.replaceDemand,Plan.columns_raise,headAct]; exact fit
    · intro many i
      rw [Plan.replaceDemand,Plan.columns_raise,tailAct]
      exact capture_preserved u (cap many) i
  | app f e a b l j =>
    obtain ⟨_,_,_,f',e',_,_⟩ := piStable f e w
    obtain ⟨x,y⟩ := Supply.add z
    exact .app f' e' (l w u x) (j w u (Supply.arg b y))
  | pack e a b l j =>
    obtain ⟨x,y⟩ := Supply.add z
    exact .pack (e.subst s) (l w u (Supply.arg a x)) (j w u (Supply.arg b y))
  | split f e a b first second l j =>
    obtain ⟨_,_,_,f',e',i,k⟩ := sigmaStable f e w
    obtain ⟨x,y⟩ := Supply.add z
    refine .split f' e' (l w u x) (j ((w.lift _ i).lift _ k) ?_ ?_) ?_ ?_
    · rw [Plan.columns_raise,Plan.columns_raise]; exact (u.up _ _ _).up _ _ _
    · apply Supply.up; apply Supply.up; exact y
    · rw [Plan.replaceDemand,Plan.columns_raise,Plan.columns_raise]
      change Fits _ (act _ _ (Fin.succ 0))
      rw [tailAct,headAct]; exact first
    · rw [Plan.replaceDemand,Plan.columns_raise,headAct]; exact second

private theorem stableOfUse {x : Term m} {q : Plan m} (a : Uses h true x q) :
    Stable h x q := by
  intro k d ρ N v
  have w : Maps h d (Term.var ∘ ρ) := by
    intro i
    rw [sub_var_ren, ← v.preserves.ty]
    exact ⟨_,.var _,Path.refl.join⟩
  have e : Plan.columns (Plan.var ∘ ρ) = N := by
    funext i j
    exact congrFun (v.var j).symm i
  have up : Upper h d (Plan.columns (Plan.var ∘ ρ)) := by rw [e]; exact v.upper
  have z : Supply d (Term.var ∘ ρ) (Plan.var ∘ ρ) q.demand := by
    intro i _ l δ θ L _
    exact .var
  simpa only [sub_var_ren,Plan.varRename] using transportUses a w up z

def Supplied (h : Ctx m) (s : Sub n m) (r : Plan.Images n m) (v : Demand n) :=
  ∀ i, (v i).get 0 ≠ 0 → Uses h true (s i) (r i)

theorem Uses.substitute (a : Uses g active t p) (w : Maps g h s)
    (u : Upper g h (Plan.columns r)) (z : Supplied h s r p.demand) :
    Uses h active (sub s t) (p.replace r) :=
  transportUses a w u fun i nz => stableOfUse (z i nz)

structure Admissible (g : Ctx n) (h : Ctx m) (s : Sub n m)
    (r : Plan.Images n m) (p : Plan n) : Prop where
  typed : TypedSub g h s
  context : ValidCtx h
  valid : ∀ i, Valid (s i)
  upper : Upper g h (Plan.columns r)
  images : Supplied h s r p.demand
  budget : Budget h (act (Plan.columns r) p.demand)

variable {A : Term n}

theorem Admissible.ofSafe (a : Accepted g t A p) (w : TypedSub g h s)
    (c : ValidCtx h) (v : ∀ i, Valid (s i)) (u : Safe g h (Plan.columns r))
    (z : Supplied h s r p.demand) : Admissible g h s r p :=
  ⟨w,c,v,(endpoints.mp u).2,z,u _ a.budget⟩

theorem Admissible.identity (a : Accepted g t A p) :
    Admissible g g Term.var Plan.var p := by
  refine .ofSafe a (.identity a.typed.context) a.context (fun _ => trivial) ?_ (fun _ _ => .var)
  intro v b
  change Budget g (act eye v)
  rwa [YutaUsage.identity]

theorem Accepted.substitute (a : Accepted g t A p) (b : Admissible g h s r p) :
    Accepted h (sub s t) (sub s A) (p.replace r) :=
  ⟨a.typed.substitute b.typed,b.context,validSub a.source b.valid,validSub a.expected b.valid,
   a.usage.substitute b.typed.images b.upper b.images,by rw [Plan.replaceDemand]; exact b.budget⟩

theorem Accepted.integrated {B : Term m} {q : Plan m} (a : Accepted g t A p)
    (b : Admissible g h s r p) (c : Accepted h (sub s t) B q) :
    Join B (sub s A) ∧ q.demand = act (Plan.columns r) p.demand ∧ q = p.replace r := by
  simpa only [Plan.replaceDemand] using c.unique (a.substitute b)

theorem Accepted.staged {d : Ctx k} {τ : Sub m k} {f : Plan.Images m k}
    (a : Accepted g t A p) (b : Admissible g h s r p)
    (c : Admissible h d τ f (p.replace r)) :
    Accepted d (sub (sub τ ∘ s) t) (sub (sub τ ∘ s) A) (p.replace (Plan.replace f ∘ r)) := by
  simpa only [sub_sub,Plan.replace_comp] using (a.substitute b).substitute c

end YutaCore
