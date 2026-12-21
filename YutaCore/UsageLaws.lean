import YutaCore.Usage

namespace YutaCore
variable {n : Nat} {Γ Δ : Ctx n} {A B t : Term n} {p q : Plan n}

-- The exposed types in two split derivations can differ by conversion.
private theorem extendJoin (w : Maps Γ Δ Term.var) (b : Mode) (e : Join A B) :
    Maps (.bind Γ b A) (.bind Δ b B) Term.var := by
  intro i
  rw [sub_id]
  cases i using Fin.cases with
  | zero => exact ⟨_,.var _,e.flip.rename Fin.succ⟩
  | succ j =>
    have h := w j
    rw [sub_id] at h
    obtain ⟨_,a,d⟩ := h
    exact ⟨_,a.rename (weaken _ _ _),d.rename Fin.succ⟩

private theorem sameType (w : Maps Γ Δ Term.var) (a : Typed Γ t A)
    (b : Typed Δ t B) : Join A B := by
  obtain ⟨_,x,y⟩ := a.substitute w
  rw [sub_id] at x y
  exact y.flip.trans (unique x b)

theorem Uses.agree {active : Bool} (a : Uses Γ active t p)
    (w : Maps Γ Δ Term.var) (b : Uses Δ active t q) : p = q := by
  induction a with
  | lam _ _ _ ih =>
    cases b with
    | lam u _ _ => rw [ih (w.extendId _ .refl) u]
  | app f head _ _ l r =>
    cases b with
    | app g head' x y =>
      have eq := (head.join.flip.trans (sameType w f g)).trans head'.join
      obtain ⟨_,rfl,_,_⟩ := eq.piParts
      rw [l w x,r w y]
  | pack head _ _ l r =>
    cases b with
    | pack head' x y =>
      obtain ⟨rfl,rfl,_,_⟩ := (confluence head head').sigmaParts
      rw [l w x,r w y]
  | split f head _ _ _ _ l r =>
    cases b with
    | split g head' x y _ _ =>
      have eq := (head.join.flip.trans (sameType w f g)).trans head'.join
      obtain ⟨rfl,rfl,u,v⟩ := eq.sigmaParts
      rw [l w x,r (extendJoin (extendJoin w _ u) _ v) y]
  | _ => cases b; rfl

theorem Accepted.unique (a : Accepted Γ t A p) (b : Accepted Γ t B q) :
    Join A B ∧ p.demand = q.demand ∧ p = q := by
  have e := a.usage.agree (Maps.identity _) b.usage
  exact ⟨a.typed.unique b.typed,congrArg Plan.demand e,e⟩

/-- Equal lower and upper bounds force exact usage in both channels. -/
theorem Fits.exact {b : Mode} {d : D} (h : Fits b d) (e : b.low = b.weight) :
    d = b.weight := by
  apply Grade.ext
  intro i
  have k := h i
  rw [e] at k
  have r := Nat.le_antisymm k.2 k.1
  generalize d.get i = x at *
  generalize b.weight.get i = y at *
  cases x <;> cases y <;> first | rfl | contradiction

theorem Accepted.exact (a : Accepted Γ t A p) (i : Fin n)
    (e : (modes Γ i).low = (modes Γ i).weight) :
    p.demand i = (modes Γ i).weight :=
  (a.budget i).exact e

private theorem zeroSum {a b : Q} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  cases a <;> cases b <;> first | decide | contradiction

private theorem silentScale (b : Mode) (d : D) (r : Bool)
    (ih : d.get 1 = 0 → r = false) (z : (b.weight * d).get 1 = 0) :
    (b.live && r) = false := by
  change b.weight.get 1 * d.get 1 = 0 at z
  cases b with
  | index => rfl
  | pass m =>
    cases m <;> try rfl
    all_goals
      apply ih
      generalize d.get 1 = x at *
      cases x <;> first | rfl | contradiction

theorem Plan.silent (p : Plan n) (i : Fin n) (z : (p.demand i).get 1 = 0) :
    p.reads i = false := by
  induction p with
  | missing => rfl
  | var j =>
    by_cases e : i = j
    · simp [Plan.demand,e] at z
    · simp [reads,e]
  | lam _ _ ih => exact ih _ z
  | app b p q l r =>
    have h := zeroSum (a := (p.demand i).get 1) (b := (b.weight * q.demand i).get 1) z
    simp only [reads,l i h.1,silentScale b _ _ (r i) h.2,Bool.false_or]
  | pack b c p q l r =>
    have h := zeroSum (a := (b.weight * p.demand i).get 1) (b := (c.weight * q.demand i).get 1) z
    simp only [reads,silentScale b _ _ (l i) h.1,silentScale c _ _ (r i) h.2,Bool.false_or]
  | split _ _ p q l r =>
    have h := zeroSum (a := (p.demand i).get 1) (b := (q.demand i.succ.succ).get 1) z
    simp only [reads,l i h.1,r _ h.2,Bool.false_or]

theorem Fits.silent {b : Mode} {i : Fin n} (h : Fits b (p.demand i))
    (e : b.live = false) : p.reads i = false := by
  apply p.silent
  have z : b.weight.get 1 = 0 := by
    cases b with
    | index => rfl
    | pass m => cases m <;> first | rfl | contradiction
  have k := (h 1).2
  rw [z] at k
  generalize (p.demand i).get 1 = x at *
  cases x <;> first | rfl | contradiction

theorem Accepted.silent (a : Accepted Γ t A p) (i : Fin n)
    (e : (modes Γ i).live = false) : p.reads i = false :=
  (a.budget i).silent e

-- Check all local slots before dropping them from the surrounding plan.
def Plan.noLeak : {n : Nat} → Plan n → Prop
  | _, .missing | _, .var _ => True
  | _, .lam b x => (b.live = false → x.reads 0 = false) ∧ x.noLeak
  | _, .app _ x y | _, .pack _ _ x y => x.noLeak ∧ y.noLeak
  | _, .split b c x y => (b.live = false → y.reads 1 = false) ∧
      (c.live = false → y.reads 0 = false) ∧ x.noLeak ∧ y.noLeak

theorem Uses.noLeak {active : Bool} (h : Uses Γ active t p) : p.noLeak := by
  induction h with
  | lam _ fit _ ih => exact ⟨fit.silent,ih⟩
  | app _ _ _ _ l r | pack _ _ _ l r => exact ⟨l,r⟩
  | split _ _ _ _ a b l r => exact ⟨a.silent,b.silent,l,r⟩
  | _ => trivial

end YutaCore
