import research.Strategy

/-! K4.5d. Reuse the client's resolved application modes across typed linking.
The witness is a structural summary, not evidence of resource or code validity. -/
namespace Yuta.K2.Conv.Strategy
open Mixed K1
inductive Resolved : {n : Nat} → Ctx n → Term n → Tree n → Prop where
  | univ : Resolved Γ (.univ i) .ty
  | pi : Resolved Γ (.pi k b A B) .ty
  | var (i) : Resolved Γ (.var i) (.var i)
  | lam : Resolved (.bind Γ b A) x p → Resolved Γ (.lam k b A x) (.bind k b p)
  | app : Typed Γ f F → Path F (.pi k b A B) → Resolved Γ f p → Resolved Γ x q →
      Resolved Γ (.app f x) (.app b p q)

variable {n m fuel : Nat} {Γ : Ctx n} {Δ : Ctx m} {t A : Term n}
  {p q : Tree n} {σ : Sub n m} {P : Fin n → Tree m}

theorem resolve (h : Typed Γ t A) : ∃ p, Resolved Γ t p := by
  induction h with
  | univ => exact ⟨_,.univ⟩
  | pi => exact ⟨_,.pi⟩
  | var => exact ⟨_,.var _⟩
  | lam _ _ _ _ _ ih => obtain ⟨_,z⟩ := ih; exact ⟨_,.lam z⟩
  | app f r _ _ l x =>
    obtain ⟨_,a⟩ := l
    obtain ⟨_,b⟩ := x
    exact ⟨_,.app f r a b⟩

theorem Resolved.unique (h : Resolved Γ t p) (g : Resolved Γ t q) : p = q := by
  induction h with
  | univ | pi | var => cases g; rfl
  | lam _ ih => cases g with | lam a => rw [ih a]
  | app f a _ _ l r =>
    cases g with
    | app u b v w =>
      obtain ⟨_,rfl⟩ := (a.asJoin.symm.trans ((f.unique u).trans b.asJoin)).contracts
      rw [l v,r w]

theorem resolvedMark (h : infer fuel Γ t = some A) : Resolved Γ t (mark fuel Γ t) := by
  induction t with
  | univ => exact .univ
  | pi => exact .pi
  | var => exact .var _
  | lam k b a x _ ih =>
    rw [infer] at h
    cases ha : infer fuel Γ a <;> simp [ha] at h
    split at h <;> try contradiction
    cases hx : infer fuel (.bind Γ b a) x <;> simp [hx,guard] at h
    exact .lam (ih hx)
  | app f x l r =>
    rw [infer] at h
    cases hf : infer fuel Γ f <;> simp [hf] at h
    split at h <;> try contradiction
    rename_i eq
    cases hx : infer fuel Γ x <;> simp [hx,guard] at h
    rw [mark,hf]
    simp only [eq]
    exact .app (sound hf) (pathOf eq) (l hf) (r hx)

def renameTree {n m : Nat} (ρ : Ren n m) : Tree n → Tree m
  | .missing => .missing
  | .ty => .ty
  | .var i => .var (ρ i)
  | .bind k b x => .bind k b (renameTree (up ρ) x)
  | .app b f x => .app b (renameTree ρ f) (renameTree ρ x)

def raiseTree (P : Fin n → Tree m) : Fin (n+1) → Tree (m+1) :=
  Fin.cases (.var 0) (fun i => renameTree Fin.succ (P i))

def link {n m : Nat} (P : Fin n → Tree m) : Tree n → Tree m
  | .missing => .missing
  | .ty => .ty
  | .var i => P i
  | .bind k b x => .bind k b (link (raiseTree P) x)
  | .app b f x => .app b (link P f) (link P x)

theorem Resolved.rename (h : Resolved Γ t p) {ρ : Ren n m} (w : Preserves Γ Δ ρ) :
    Resolved Δ (ren ρ t) (renameTree ρ p) := by
  induction h generalizing m with
  | univ => exact .univ
  | pi => exact .pi
  | var => exact .var _
  | lam _ ih => exact .lam (ih (w.lifted _ _))
  | app f a _ _ l r => exact .app (f.rename w) (PathRename a ρ) (l w) (r w)

theorem Resolved.subst (h : Resolved Γ t p) (w : Images Γ Δ σ)
    (a : ∀ i, Resolved Δ (σ i) (P i)) : Resolved Δ (sub σ t) (link P p) := by
  induction h generalizing m with
  | univ => exact .univ
  | pi => exact .pi
  | var i => exact a i
  | lam _ ih =>
    refine .lam (ih (w.lifted _ _) ?_)
    intro i
    cases i using Fin.cases with
    | zero => exact .var _
    | succ i => exact (a i).rename (weaken _ _ _)
  | app f r _ _ l x =>
    obtain ⟨_,ty,e⟩ := f.subst w
    obtain ⟨_,_,path,_,_⟩ := (e.trans (r.asJoin.subst σ)).expose
    exact .app ty path (l w a) (x w a)

theorem cleanLink {i j k : Nat} {B : Term m} {T : Fin n → Term m}
    (client : infer i Γ t = some A) (w : Images Γ Δ σ)
    (providers : ∀ l, infer j Δ (σ l) = some (T l))
    (clean : infer k Δ (sub σ t) = some B) :
    mark k Δ (sub σ t) = link (fun l => mark j Δ (σ l)) (mark i Γ t) :=
  (resolvedMark clean).unique ((resolvedMark client).subst w (fun l => resolvedMark (providers l)))

-- Recheck the linked type, context and resource budget. Save recomputing
-- application contracts inside mark; never treat a cached tree as approval.
def recheck (fuel : Nat) (g : Ctx n) (t : Term n) (p : Tree n) :
    Option (Term n × Plan n) := do
  guard (formed fuel g)
  let A ← infer fuel g t
  let (v,q) ← audit (modes g) p
  guard (OK (modes g) v)
  return (A,q)

theorem recheckEq (h : Resolved Γ t p) (k : Nat) :
    recheck k Γ t p = Conv.check k Γ t := by
  rw [← splitCheck]
  cases e : infer k Γ t with
  | some A => rw [h.unique (resolvedMark e)]; rfl
  | none => unfold recheck separate; rw [e]; cases formed k Γ <;> rfl

def rebuild (s : Policy) (fuel : Nat) (g : Ctx n) (t : Term n) (p : Tree n) :
    Option (Code (width g)) := do
  let _ ← recheck fuel g t p
  emit (layout g) (lower s p)

theorem rebuildEq (h : Resolved Γ t p) (s : Policy) (k : Nat) :
    rebuild s k Γ t p = generate s k Γ t := by
  unfold rebuild generate
  rw [recheckEq h,← splitCheck]
  cases e : infer k Γ t with
  | some A => rw [h.unique (resolvedMark e)]
  | none =>
    unfold separate
    rw [e]
    cases formed k Γ <;> rfl

theorem replaceProvider (client : Resolved Γ t p) (w : Images Γ Δ σ)
    (providers : ∀ i, Resolved Δ (σ i) (P i)) (k : Nat) :
    recheck k Δ (sub σ t) (link P p) = Conv.check k Δ (sub σ t) ∧
    ∀ s, rebuild s k Δ (sub σ t) (link P p) = generate s k Δ (sub σ t) :=
  ⟨recheckEq (client.subst w providers) k,fun s => rebuildEq (client.subst w providers) s k⟩

-- Both strategies can also combine already lowered plans.
theorem lowerRename (s : Policy) (ρ : Ren n m) (p : Tree n) :
    lower s (renameTree ρ p) = (lower s p).rename ρ := by
  induction p generalizing m with
  | missing | ty | var => rfl
  | bind _ _ _ ih => simp only [renameTree,lower,Plan.rename,ih]
  | app b f x l r =>
    cases s <;> cases b <;> simp [renameTree,lower,applyPlan,live,Plan.rename,l,r]
    all_goals rfl

theorem lowerLink (s : Policy) (P : Fin n → Tree m) (p : Tree n) :
    lower s (link P p) = (lower s p).sub (fun i => lower s (P i)) := by
  induction p generalizing m with
  | missing | ty | var => rfl
  | bind _ _ _ ih =>
    have e : (fun i => lower s (raiseTree P i)) = raisePlan (fun i => lower s (P i)) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact lowerRename s Fin.succ (P i)
    simp only [link,lower,Plan.sub,ih,e]
  | app b f x l r =>
    cases s <;> cases b <;> simp [link,lower,applyPlan,live,Plan.sub,l,r]
    all_goals rfl

end Yuta.K2.Conv.Strategy
