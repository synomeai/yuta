import research.M1.Normalize

namespace M1.Total
open UK2 UK3

-- Like UK2.normal, except that an unexpanded global is an inert name.
-- This is needed for the checker's raw (non-delta) conversion relation.
def quiet : Expr → Bool
  | .global _ => true
  | .var _ | .univ _ => true
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b => quiet a && quiet b
  | .app f x => (step (.app f x)).isNone && quiet f && quiet x
  | .pack a x y => quiet a && quiet x && quiet y
  | .split x m t => (step (.split x m t)).isNone && quiet x && quiet m && quiet t
  | .intro _ _ xs | .fam _ xs => (xs.map quiet).all id
  | .elim k p m bs x =>
    (step (.elim k p m bs x)).isNone && quiet m && (bs.map quiet).all id && quiet x


theorem headQuiet (t : Expr) (h : quiet t = true) : step t = none := by
  cases t <;> try rfl
  all_goals simp [quiet] at h
  all_goals first | exact h.1.1 | exact h.1.1.1

private theorem quietChildren {n}
    (ih : ∀ {t u}, norm n t = .ok u → quiet u = true)
    {xs ys} (h : List.mapM (norm n) xs = .ok ys)
    : (ys.map quiet).all id = true := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨_,a,_,b,rfl⟩ := h
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true]
    exact ⟨ih a,rec b⟩

theorem quietForm {n t u} (h : norm n t = .ok u) :
    quiet u = true := by
  induction n generalizing t u with
  | zero => contradiction
  | succ n ih =>
    rw [norm.eq_def] at h
    cases e : step t with
    | some v => simp only [e] at h; exact ih h
    | none =>
      have finish : ∀ z, (match step z with
          | some v => norm n v | _ => pure z) = .ok u →
          (step z = none → quiet z = true) → quiet u = true := by
        intro z k q
        cases w : step z <;> simp only [w] at k
        · cases k; exact q w
        · exact ih k
      simp only [e] at h
      cases t <;> simp only [bindOK,pureOK] at h
      case univ | var | global => obtain ⟨z,eq,b⟩ := h; apply finish z b; subst z; intros; simp [quiet]
      case pi | lam | sigma | app =>
        obtain ⟨_,a,_,b,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro none
        have l := ih a
        have r := ih b
        simp [quiet, *]
      case pack | split =>
        obtain ⟨_,a,_,b,_,c,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro none
        have l := ih a
        have r := ih b
        have s := ih c
        simp [quiet, *]
      case fam | intro =>
        obtain ⟨_,a,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro _
        simpa only [quiet] using quietChildren ih a
      case elim =>
        obtain ⟨_,a,_,b,_,c,z,eq,last⟩ := h
        apply finish z last
        subst z
        intro none
        have l := ih a
        have r := quietChildren ih b
        have s := ih c
        simp [quiet, *]

theorem parQuiet {t u} (p : Par t u) (n : quiet t = true) : t = u := by
  induction p using Par.rec (motive_2 := fun xs ys _ => (xs.map quiet).all id = true → xs = ys) with
  | iota _ bs xs arm path len _ _ _ =>
    obtain ⟨_,e⟩ := bs.source arm
    have h := headQuiet _ n
    rw [dispatch e path (len.trans xs.size.symm)] at h
    contradiction
  | beta | pair => have h := headQuiet _ n; contradiction
  | univ | var | global | nil => rfl
  | cons _ _ l r =>
    rename_i k
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at k
    rw [l k.1,r k.2]
  | pi _ _ l r | lam _ _ l r | sigma _ _ l r =>
    simp only [quiet,Bool.and_eq_true] at n
    rw [l n.1,r n.2]
  | app _ _ l r =>
    simp only [quiet,Bool.and_eq_true] at n
    rw [l n.1.2,r n.2]
  | pack _ _ _ l r s =>
    simp only [quiet,Bool.and_eq_true] at n
    rw [l n.1.1,r n.1.2,s n.2]
  | split _ _ _ l r s | elim _ _ _ l r s =>
    simp only [quiet,Bool.and_eq_true] at n
    rw [l n.1.1.2,r n.1.2,s n.2]
  | intro _ l | fam _ l => rw [l (by simpa only [quiet] using n)]

theorem starQuiet {t u} (p : Star t u) (n : quiet t = true) : t = u := by
  induction p with
  | refl => rfl
  | cons l _ ih => cases parQuiet l n; exact ih n

theorem reaches {t} (s : SN t) : Star t (nf t s) ∧ quiet (nf t s) = true := by
  obtain ⟨_,p⟩ := (compute t s).property
  exact ⟨normStar p,quietForm p⟩

def same (a b : Expr) (x : SN a) (y : SN b) : Bool := nf a x == nf b y

theorem exactJoin {a b} (x : SN a) (y : SN b) :
    same a b x y = true ↔ Join a b := by
  obtain ⟨p,u⟩ := reaches x
  obtain ⟨q,v⟩ := reaches y
  rw [same,beq_iff_eq]
  constructor
  · intro e
    exact ⟨_,p,e.symm ▸ q⟩
  · intro j
    obtain ⟨_,l,r⟩ := p.join.symm.trans (j.trans q.join)
    exact (starQuiet l u).trans (starQuiet r v).symm

theorem exactConversion {a b} (x : SN a) (y : SN b) :
    same a b x y = true ↔ Converts a b :=
  ⟨fun e => .joined ((exactJoin x y).mp e),fun h => (exactJoin x y).mpr h.meaning⟩

theorem typedSN {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) : SN (expanded d t) :=
  strongNormalization ok (w.expand ok) (Delta.auditedExpansion ok j)

def expandedNF {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) := nf (expanded d t) (typedSN ok w j)

theorem expandedNormal {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Judges d g t a) : normal (expandedNF ok w j) = true := by
  obtain ⟨_,p⟩ := (compute _ (typedSN ok w j)).property
  have sc : Env.scoped {d with globals := []} = true := by
    simpa only [Env.scoped,List.all_nil,Bool.true_and] using (Bool.and_eq_true _ _ |>.mp (Env.auditScoped ok)).2
  exact completeForm p (Delta.noGlobals (multiType sc (Delta.auditedExpansion ok j) (normStar p)) rfl)

#print axioms exactConversion
#print axioms expandedNormal
end M1.Total
