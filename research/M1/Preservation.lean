import research.M1.Unified

namespace M1.Total
open UK2 UK3
open YutaUsage (Mode Fits)

variable {d : Env} {g h : Ctx} {a t r : Expr} {u : Uses} {b : Mode}

-- The shape of a sharing witness survives both operations. A witness need
-- not remain normal after substitution, so store a join rather than stability.
def Permit (d : Env) (b : Mode) (a : Expr) :=
  (b == .pass .reuse || b == .pass .ghostReuse) = true →
    ∃ n, Join a n ∧ Shareable d.data n

theorem permitOf (p : MayShare d g ⟨b,a⟩) : Permit d b a := by
  intro e
  unfold MayShare at p; rw [ite_eq_left e] at p
  obtain ⟨n,h,s⟩ := p
  exact ⟨n,h.2.2.1.join,s⟩

theorem shareRun {a : Expr} {ds : List String} (x : Shareable ds a) (s : Sub) :
    Shareable ds (run s a) := by
  cases a <;> try (change False at x; contradiction)
  case pi k _ _ _ => cases k <;> rw [runPi] <;> exact x
  case sigma =>
    rw [Shareable] at x
    rw [runSigma,Shareable]
    exact ⟨x.1.imp_right (fun z => shareRun z _),x.2.imp_right (fun z => shareRun z _)⟩
  case fam => simpa only [runFam,Shareable] using x
  case univ => rw [runUniv]; trivial
termination_by sizeOf a

theorem shareStep {a r : Expr} {ds : List String} (x : Shareable ds a) (p : Par a r) :
    Shareable ds r := by
  cases a <;> try (change False at x; contradiction)
  case pi k _ _ _ => cases p; cases k <;> exact x
  case sigma =>
    rw [Shareable] at x
    cases p with
    | sigma l m =>
      rw [Shareable]
      exact ⟨x.1.imp_right (fun z => shareStep z l),x.2.imp_right (fun z => shareStep z m)⟩
  case fam => cases p; exact x
  case univ => cases p; trivial
termination_by sizeOf a

theorem Permit.move (p : Permit d b a) (s : Sub) : Permit d b (run s a) := by
  intro e; obtain ⟨_,j,x⟩ := p e; exact ⟨_,j.runBoth s,shareRun x s⟩

theorem Permit.change (p : Permit d b a) (j : Join a r) : Permit d b r := by
  intro e; obtain ⟨_,k,x⟩ := p e; exact ⟨_,j.symm.trans k,x⟩

theorem Permit.recover (p : Permit d b a) (v : Built d) (w : Formed d g)
    (j : TypeOf d g a) : MayShare d g ⟨b,a⟩ := by
  unfold MayShare; split
  · rename_i e
    obtain ⟨n,m,x⟩ := p e
    obtain ⟨s,z⟩ := reaches (typeSN v.foundation.ready.toBasis w j)
    have stable : StableForm _ := stableOfSettled z
    refine ⟨_,⟨w,j,s,stable⟩,?_⟩
    obtain ⟨y,l,k⟩ := m.symm.trans s.join
    rw [stable k]
    clear m k
    induction l with
    | refl => exact x
    | cons t _ ih => exact ih (shareStep x t)
  · trivial

-- The dependent function fragment, including nested type computations.

inductive Core : Expr → Prop where
  | var : Core (.var i)
  | univ : Core (.univ i)
  | pi : Core A → Core e → Core (.pi k B A e)
  | sigma : Core A → Core e → Core (.sigma B c A e)
  | lam : Core A → Core e → Core (.lam k B A e)
  | app : Core f → Core x → Core (.app f x)

inductive Clean (d : Env) : Expr → Prop where
  | var : Clean d (.var i)
  | univ : Clean d (.univ i)
  | pi : Permit d B A → Clean d A → Clean d e → Clean d (.pi k B A e)
  | sigma : Permit d B A → Permit d c e → Clean d A → Clean d e → Clean d (.sigma B c A e)
  | lam : Permit d B A → Clean d A → Clean d e → Clean d (.lam k B A e)
  | app : Clean d f → Clean d x → Clean d (.app f x)

theorem cleanOf {l} (c : Core t) (p : Allow d g l t u) : Clean d t := by
  induction c generalizing g l u with
  | var => exact .var
  | univ => exact .univ
  | pi _ _ i j =>
    rw [Allow] at p; obtain ⟨m,_,x,_,y,_⟩ := p; exact .pi (permitOf m) (i x) (j y)
  | sigma _ _ i j =>
    rw [Allow] at p; obtain ⟨m,n,_,x,_,y,_⟩ := p; exact .sigma (permitOf m) (permitOf n) (i x) (j y)
  | lam _ _ i j =>
    rw [Allow] at p; obtain ⟨m,_,x,_,y,_⟩ := p; exact .lam (permitOf m) (i x) (j y)
  | app _ _ i j =>
    rw [Allow] at p; obtain ⟨_,_,_,_,_,_,x,_,y,_⟩ := viaPi_inv p; exact .app (i x) (j y)





theorem Clean.rename (x : Clean d t) (f : Nat → Nat) :
    Clean d (run (fun i => .var (f i)) t) := by
  induction x generalizing f with
  | var => rw [runVar]; exact .var
  | univ => rw [runUniv]; exact .univ
  | app _ _ i j => rw [runApp]; exact .app (i _) (j _)
  | pi p _ _ i j | lam p _ _ i j | sigma p _ _ _ i j =>
    have e : up (fun i => .var (f i)) = fun i => .var (Nat.casesOn i 0 (fun k => f k + 1)) := by
      funext n; cases n <;> simp [up,lift,mapVars] <;> rfl
    simp only [runPi,runLam,runSigma,e]
    first | exact .pi (p.move _) (i _) (j _) | exact .lam (p.move _) (i _) (j _)
          | exact .sigma (p.move _) (Permit.move (by assumption) _) (i _) (j _)

theorem Clean.sub {s : Sub} (x : Clean d t) (z : ∀ i, Clean d (s i)) : Clean d (run s t) := by
  have next : ∀ s : Sub, (∀ i, Clean d (s i)) → ∀ i, Clean d (up s i) := by
    intro r f i
    cases i with
    | zero => exact .var
    | succ j => rw [up,← runShift]; exact (f j).rename _
  induction x generalizing s with
  | var => rw [runVar]; exact z _
  | univ => rw [runUniv]; exact .univ
  | app _ _ i j => rw [runApp]; exact .app (i z) (j z)
  | pi p _ _ i j => rw [runPi]; exact .pi (p.move _) (i z) (j (next _ z))
  | sigma p q _ _ i j => rw [runSigma]; exact .sigma (p.move _) (q.move _) (i z) (j (next _ z))
  | lam p _ _ i j => rw [runLam]; exact .lam (p.move _) (i z) (j (next _ z))

theorem Clean.step (x : Clean d t) (p : Par t r) : Clean d r := by
  induction p using Par.rec (motive_2 := fun _ _ _ => True) with
  | var => exact .var
  | univ => exact .univ
  | app _ _ i j => cases x with | app f y => exact .app (i f) (j y)
  | lam l _ i j => cases x with | lam m a e => exact .lam (m.change l.join) (i a) (j e)
  | pi l _ i j => cases x with | pi m a e => exact .pi (m.change l.join) (i a) (j e)
  | sigma l k i j => cases x with
    | sigma m n a e => exact .sigma (m.change l.join) (n.change k.join) (i a) (j e)
  | beta _ _ i j =>
    cases x with
    | app f y =>
      cases f with
      | lam _ _ b =>
        rw [← runPlug]; apply (i b).sub
        intro n; cases n with
        | zero => exact j y
        | succ n => simp [plug]; exact .var
  | nil | cons => trivial
  | _ => cases x

theorem Clean.reduce (x : Clean d t) (p : Star t r) : Clean d r := by
  induction p with
  | refl => exact x
  | cons l _ i => exact i (x.step l)


private theorem headPi (v : Built d) (w : Formed d g) {k e}
    (j : Judges d g t (.pi k b a e)) : ∃ x y, Head d g t (.pi k b x y) := by
  have ok := v.foundation.ready
  cases infer ok.toBasis ok.schema w t with
  | no bad => exact False.elim (bad ⟨_,j⟩)
  | yes A f ty =>
    obtain ⟨p,z⟩ := reaches (typeSN ok.toBasis w ty)
    have typed := f.conv (.joined p.join)
    have st : StableForm _ := stableOfSettled z
    obtain ⟨m,l,r⟩ := uniqueByNames ok.names j typed
    obtain ⟨x,y,eq,_,_⟩ := l.pi
    have same := (st r).trans eq
    exact ⟨_,_,same ▸ (show Head d g t _ from ⟨w,typed,st⟩)⟩

theorem Clean.inactive (v : Built d) (x : Clean d t) (w : Formed d g) (j : Judges d g t a) :
    ∃ u, Allow d g false t u := by
  induction x generalizing g a with
  | var =>
    obtain ⟨_,s⟩ := needs j
    rw [Allow]; exact ⟨_,by rw [s]; rfl,rfl⟩
  | univ => rw [Allow]; exact ⟨_,rfl⟩
  | pi m _ _ i k | sigma m _ _ _ i k | lam m _ _ i k =>
    obtain ⟨⟨_,l⟩,_,r⟩ := needs j
    have f := m.recover v w ⟨_,l⟩
    obtain ⟨_,p⟩ := i w l
    obtain ⟨_,q⟩ := k (.cons w l) r
    rw [Allow]
    first | exact ⟨_,f,_,p,_,q,rfl⟩
          | exact ⟨_,f,_,p,_,q,fun z => by contradiction,rfl⟩
          | exact ⟨_,f,Permit.recover (by assumption) v (.cons w l) ⟨_,r⟩,_,p,_,q,rfl⟩
  | app _ _ i k =>
    obtain ⟨_,_,_,_,f,y⟩ := needs j
    obtain ⟨_,_,h⟩ := headPi v w f
    obtain ⟨_,p⟩ := i w f
    obtain ⟨_,q⟩ := k w y
    rw [Allow]; exact ⟨_,_,h,_,p,_,q,rfl⟩


private theorem freeOf {g} (h : Capture g u) : FreeCapture g u :=
  fun i => h _ _ (List.getElem?_eq_getElem i.isLt)

private theorem argument {x : Expr} {b : Mode} (dead : ∃ v, Allow d g false x v)
    (pay : b.consumes = true → Allow d g true x u) :
    ∃ v, Allow d g (true && b.consumes) x v ∧ times b.weight v = times b.weight u := by
  cases b with
  | index =>
    obtain ⟨v,p⟩ := dead
    refine ⟨v,p,?_⟩
    funext i; change 0 * v i = 0 * u i
    rw [YutaUsage.Rig.zm,YutaUsage.Rig.zm]
  | pass => exact ⟨_,pay rfl,rfl⟩

theorem Clean.active (v : Built d) (x : Clean d t) (w : Formed d g) (j : Judges d g t a)
    (s : Spends d g t u) : Allow d g true t u := by
  induction x generalizing g a u with
  | var =>
    cases s with
    | var e => rw [Allow]; exact ⟨by rw [e]; rfl,rfl⟩
  | univ => cases s; rw [Allow]; rfl
  | pi m _ _ i k | sigma m _ _ _ i k =>
    cases s
    obtain ⟨⟨_,l⟩,_,r⟩ := needs j
    have f := m.recover v w ⟨_,l⟩
    obtain ⟨_,p⟩ := Clean.inactive v (by assumption) w l
    obtain ⟨_,q⟩ := Clean.inactive v (by assumption) (.cons w l) r
    rw [Allow]
    first | exact ⟨f,_,p,_,q,rfl⟩
          | exact ⟨f,Permit.recover (by assumption) v (.cons w l) ⟨_,r⟩,_,p,_,q,rfl⟩
  | lam m A _ _ k =>
    obtain ⟨⟨_,l⟩,_,r⟩ := needs j
    obtain ⟨_,p⟩ := A.inactive v w l
    cases s with
    | lam body fits cap =>
      rw [Allow]
      exact ⟨m.recover v w ⟨_,l⟩,_,p,_,k (.cons w l) r body,
        fun _ => ⟨fits,fun e => freeOf (cap e)⟩,rfl⟩
  | app _ arg i k =>
    obtain ⟨_,b,_,_,f,y⟩ := needs j
    obtain ⟨_,_,h⟩ := headPi v w f
    cases s with
    | app fn view fs xs =>
      obtain ⟨_,eq,_,_⟩ := ((uniqueByNames v.foundation.names f fn).trans view.meaning).pi
      cases eq
      cases xs with
      | cons pay rest =>
        cases rest
        obtain ⟨_,q,e⟩ := argument (b := b) (arg.inactive v w y) (fun z => k w y (pay z))
        rw [Allow]; exact ⟨_,h,_,i w f fs,_,q,by simp only [yields,e]⟩


theorem unifiedReduction (v : Built d) (w : Formed d g) (c : Core t)
    (j : Unified d g t a u) (budget : InBudget (resources d g) u) (p : Star t r) :
    ∃ z, Unified d g r a z ∧ InBudget (resources d g) z ∧ Within z u := by
  obtain ⟨z,⟨ty,s,bud⟩,k⟩ := preserve v (initial j budget) p
  have clean := (cleanOf c j.project.2).reduce p
  exact ⟨z,fuse ty (clean.active v w ty s),bud,k⟩

theorem readmission {q : Request} (ok : accepts d q t = true) (c : Core t)
    (p : Star t r) : accepts d q r = true := by
  obtain ⟨v,w,a,f,m,_,j,bud⟩ := (accepts_unified ..).mp ok
  obtain ⟨_,z,b,_⟩ := unifiedReduction v w c j bud p
  exact (accepts_unified ..).mpr ⟨v,w,a,f,m,_,z,b⟩

theorem unifiedSubstitution (v : Built d) (w : Formed d h) (c : Core t)
    (j : Unified d g t a u) {s F} (xs : Assignment d s g h F)
    (images : ∀ i, Clean d (s i)) :
    Unified d h (run s t) (run s a) (F u) := by
  have sig := signature v.foundation.scopeOK
  have ty := substitution sig j.project.1 xs.1
  have used := spendSub sig (spends j.project.2) xs
  exact fuse ty (((cleanOf c j.project.2).sub images).active v w ty used)

#print axioms unifiedReduction
#print axioms readmission
#print axioms unifiedSubstitution
end M1.Total

namespace M1.Total
open UK2 UK3 YutaUsage

-- Each test is a surrounding resource demand, a recursive branch and
-- a promised result. No occurrence of Within in the definition.
def PreservesClients (old new : Uses) :=
  ∀ (a : D) (rest : Uses) (ms : List Mode) (k : Uses),
    Pays ms (plus (times a old) rest) k →
    Pays ms (plus (times a new) rest) k

theorem within_iff_clients {old new : Uses} :
    Within new old ↔ PreservesClients old new := by
  constructor
  · intro h a rest ms k p
    exact Usage.pays (Usage.add (Usage.scale a h) (Usage.self rest)) p
  · intro h
    have one : ∀ u : Uses, plus (times 1 u) UK3.zero = u := by
      intro u; rw [plusZero]; funext i; exact Rig.om _
    have p := h 1 UK3.zero [] old
    rw [one,one] at p
    have q := p (fun i c _ => by simp [descentCost])
    intro i c
    have eq : rank ((old i).get c) ≤ 1 → rank ((new i).get c) = rank ((old i).get c) :=
      fun e => by simpa [descentCost] using q i c e
    generalize (old i).get c = x at *
    generalize (new i).get c = y at *
    cases x <;> cases y <;> revert eq <;> decide

-- Observing only the five local budget tests loses a distinction.
def first : D := pair .many 1 (by decide)
def second : D := pair .many 0 (by decide)

theorem budgetTestsMissBranch :
    (∀ m, Fits m first → Fits m second) ∧
    ¬ PreservesClients (fun _ => first) (fun _ => second) := by
  constructor
  · intro m; cases m with
    | index => decide
    | pass b => cases b <;> decide
  · intro h
    have eq := ((within_iff_clients.mpr h) 0 1).2 (by decide)
    contradiction

-- All constructors, including iota. The residual witness is an account,
-- not necessarily the canonical bill obtained by rechecking.
theorem allAccounts {d : Env} {g : Ctx} {t a r : Expr} {u extra : Uses}
    (v : Built d) (j : Unified d g t a u)
    (budget : InBudget (resources d g) (plus u extra)) (p : Star t r) :
    ∃ z, Judges d g r a ∧ Spends d g r z ∧ PreservesClients u z ∧
      ∀ rest, InBudget (resources d g) (plus u rest) → InBudget (resources d g) (plus z rest) := by
  obtain ⟨z,s,k⟩ := Usage.multiFrom v.foundation.scopeOK v.foundation.names j.project.1 p
    (spends j.project.2) (Usage.upperBudget budget).left
  exact ⟨z,multiType v.foundation.scopeOK j.project.1 p,s,within_iff_clients.mp k,
    fun rest => (Usage.add k (Usage.self rest)).budget⟩

-- A client may already consume part of the budget. No separate budget
-- check for the replaced subterm is needed.
theorem contextualReduction {d : Env} {g : Ctx} {t a r : Expr} {u extra : Uses}
    (v : Built d) (w : Formed d g) (c : Core t) (j : Unified d g t a u)
    (budget : InBudget (resources d g) (plus u extra)) (p : Star t r) :
    ∃ z, Unified d g r a z ∧ PreservesClients u z ∧
      ∀ rest, InBudget (resources d g) (plus u rest) → InBudget (resources d g) (plus z rest) := by
  obtain ⟨z,ty,s,k,bud⟩ := allAccounts v j budget p
  have clean := (cleanOf c j.project.2).reduce p
  exact ⟨z,fuse ty (clean.active v w ty s),k,bud⟩

#print axioms within_iff_clients
#print axioms budgetTestsMissBranch
#print axioms contextualReduction
end M1.Total

namespace M1.Total
open UK2 UK3 YutaUsage

theorem sameClients {u v : Uses} :
    (PreservesClients u v ∧ PreservesClients v u) ↔ u = v := by
  rw [← within_iff_clients, ← within_iff_clients]
  constructor
  · rintro ⟨x,y⟩
    funext i; apply Grade.ext; intro c
    have e := Nat.le_antisymm (y i c).1 (x i c).1
    generalize (u i).get c = m at *
    generalize (v i).get c = n at *
    cases m <;> cases n <;> first | rfl | contradiction
  · rintro rfl; exact ⟨Usage.self _,Usage.self _⟩

#print axioms sameClients
#print axioms allAccounts
end M1.Total
