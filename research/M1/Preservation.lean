import research.M1.Unified
import research.UK3.MorphismUses

namespace M1.Total
open UK2 UK3
open YutaUsage (Mode Fits Q D rank)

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

/-! ## Terms whose sharing marks are justified

Only binders carry a mark. Every constructor is covered, and the property is
kept by the action of a signature morphism with a substitution, and by steps. -/

inductive Clean (d : Env) : Expr → Prop where
  | var : Clean d (.var i)
  | global : Clean d (.global key)
  | univ : Clean d (.univ i)
  | pi : Permit d B A → Clean d A → Clean d e → Clean d (.pi k B A e)
  | sigma : Permit d B A → Permit d c e → Clean d A → Clean d e → Clean d (.sigma B c A e)
  | lam : Permit d B A → Clean d A → Clean d e → Clean d (.lam k B A e)
  | app : Clean d f → Clean d x → Clean d (.app f x)
  | pack : Clean d s → Clean d x → Clean d y → Clean d (.pack s x y)
  | split : Clean d x → Clean d m → Clean d e → Clean d (.split x m e)
  | fam : (∀ x ∈ xs, Clean d x) → Clean d (.fam key xs)
  | intro : (∀ x ∈ xs, Clean d x) → Clean d (.intro key j xs)
  | elim : Clean d m → (∀ x ∈ bs, Clean d x) → Clean d x → Clean d (.elim key p m bs x)

private theorem actualEach {ms xs u} (p : actual l ms xs (fun x _ b => Allow d g b x) u) :
    ∀ x ∈ xs, ∃ l' v, Allow d g l' x v := by
  induction ms generalizing xs u with
  | nil => cases xs with | nil => simp | cons => exact False.elim p
  | cons b ms ih =>
    cases xs with
    | nil => exact False.elim p
    | cons x xs =>
      obtain ⟨_,h,_,t,_⟩ := p
      intro y mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨_,_,h⟩
      · exact ih t y mem

private theorem armsEach {k m rs p xs ps} (q : arms k m l rs p xs (fun x _ b => Allow d g b x) ps) :
    ∀ x ∈ xs, ∃ l' v, Allow d g l' x v := by
  induction rs generalizing p xs ps with
  | nil => cases p <;> cases xs <;> first | exact False.elim q | simp
  | cons z rs ih =>
    cases p <;> cases xs <;> try exact False.elim q
    obtain ⟨_,_,_,h,_,t,_⟩ := q
    intro y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,_,h⟩
    · exact ih t y mem

theorem cleanOf {g l t u} (p : Allow d g l t u) : Clean d t := by
  cases t <;> rw [Allow] at p
  case univ => exact .univ
  case var => exact .var
  case global => exact .global
  case pi => obtain ⟨m,_,x,_,y,_⟩ := p; exact .pi (permitOf m) (cleanOf x) (cleanOf y)
  case sigma =>
    obtain ⟨m,n,_,x,_,y,_⟩ := p
    exact .sigma (permitOf m) (permitOf n) (cleanOf x) (cleanOf y)
  case lam => obtain ⟨m,_,x,_,y,_⟩ := p; exact .lam (permitOf m) (cleanOf x) (cleanOf y)
  case app => obtain ⟨_,_,_,_,_,_,x,_,y,_⟩ := viaPi_inv p; exact .app (cleanOf x) (cleanOf y)
  case pack =>
    obtain ⟨_,_,_,_,_,_,s,_,x,_,y,_⟩ := viaPair_inv p
    exact .pack (cleanOf s) (cleanOf x) (cleanOf y)
  case split =>
    obtain ⟨_,_,_,_,_,_,x,_,m,_,t,_⟩ := viaPair_inv p
    exact .split (cleanOf x) (cleanOf m) (cleanOf t)
  case fam =>
    obtain ⟨_,_,_,a,_⟩ := p
    exact .fam fun x mem => by obtain ⟨_,_,h⟩ := actualEach a x mem; exact cleanOf h
  case intro =>
    obtain ⟨_,_,_,_,a⟩ := p
    exact .intro fun x mem => by obtain ⟨_,_,h⟩ := actualEach a x mem; exact cleanOf h
  case elim =>
    obtain ⟨_,_,_,_,m,_,x,_,a,_⟩ := p
    exact .elim (cleanOf m) (fun y mem => by obtain ⟨_,_,h⟩ := armsEach a y mem; exact cleanOf h)
      (cleanOf x)
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)

theorem shareAct {e : Env} {θ : SigMap} (data : ∀ k ∈ d.data, θ.fam k ∈ e.data)
    {a : Expr} (x : Shareable d.data a) : Shareable e.data (θ.act a) := by
  cases a <;> try (change False at x; contradiction)
  case pi k _ _ _ => rw [SigMap.act]; cases k <;> exact x
  case sigma =>
    rw [Shareable] at x
    rw [SigMap.act,Shareable]
    exact ⟨x.1.imp_right (shareAct data),x.2.imp_right (shareAct data)⟩
  case fam => rw [SigMap.act]; exact data _ x
  case univ => rw [SigMap.act]; trivial
termination_by sizeOf a

/-- What a signature morphism must do so that marks stay justified. The second
part is a real condition: a hidden type marked as data can be filled by a type
that must not be copied. -/
structure Marks (d e : Env) (θ : SigMap) : Prop where
  closed : θ.Closed
  data : ∀ k ∈ d.data, θ.fam k ∈ e.data
  globals : ∀ k, Clean e (θ.glob k)

theorem Marks.unit (d : Env) : Marks d d {} :=
  ⟨fun _ _ => runGlobal _ _,fun _ h => h,fun _ => .global⟩

theorem Permit.act {e : Env} {θ : SigMap} (w : Marks d e θ) (p : Permit d b a) :
    Permit e b (θ.act a) := by
  intro h
  obtain ⟨_,j,x⟩ := p h
  exact ⟨_,SigMap.join w.closed j,shareAct w.data x⟩

theorem Clean.act {e : Env} {θ : SigMap} (w : Marks d e θ) (P : Sub → Prop)
    (v : ∀ {s}, P s → ∀ i, Clean e (s i)) (next : ∀ {s}, P s → P (up s))
    {t} (x : Clean d t) : ∀ {s}, P s → Clean e (run s (θ.act t)) := by
  have move : ∀ {b a} (s : Sub), Permit d b a → Permit e b (run s (θ.act a)) :=
    fun s p => (p.act w).move s
  induction x with
  | var => intro s p; rw [SigMap.act,runVar]; exact v p _
  | global => intro s p; rw [SigMap.act,w.closed]; exact w.globals _
  | univ => intro s p; rw [SigMap.act,runUniv]; exact .univ
  | app _ _ i j => intro s p; rw [SigMap.act,runApp]; exact .app (i p) (j p)
  | pi m _ _ i j => intro s p; rw [SigMap.act,runPi]; exact .pi (move _ m) (i p) (j (next p))
  | sigma m n _ _ i j =>
    intro s p; rw [SigMap.act,runSigma]; exact .sigma (move _ m) (move _ n) (i p) (j (next p))
  | lam m _ _ i j => intro s p; rw [SigMap.act,runLam]; exact .lam (move _ m) (i p) (j (next p))
  | pack _ _ _ i j k => intro s p; rw [SigMap.act,runPack]; exact .pack (i p) (j p) (k p)
  | split _ _ _ i j k =>
    intro s p; rw [SigMap.act,runSplit]; exact .split (i p) (j (next p)) (k (next (next p)))
  | fam _ i =>
    intro s p; rw [SigMap.act,runFam]
    exact .fam (by simpa using fun x mem => i x mem p)
  | intro _ i =>
    intro s p; rw [SigMap.act,runIntro]
    exact .intro (by simpa using fun x mem => i x mem p)
  | elim _ _ _ i j k =>
    intro s p; rw [SigMap.act,runElim]
    exact .elim (i p) (by simpa using fun x mem => j x mem p) (k p)

/-- Marks under a signature morphism followed by a substitution. -/
theorem Clean.move {e : Env} {θ : SigMap} {s : Sub} (w : Marks d e θ) (x : Clean d t)
    (z : ∀ i, Clean e (s i)) : Clean e (run s (θ.act t)) := by
  have rename : ∀ {t} (f : Nat → Nat), Clean e t → Clean e (run (fun i => .var (f i)) t) := by
    intro t f x
    have h := x.act (Marks.unit e) (fun s => ∃ f : Nat → Nat, s = fun i => .var (f i))
      (by rintro _ ⟨f,rfl⟩ i; exact .var)
      (by
        rintro _ ⟨f,rfl⟩
        refine ⟨fun i => Nat.casesOn i 0 (fun k => f k + 1),?_⟩
        funext n; cases n <;> simp [up,lift,mapVars] <;> rfl) ⟨f,rfl⟩
    simpa only [SigMap.actUnit,id_eq] using h
  refine x.act w (fun s => ∀ i, Clean e (s i)) (fun p => p) ?_ z
  intro s p i
  cases i with
  | zero => exact .var
  | succ j => rw [up,← runShift]; exact rename _ (p j)

theorem Clean.sub {s : Sub} (x : Clean d t) (z : ∀ i, Clean d (s i)) : Clean d (run s t) := by
  simpa only [SigMap.actUnit,id_eq] using x.move (Marks.unit d) z

private theorem Clean.plugged {xs : List Expr} (x : Clean d t) (z : ∀ y ∈ xs, Clean d y) :
    Clean d (UK2.subst xs t) := by
  rw [← runPlug]
  apply x.sub
  intro i
  unfold plug
  cases h : xs[i]? with
  | none => exact .var
  | some => exact z _ (List.mem_of_getElem? h)

private theorem Clean.apps {xs : List Expr} (x : Clean d t) (z : ∀ y ∈ xs, Clean d y) :
    Clean d (UK2.apps t xs) := by
  induction xs generalizing t with
  | nil => exact x
  | cons y ys ih =>
    exact ih (.app x (z _ (List.mem_cons_self ..))) fun _ m => z _ (List.mem_cons_of_mem _ m)

theorem Clean.step (x : Clean d t) (p : Par t r) : Clean d r := by
  induction p using Par.rec
    (motive_2 := fun xs ys _ => (∀ x ∈ xs, Clean d x) → ∀ y ∈ ys, Clean d y) with
  | var => exact .var
  | global => exact .global
  | univ => exact .univ
  | app _ _ i j => cases x with | app f y => exact .app (i f) (j y)
  | lam l _ i j => cases x with | lam m a e => exact .lam (m.change l.join) (i a) (j e)
  | pi l _ i j => cases x with | pi m a e => exact .pi (m.change l.join) (i a) (j e)
  | sigma l k i j => cases x with
    | sigma m n a e => exact .sigma (m.change l.join) (n.change k.join) (i a) (j e)
  | pack _ _ _ i j k => cases x with | pack a b c => exact .pack (i a) (j b) (k c)
  | split _ _ _ i j k => cases x with | split a b c => exact .split (i a) (j b) (k c)
  | fam _ i => cases x with | fam a => exact .fam (i a)
  | intro _ i => cases x with | intro a => exact .intro (i a)
  | elim _ _ _ i j k => cases x with | elim a b c => exact .elim (i a) (j b) (k c)
  | beta _ _ i j =>
    cases x with
    | app f y => cases f with | lam _ _ b => exact (i b).plugged (by simpa using j y)
  | pair _ _ _ i j k =>
    cases x with
    | split a _ c => cases a with | pack _ a b => exact (i c).plugged (by simpa using ⟨k b,j a⟩)
  | iota _ _ _ arm _ _ i j k =>
    cases x with
    | elim m bs x =>
      cases x with
      | intro xs =>
        refine (j bs _ (List.mem_of_getElem? arm)).apps ?_
        intro y mem
        obtain ⟨⟨z,r⟩,at_,mem⟩ := List.mem_flatMap.mp mem
        have z := k xs z (List.of_mem_zip at_).1
        simp only at mem
        split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        · rcases mem with rfl|rfl
          · exact z
          · exact .elim (i m) (j bs) z
        · subst mem; exact z
  | nil => rename_i mem; contradiction
  | cons _ _ i j =>
    rename_i h y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact i (h _ (List.mem_cons_self ..))
    · exact j (fun _ m => h _ (List.mem_cons_of_mem _ m)) y mem

theorem Clean.reduce (x : Clean d t) (p : Star t r) : Clean d r := by
  induction p with
  | refl => exact x
  | cons l _ i => exact i (x.step l)

/-! ## The checker's bill is the least account -/

/-- Any total of the arms bounds the charge. With `Pays` alone this fails:
if every arm recurses, a total of one use would pay for no use. -/
theorem chargeLeast {plans : Plans} {k : Uses} (b : Bill (bills plans) k) :
    Within (charge plans) k := by
  have each : ∀ {p}, p ∈ plans → Pays p.1 p.2.use k :=
    fun m => b.pays (List.mem_map.mpr ⟨_,m,rfl⟩)
  intro i
  have small : ∀ c, rank ((k i).get c) ≤ 1 → cost plans i c = (k i).get c := by
    intro c le
    cases e : (k i).get c with
    | many => rw [e] at le; exact absurd le (by decide)
    | none =>
      unfold cost
      rw [ite_eq_left]; rfl
      refine List.all_eq_true.mpr fun p mem => ?_
      have h := each mem i c
      rw [e] at h
      have h := h (by decide)
      revert h
      change _ → ((p.2.use i).get c == 0) = true
      cases (p.2.use i).get c <;> simp [YutaUsage.rank] <;> rfl
    | once =>
      obtain ⟨⟨q,mem⟩,used⟩ := (b i c).2 e
      obtain ⟨p,here,rfl⟩ := List.mem_map.mp mem
      change (p.2.use i).get c = 1 at used
      unfold cost
      rw [ite_eq_right,ite_eq_left]
      · rfl
      · refine List.all_eq_true.mpr fun p mem => ?_
        have h := each mem i c
        rw [e] at h
        have h := h (by decide)
        simpa [YutaUsage.rank] using h
      · intro all
        have z := eq_of_beq (List.all_eq_true.mp all p here)
        change (p.2.use i).get c = 0 at z
        rw [z] at used; contradiction
  have order := (k i).ordered 0 1 (by decide)
  have top : ∀ q : Q, rank q ≤ 2 := by intro q; cases q <;> decide
  have whole : ∀ q : Q, ¬ rank q ≤ 1 → q = .many := by intro q; cases q <;> decide
  intro c
  simp only [charge]
  split
  · have fit : rank (cost plans i c) ≤ rank ((k i).get c) ∧
        (rank ((k i).get c) ≤ 1 → cost plans i c = (k i).get c) := by
      refine ⟨?_,small c⟩
      by_cases le : rank ((k i).get c) ≤ 1
      · rw [small c le]; exact Nat.le_refl _
      · have := top (cost plans i c); omega
    match c with
    | 0 | 1 => exact fit
  · rename_i bad
    -- Only the paid use can fail to be bounded, so both are unbounded in `k`.
    have none : cost plans i 0 = 0 → cost plans i 1 = 0 := by
      intro h
      unfold cost at h ⊢
      split at h
      · rename_i all
        rw [ite_eq_left]
        refine List.all_eq_true.mpr fun p mem => ?_
        have z := eq_of_beq (List.all_eq_true.mp all p mem)
        have o := (p.2.use i).ordered 0 1 (by decide)
        rw [z] at o
        change ((p.2.use i).get 1 == 0) = true
        generalize (p.2.use i).get 1 = q at o
        cases q <;> first | rfl | exact absurd o (by decide)
      · split at h <;> contradiction
    have one : (k i).get 1 = .many := by
      apply whole
      intro le
      have a := small 1 le
      apply bad
      by_cases l : rank ((k i).get 0) ≤ 1
      · rw [a,small 0 l]; exact order
      · -- the ghost cost is at most one, and it is zero when the paid cost is
        rw [a]
        cases e : cost plans i 0 with
        | none => rw [← a,none e]; decide
        | once => exact le
        | many => exact top _
    rw [one] at order
    have zero : (k i).get 0 = .many := by
      revert order; cases (k i).get 0 <;> decide
    match c with
    | 0 => rw [zero]; exact ⟨Nat.le_refl _,fun _ => rfl⟩
    | 1 => rw [one]; exact ⟨Nat.le_refl _,fun _ => rfl⟩

/-- `Pays` alone would let an elimination whose only arm recurses be charged
one use that nobody makes, and `chargeLeast` would be false. -/
theorem paysLoose : ∃ (plans : Plans) (k : Uses),
    (∀ p ∈ plans, Pays p.1 p.2.use k) ∧ ¬ Within (charge plans) k := by
  refine ⟨[([.pass .linear],⟨.univ 0,UK3.zero⟩)],delta 0,?_,?_⟩
  · intro p m i c _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    subst m
    simp only [descentCost,UK3.zero,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    match c with
    | 0 | 1 =>
      change 0 + (1+0) * _ = _
      simp
  · intro h
    have k := (h 0 0).2 (by decide)
    revert k; decide

/-! ## Every account is readmitted, for the whole syntax -/

private theorem typeHead (v : Built d) (w : Formed d g) (j : Judges d g t a) :
    ∃ n, Head d g t n ∧ Join a n := by
  have ok := v.foundation.ready
  cases infer ok.toBasis ok.schema w t with
  | no bad => exact False.elim (bad ⟨_,j⟩)
  | yes A f ty =>
    obtain ⟨p,z⟩ := reaches (typeSN ok.toBasis w ty)
    have typed := f.conv (.joined p.join)
    exact ⟨_,⟨w,typed,stableOfSettled z⟩,uniqueByNames ok.names j typed⟩

private theorem termNormal (v : Built d) (w : Formed d g) (ty : TypeOf d g a) :
    ∃ n, Normal d g a n ∧ Join a n := by
  obtain ⟨p,z⟩ := reaches (typeSN v.foundation.ready.toBasis w ty)
  exact ⟨_,⟨w,ty,p,stableOfSettled z⟩,p.join⟩

private theorem stablePi {n k} (h : Join (.pi k b a t) n) (st : StableForm n) :
    ∃ x y, n = .pi k b x y := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨x,y,eq,_,_⟩ := l.pi
  exact ⟨x,y,(st r).trans eq⟩

private theorem stableSigma {n c} (h : Join (.sigma b c a t) n) (st : StableForm n) :
    ∃ x y, n = .sigma b c x y := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨x,y,eq,_,_⟩ := l.sigma
  exact ⟨x,y,(st r).trans eq⟩

private theorem Entries.position {fs es a i} (v : Entries fs es) :
    ∀ n, (a,i) ∈ es.zipIdx n → (es.zipIdx n).find? (fun z => z.1.name == a.name) = some (a,i) := by
  induction es with
  | nil => intro _ h; simp at h
  | cons b es ih =>
    intro n h
    rw [List.zipIdx_cons] at h ⊢
    rcases List.mem_cons.mp h with e|h
    · cases e; simp
    · have old : a ∈ es := (List.mem_zipIdx h).2.2 ▸ List.getElem_mem _
      have ne : b.name ≠ a.name := fun e => v.2.1 a old e.symm
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih v.1 _ h

private theorem famArgs {key xs} (j : Judges d g (.fam key xs) a) :
    ∃ f, family d key = .ok f ∧ Inst d g [] (f.indices.map Binder.index) xs := by
  generalize eq : Expr.fam key xs = t at j
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | conv _ _ ih => exact ih eq
  | fam f i _ => cases eq; exact ⟨_,f,i⟩
  | _ => first | trivial | contradiction

private theorem freeOf {g} (h : Capture g u) : FreeCapture g u :=
  fun i => h _ _ (List.getElem?_eq_getElem i.isLt)

/-- The checker's own bill exists, and lies below every account. -/
def Priced (d : Env) (g : Ctx) (t : Expr) :=
  (∃ u, Allow d g false t u) ∧ ∀ {u}, Spends d g t u → ∃ w, Allow d g true t w ∧ Within w u

private theorem Priced.free (all : ∀ live, Allow d g live t UK3.zero)
    (only : ∀ {u}, Spends d g t u → u = UK3.zero) : Priced d g t :=
  ⟨⟨_,all _⟩,fun s => by rw [only s]; exact ⟨_,all _,Usage.self _⟩⟩

private theorem Priced.arg {x : Expr} (p : Priced d g x) (b : Mode)
    (pay : b.consumes = true → Spends d g x u) :
    ∃ v, Allow d g (true && b.consumes) x v ∧ Within (times b.weight v) (times b.weight u) := by
  cases b with
  | index =>
    obtain ⟨v,h⟩ := p.1
    refine ⟨v,h,?_⟩
    have z : ∀ w, times Mode.index.weight w = UK3.zero := fun w => funext fun _ => YutaUsage.Rig.zm _
    rw [z,z]; exact Usage.self _
  | pass =>
    obtain ⟨v,h,k⟩ := p.2 (pay rfl)
    exact ⟨v,h,Usage.scale _ k⟩

private theorem Priced.args {seen bs xs} (i : Inst d g seen bs xs)
    (ih : ∀ x ∈ xs, ∀ a, Judges d g x a → Priced d g x) :
    (∃ u, actual false (bs.map Binder.mode) xs (fun x _ b => Allow d g b x) u) ∧
    ∀ {u}, Actuals d g (bs.map Binder.mode) xs u →
      ∃ w, actual true (bs.map Binder.mode) xs (fun x _ b => Allow d g b x) w ∧ Within w u := by
  induction bs generalizing seen xs with
  | nil =>
    cases i
    exact ⟨⟨_,rfl⟩,fun s => by cases s; exact ⟨_,rfl,Usage.self _⟩⟩
  | cons b bs rec =>
    cases i with
    | cons hd tl =>
      have here := ih _ (List.mem_cons_self ..) _ hd
      have rest := rec tl fun y m => ih y (List.mem_cons_of_mem _ m)
      constructor
      · obtain ⟨_,p⟩ := here.1
        obtain ⟨_,q⟩ := rest.1
        exact ⟨_,_,p,_,q,rfl⟩
      · intro u s
        cases s with
        | cons pay more =>
          obtain ⟨_,p,k⟩ := here.arg b.mode pay
          obtain ⟨_,q,l⟩ := rest.2 more
          exact ⟨_,⟨_,p,_,q,rfl⟩,Usage.add k l⟩

private theorem Priced.arms {key m rs p bs} (ms : Methods d g key m (rs.zip (p.zip bs)))
    (lp : p.length = rs.length) (lb : bs.length = rs.length)
    (ih : ∀ x ∈ bs, ∀ a, Judges d g x a → Priced d g x) :
    (∃ ps, arms key m false rs p bs (fun x _ b => Allow d g b x) ps) ∧
    ∀ {qs}, Alternatives d g key (rs.zip (p.zip bs)) qs →
      ∃ ps, arms key m true rs p bs (fun x _ b => Allow d g b x) ps ∧ Usage.Lighter (bills ps) qs := by
  induction rs generalizing p bs with
  | nil =>
    cases p <;> simp at lp
    cases bs <;> simp at lb
    exact ⟨⟨_,rfl⟩,fun s => by cases s; exact ⟨_,rfl,.nil⟩⟩
  | cons r rs rec =>
    obtain ⟨r,j⟩ := r
    cases p <;> simp at lp
    cases bs <;> simp at lb
    cases ms with
    | branch sc hd tl =>
      have here := ih _ (List.mem_cons_self ..) _ hd
      have rest := rec tl lp lb fun y m => ih y (List.mem_cons_of_mem _ m)
      constructor
      · obtain ⟨_,p⟩ := here.1
        obtain ⟨_,q⟩ := rest.1
        rw [Total.arms,sc]
        exact ⟨_,_,rfl,_,p,_,q,rfl⟩
      · intro qs s
        cases s with
        | branch other pay more =>
          obtain ⟨_,p,k⟩ := here.2 pay
          obtain ⟨_,q,l⟩ := rest.2 more
          rw [Total.arms,sc]
          refine ⟨_,⟨_,rfl,_,p,_,q,rfl⟩,?_⟩
          rw [sameRec (built other).1 (built sc).1 rfl]
          exact .cons k l

theorem Clean.price (v : Built d) (x : Clean d t) :
    ∀ {g a}, Formed d g → Judges d g t a → Priced d g t := by
  have names := v.foundation.names
  have sig := signature v.foundation.scopeOK
  induction x with
  | var =>
    intro g a w j
    obtain ⟨_,s⟩ := needs j
    refine ⟨?_,fun p => ?_⟩
    · rw [Allow]; exact ⟨_,by rw [s]; rfl,rfl⟩
    · cases p; exact ⟨_,by rw [Allow]; exact ⟨by rw [s]; rfl,rfl⟩,Usage.self _⟩
  | @global key =>
    intro g a w j
    have named : ∀ {e i}, (e,i) ∈ d.globals.zipIdx → e.name = key → ∀ live,
        Allow d g live (.global key) (delta (g.length+i)) := by
      intro e i mem name live
      subst name
      rw [Allow]; exact ⟨_,v.2.position 0 mem,rfl⟩
    constructor
    · obtain ⟨i,e,mem,name⟩ : ∃ i e, (e,i) ∈ d.globals.zipIdx ∧ e.name = key := by
        clear named w
        generalize eq : Expr.global key = t at j
        induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
            (motive_3 := fun _ _ _ _ _ => True) with
        | conv _ _ ih => exact ih eq
        | global m n => cases eq; exact ⟨_,_,m,n⟩
        | _ => first | trivial | contradiction
      exact ⟨_,named mem name false⟩
    · intro u s
      cases s with
      | global mem name => exact ⟨_,named mem name true,Usage.self _⟩
  | univ =>
    intro g a w j
    refine ⟨⟨_,by rw [Allow]; rfl⟩,fun p => ?_⟩
    cases p; exact ⟨_,by rw [Allow]; rfl,Usage.self _⟩
  | pi m _ _ i k | sigma m _ _ _ i k =>
    intro g a w j
    obtain ⟨⟨_,l⟩,_,r⟩ := needs j
    have f := m.recover v w ⟨_,l⟩
    obtain ⟨_,p⟩ := (i w l).1
    obtain ⟨_,q⟩ := (k (.cons w l) r).1
    refine .free (fun live => ?_) fun s => by cases s; rfl
    rw [Allow]
    first | exact ⟨f,_,p,_,q,rfl⟩
          | exact ⟨f,Permit.recover (by assumption) v (.cons w l) ⟨_,r⟩,_,p,_,q,rfl⟩
  | lam m _ _ i k =>
    intro g a w j
    obtain ⟨⟨_,l⟩,_,r⟩ := needs j
    have f := m.recover v w ⟨_,l⟩
    obtain ⟨_,p⟩ := (i w l).1
    have body := k (.cons w l) r
    constructor
    · obtain ⟨_,q⟩ := body.1
      exact ⟨_,by rw [Allow]; exact ⟨f,_,p,_,q,fun z => by contradiction,rfl⟩⟩
    · intro u s
      cases s with
      | lam use close cap =>
        obtain ⟨_,q,b⟩ := body.2 use
        exact ⟨_,by
          rw [Allow]
          exact ⟨f,_,p,_,q,fun _ => ⟨Usage.fits b 0 close,
            fun e => freeOf (Usage.cap (Usage.down b) (cap e))⟩,rfl⟩,Usage.down b⟩
  | app _ _ i k =>
    intro g a w j
    obtain ⟨_,b,_,_,f,y⟩ := needs j
    obtain ⟨_,h,e⟩ := typeHead v w f
    obtain ⟨_,_,rfl⟩ := stablePi e h.2.2
    have l := i w f
    have r := k w y
    constructor
    · obtain ⟨_,p⟩ := l.1
      obtain ⟨_,q⟩ := r.1
      exact ⟨_,by rw [Allow]; exact ⟨_,h,_,p,_,q,rfl⟩⟩
    · intro u s
      cases s with
      | app fn view fs xs =>
        obtain ⟨_,eq,_,_⟩ := ((uniqueByNames names f fn).trans view.meaning).pi
        cases eq
        cases xs with
        | cons pay rest =>
          cases rest
          obtain ⟨_,p,c⟩ := l.2 fs
          obtain ⟨_,q,z⟩ := r.arg b pay
          exact ⟨_,by rw [Allow]; exact ⟨_,h,_,p,_,q,rfl⟩,Usage.add c (Usage.add z (Usage.self _))⟩
  | pack _ _ _ i k l =>
    intro g a w j
    obtain ⟨⟨_,s⟩,b,c,_,_,e,jx,jy⟩ := packNeeds ⟨_,j⟩
    obtain ⟨_,h,z⟩ := termNormal v w ⟨_,s⟩
    obtain ⟨_,_,rfl⟩ := stableSigma (e.symm.trans z) h.2.2.2
    obtain ⟨_,o⟩ := (i w s).1
    have x := k w jx
    have y := l w jy
    constructor
    · obtain ⟨_,p⟩ := x.1
      obtain ⟨_,q⟩ := y.1
      exact ⟨_,by rw [Allow]; exact ⟨_,h,_,o,_,p,_,q,rfl⟩⟩
    · intro u use
      cases use with
      | pack view pays =>
        obtain ⟨rfl,rfl,_,_⟩ := (view.meaning.symm.trans e).sigma
        cases pays with
        | cons px more =>
          cases more with
          | cons py rest =>
            cases rest
            obtain ⟨_,p,m⟩ := x.arg _ px
            obtain ⟨_,q,n⟩ := y.arg _ py
            exact ⟨_,by rw [Allow]; exact ⟨_,h,_,o,_,p,_,q,rfl⟩,
              Usage.add m (Usage.add n (Usage.self _))⟩
  | split _ _ _ i k l =>
    intro g a w j
    obtain ⟨T,b,c,A,B,jx,e,⟨_,jm⟩,jt⟩ := needs j
    obtain ⟨_,h,z⟩ := typeHead v w jx
    obtain ⟨A',B',rfl⟩ := stableSigma (e.symm.trans z) h.2.2
    obtain ⟨_,_,ea,eb⟩ := (e.symm.trans z).sigma
    have basis := v.foundation.ready.toBasis
    have ty : TypeOf d g (.sigma b c A' B') := by
      cases infer basis v.foundation.ready.schema w _ with
      | no bad => exact False.elim (bad ⟨_,jx⟩)
      | yes X f u =>
        obtain ⟨p,s⟩ := reaches (typeSN basis w u)
        obtain ⟨_,l,r⟩ := (uniqueByNames names h.2.1 f).trans p.join
        have same := (h.2.2 l).trans (stableOfSettled s r).symm
        rw [same]; exact stepType basis u p
    obtain ⟨⟨_,ja⟩,⟨_,jb⟩⟩ := needs ty.choose_spec
    obtain ⟨_,jp⟩ := ty
    have x := i w jx
    obtain ⟨_,m⟩ := (k (.cons w jp) (changeDomain sig z jm)).1
    have t := l (.cons (.cons w ja) jb) (changeTwo sig ea eb jt)
    constructor
    · obtain ⟨_,p⟩ := x.1
      obtain ⟨_,q⟩ := t.1
      exact ⟨_,by rw [Allow]; exact ⟨_,h,_,p,_,m,_,q,fun z => by contradiction,rfl⟩⟩
    · intro u use
      cases use with
      | split other view val body c1 c0 =>
        obtain ⟨rfl,rfl,fa,fb⟩ := (view.meaning.symm.trans
          ((uniqueByNames names other jx).trans z)).sigma
        obtain ⟨_,p,r⟩ := x.2 val
        obtain ⟨_,q,s⟩ := t.2 (Usage.changeTwo sig fa fb body)
        exact ⟨_,by
          rw [Allow]
          exact ⟨_,h,_,p,_,m,_,q,fun _ => ⟨Usage.fits s 1 c1,Usage.fits s 0 c0⟩,rfl⟩,
          Usage.add r (Usage.down (Usage.down s))⟩
  | fam _ i =>
    intro g a w j
    obtain ⟨f,found,args⟩ := famArgs j
    obtain ⟨_,p⟩ := (Priced.args args fun x m _ j => i x m w j).1
    refine .free (fun live => ?_) fun s => by cases s; rfl
    rw [Allow,found]
    exact ⟨_,rfl,_,by simpa only [List.map_map,Function.comp_def,Binder.index] using p,rfl⟩
  | intro _ i =>
    intro g a w j
    obtain ⟨f,row,found,tag,args,_⟩ := j.shape
    have xs := Priced.args args fun x m _ j => i x m w j
    constructor
    · obtain ⟨_,p⟩ := xs.1
      exact ⟨_,by rw [Allow,found]; exact ⟨_,rfl,_,tag,p⟩⟩
    · intro u s
      cases s with
      | intro other at_ pays =>
        rw [found] at other; cases other
        rw [tag] at at_; cases at_
        obtain ⟨_,p,k⟩ := xs.2 pays
        exact ⟨_,by rw [Allow,found]; exact ⟨_,rfl,_,tag,p⟩,k⟩
  | elim _ _ _ i k l =>
    intro g a w j
    obtain ⟨f,_,el,jx⟩ := j.elimInfo
    obtain ⟨_,o⟩ := (i w el.motive.choose_spec).1
    have x := l w jx
    have bs := Priced.arms el.methods (by simpa using el.routes) (by simpa using el.arms)
      fun x m _ j => k x m w j
    constructor
    · obtain ⟨_,p⟩ := x.1
      obtain ⟨_,q⟩ := bs.1
      exact ⟨_,by rw [Allow,el.found]; exact ⟨_,rfl,⟨el.routes,el.arms⟩,_,o,_,p,_,q,rfl⟩⟩
    · intro u s
      cases s with
      | elim other _ _ val alts bill =>
        rw [el.found] at other; cases other
        obtain ⟨_,p,m⟩ := x.2 val
        obtain ⟨_,q,n⟩ := bs.2 alts
        exact ⟨_,by rw [Allow,el.found]; exact ⟨_,rfl,⟨el.routes,el.arms⟩,_,o,_,p,_,q,rfl⟩,
          Usage.add m (chargeLeast (n.bill bill))⟩

/-- For a term with justified marks, having an account within the budget and
being admitted by the checker are the same. -/
theorem account_iff (v : Built d) (w : Formed d g) :
    (∃ u, Unified d g t a u ∧ InBudget (resources d g) u) ↔
      Clean d t ∧ ∃ u, Account d g t a u := by
  constructor
  · rintro ⟨u,j,b⟩; exact ⟨cleanOf j.project.2,u,initial j b⟩
  · rintro ⟨c,u,j,s,b⟩
    obtain ⟨z,p,k⟩ := (c.price v w j).2 s
    exact ⟨z,fuse j p,k.budget b⟩

theorem unifiedReduction (v : Built d) (w : Formed d g)
    (j : Unified d g t a u) (budget : InBudget (resources d g) u) (p : Star t r) :
    ∃ z, Unified d g r a z ∧ InBudget (resources d g) z ∧ Within z u := by
  obtain ⟨z,⟨ty,s,bud⟩,k⟩ := preserve v (initial j budget) p
  obtain ⟨y,q,l⟩ := (((cleanOf j.project.2).reduce p).price v w ty).2 s
  exact ⟨y,fuse ty q,l.budget bud,Usage.trans l k⟩

/-- Every reduct of an accepted term is accepted. -/
theorem readmission {q : Request} (ok : accepts d q t = true)
    (p : Star t r) : accepts d q r = true := by
  obtain ⟨v,w,a,f,m,_,j,bud⟩ := (accepts_unified ..).mp ok
  obtain ⟨_,z,b,_⟩ := unifiedReduction v w j bud p
  exact (accepts_unified ..).mpr ⟨v,w,a,f,m,_,z,b⟩

theorem unifiedSubstitution (v : Built d) (w : Formed d h)
    (j : Unified d g t a u) {s F} (xs : Assignment d s g h F)
    (images : ∀ i, Clean d (s i)) :
    ∃ z, Unified d h (run s t) (run s a) z ∧ Within z (F u) := by
  have sig := signature v.foundation.scopeOK
  have ty := substitution sig j.project.1 xs.1
  have used := spendSub sig (spends j.project.2) xs
  obtain ⟨z,p,k⟩ := (((cleanOf j.project.2).sub images).price v w ty).2 used
  exact ⟨z,fuse ty p,k⟩

/-! ## Filling holes needs no second check -/

private theorem frameEach {b} (f : FrameOK d g) (m : b ∈ g) : Permit d b.mode b.ty ∧ Clean d b.ty := by
  induction g with
  | nil => contradiction
  | cons c g ih =>
    obtain ⟨rest,s,_,p⟩ := f
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨permitOf s,cleanOf p⟩
    · exact ih rest m

private theorem frameOf (v : Built d) (w : Formed d g)
    (each : ∀ b ∈ g, Permit d b.mode b.ty ∧ Clean d b.ty) : FrameOK d g := by
  induction w with
  | nil => trivial
  | cons w j ih =>
    obtain ⟨p,c⟩ := each _ (List.mem_cons_self ..)
    exact ⟨ih fun _ m => each _ (List.mem_cons_of_mem _ m),p.recover v w ⟨_,j⟩,(c.price v w j).1⟩

/-- A request accepted with holes is accepted after filling them, by the
conditions of `Filled`, `Marks` and the budget alone. The source environment
may contain holes, so it is not asked to be `Built`. -/
theorem RequestOK.fill {e : Env} {abs : String → Bool} {θ : SigMap} {vs : List Uses} {q : Request}
    (v : Built e) (w : Filled d e abs d.globals θ vs) (m : Marks d e θ)
    (ok : RequestOK d q t) (at_ : UK3.avoids abs t = true) (aa : UK3.avoids abs q.expected = true)
    (ag : ∀ b ∈ q.ctx, UK3.avoids abs b.ty = true)
    (pays : ∀ u, InBudget (resources d q.ctx) u →
      InBudget (resources e (q.ctx.map θ.binder)) (besides (wire vs) q.ctx.length u)) :
    RequestOK e ⟨q.ctx.map θ.binder,θ.act q.expected⟩ (θ.act t) := by
  obtain ⟨g,a⟩ := q
  obtain ⟨wf,⟨l,ty⟩,j,frame,⟨_,pa⟩,u,pt,b⟩ := ok
  simp only at wf ty j frame pa pt b aa ag pays ⊢
  have sig := signature v.foundation.scopeOK
  have wf' : Formed e (g.map θ.binder) := by
    clear ty j frame pa pt b pays
    induction wf with
    | nil => exact .nil
    | cons _ h ih =>
      exact .cons (ih fun _ m => ag _ (List.mem_cons_of_mem _ m))
        (by simpa only [SigMap.act,SigMap.binder] using w.morphism.typed sig h (ag _ (List.mem_cons_self ..)))
  have ty' : Judges e (g.map θ.binder) (θ.act a) (.univ l) := by
    simpa only [SigMap.act] using w.morphism.typed sig ty aa
  obtain ⟨j',s'⟩ := w.preserves sig j (spends pt) at_ (Usage.upperBudget b)
  have act : ∀ {x}, Clean d x → Clean e (θ.act x) := fun c => by
    simpa only [idRun,id_eq] using c.move (s := .var) m fun _ => .var
  obtain ⟨_,p,k⟩ := ((act (cleanOf pt)).price v wf' j').2 s'
  refine ⟨wf',⟨l,ty'⟩,j',frameOf v wf' ?_,((act (cleanOf pa)).price v wf' ty').1,_,p,k.budget (pays _ b)⟩
  intro b mem
  change b ∈ g.map θ.binder at mem
  obtain ⟨c,here,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,y⟩ := frameEach frame here
  exact ⟨x.act m,act y⟩

/-- `Marks.data` cannot be dropped: filling a hidden copyable type by one that
is not copyable makes a justified mark unjustified. -/
theorem marksNeeded : ∃ (d e : Env) (θ : SigMap) (a : Expr), θ.Closed ∧
    Permit d (.pass .reuse) a ∧ ¬ Permit e (.pass .reuse) (θ.act a) := by
  refine ⟨{data := ["S"]},{},{},.fam "S" [],fun _ _ => runGlobal _ _,?_,?_⟩
  · exact fun _ => ⟨_,.refl _,List.mem_cons_self ..⟩
  · intro h
    obtain ⟨n,⟨m,l,r⟩,x⟩ := h rfl
    have keep : ∀ {t m}, Star t m → t = .fam "S" [] → m = .fam "S" [] := by
      intro t m p
      induction p with
      | refl => exact id
      | cons s _ ih => intro e; subst e; cases s with | fam xs => cases xs; exact ih rfl
    have e := keep l (by simp [SigMap.act])
    subst e
    have down : ∀ {t m}, Star t m → Shareable [] t → Shareable [] m := by
      intro t m p
      induction p with
      | refl => exact id
      | cons s _ ih => exact fun x => ih (shareStep x s)
    have bad := down r x
    contradiction

#print axioms RequestOK.fill
#print axioms account_iff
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
    (v : Built d) (w : Formed d g) (j : Unified d g t a u)
    (budget : InBudget (resources d g) (plus u extra)) (p : Star t r) :
    ∃ z, Unified d g r a z ∧ PreservesClients u z ∧
      ∀ rest, InBudget (resources d g) (plus u rest) → InBudget (resources d g) (plus z rest) := by
  obtain ⟨z,ty,s,k,_⟩ := allAccounts v j budget p
  obtain ⟨y,q,l⟩ := (((cleanOf j.project.2).reduce p).price v w ty).2 s
  have all := Usage.trans l (within_iff_clients.mpr k)
  exact ⟨y,fuse ty q,within_iff_clients.mp all,fun rest => (Usage.add all (Usage.self rest)).budget⟩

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
