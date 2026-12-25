import research.UK3.Fuel
import research.UK3.Reduction

-- One-step reduction in any position, strong normalization, and the link
-- from strong normalization to the actual normalizer UK2.norm.
namespace UK3
open UK2 Expr

inductive Red : Expr → Expr → Prop where
  | beta : Red (.app (.lam k b a t) x) (UK2.subst [x] t)
  | pair : Red (.split (.pack s x y) m t) (UK2.subst [y,x] t)
  | iota : bs[j]? = some b → p[j]? = some bits → bits.length = xs.length →
      Red (.elim key p m bs (.intro key j xs)) (apps b (inputs key p m bs xs bits))
  | piL : Red a a' → Red (.pi k b a t) (.pi k b a' t)
  | piR : Red t t' → Red (.pi k b a t) (.pi k b a t')
  | lamL : Red a a' → Red (.lam k b a t) (.lam k b a' t)
  | lamR : Red t t' → Red (.lam k b a t) (.lam k b a t')
  | sigmaL : Red a a' → Red (.sigma b c a t) (.sigma b c a' t)
  | sigmaR : Red t t' → Red (.sigma b c a t) (.sigma b c a t')
  | appL : Red f f' → Red (.app f x) (.app f' x)
  | appR : Red x x' → Red (.app f x) (.app f x')
  | packS : Red s s' → Red (.pack s x y) (.pack s' x y)
  | packL : Red x x' → Red (.pack s x y) (.pack s x' y)
  | packR : Red y y' → Red (.pack s x y) (.pack s x y')
  | splitX : Red x x' → Red (.split x m t) (.split x' m t)
  | splitM : Red m m' → Red (.split x m t) (.split x m' t)
  | splitT : Red t t' → Red (.split x m t) (.split x m t')
  | fam : Red x x' → Red (.fam key (l ++ x::r)) (.fam key (l ++ x'::r))
  | intro : Red x x' → Red (.intro key j (l ++ x::r)) (.intro key j (l ++ x'::r))
  | elimM : Red m m' → Red (.elim key p m bs x) (.elim key p m' bs x)
  | elimB : Red b b' → Red (.elim key p m (l ++ b::r) x) (.elim key p m (l ++ b'::r) x)
  | elimX : Red x x' → Red (.elim key p m bs x) (.elim key p m bs x')

inductive Reds : Expr → Expr → Prop where
  | refl : Reds t t
  | cons : Red t u → Reds u w → Reds t w

theorem Reds.trans {a b c} (p : Reds a b) (q : Reds b c) : Reds a c := by
  induction p with
  | refl => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem Reds.one {a b} (h : Red a b) : Reds a b := .cons h .refl

theorem Reds.map {a b} (p : Reds a b) (f : Expr → Expr)
    (h : ∀ {u v}, Red u v → Red (f u) (f v)) : Reds (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | cons r _ ih => exact .cons (h r) ih

theorem Pars.at {x x' : Expr} (h : Par x x') (l r : List Expr) :
    Pars (l ++ x::r) (l ++ x'::r) := by
  induction l with
  | nil => exact .cons h (.same _)
  | cons _ _ ih => exact .cons (.same _) ih

theorem Red.par {t u} (h : Red t u) : Par t u := by
  induction h with
  | beta => exact .beta (.same _) (.same _)
  | pair => exact .pair (.same _) (.same _) (.same _)
  | iota a b c => exact .iota (.same _) (.same _) (.same _) a b c
  | fam _ ih => exact .fam (Pars.at ih _ _)
  | intro _ ih => exact .intro (Pars.at ih _ _)
  | elimB _ ih => exact .elim (.same _) (Pars.at ih _ _) (.same _)
  | _ => constructor <;> first | assumption | exact Par.same _ | exact Pars.same _

theorem Reds.star {t u} (h : Reds t u) : Star t u := by
  induction h with
  | refl => exact .refl
  | cons r _ ih => exact .cons r.par ih

-- A pointwise family of reductions under a list context.
def RedsL (xs ys : List Expr) := ∀ (F : List Expr → Expr),
  (∀ {l x x' r}, Red x x' → Red (F (l ++ x::r)) (F (l ++ x'::r))) → Reds (F xs) (F ys)

theorem RedsL.cons {x y xs ys} (h : Reds x y) (t : RedsL xs ys) : RedsL (x::xs) (y::ys) := by
  intro F k
  exact (h.map (fun w => F (w::xs)) (fun r => k (l := []) r)).trans
    (t (fun ws => F (y::ws)) (fun {l _ _ _} r => k (l := y::l) r))

theorem Par.reds {t u} (h : Par t u) : Reds t u := by
  induction h using Par.rec (motive_2 := fun xs ys _ => RedsL xs ys) with
  | univ | var | global => exact .refl
  | nil => intro _ _; exact .refl
  | cons _ _ a b => exact .cons a b
  | pi _ _ a b => exact (a.map (fun w => .pi _ _ w _) .piL).trans (b.map (fun w => .pi _ _ _ w) .piR)
  | sigma _ _ a b =>
    exact (a.map (fun w => .sigma _ _ w _) .sigmaL).trans (b.map (fun w => .sigma _ _ _ w) .sigmaR)
  | lam _ _ a b => exact (a.map (fun w => .lam _ _ w _) .lamL).trans (b.map (fun w => .lam _ _ _ w) .lamR)
  | app _ _ a b => exact (a.map (fun w => .app w _) .appL).trans (b.map (fun w => .app _ w) .appR)
  | pack _ _ _ a b c =>
    exact ((a.map (fun w => .pack w _ _) .packS).trans (b.map (fun w => .pack _ w _) .packL)).trans
      (c.map (fun w => .pack _ _ w) .packR)
  | split _ _ _ a b c =>
    exact ((a.map (fun w => .split w _ _) .splitX).trans (b.map (fun w => .split _ w _) .splitM)).trans
      (c.map (fun w => .split _ _ w) .splitT)
  | fam _ a => exact a (.fam _) .fam
  | intro _ a => exact a (.intro _ _) .intro
  | elim _ _ _ a b c =>
    exact ((a.map (fun w => .elim _ _ w _ _) .elimM).trans (b (fun w => .elim _ _ _ w _) .elimB)).trans
      (c.map (fun w => .elim _ _ _ _ w) .elimX)
  | beta _ _ a b =>
    exact ((a.map (fun w => .app (.lam _ _ _ w) _) (fun h => .appL (.lamR h))).trans
      (b.map (fun w => .app _ w) .appR)).trans (.one .beta)
  | pair _ _ _ a b c =>
    exact (((a.map (fun w => .split (.pack _ _ _) _ w) .splitT).trans
      (b.map (fun w => .split (.pack _ w _) _ _) (fun h => .splitX (.packL h)))).trans
      (c.map (fun w => .split (.pack _ _ w) _ _) (fun h => .splitX (.packR h)))).trans (.one .pair)
  | iota _ _ _ e f g a b c =>
    exact (((a.map (fun w => .elim _ _ w _ _) .elimM).trans (b (fun w => .elim _ _ _ w _) .elimB)).trans
      (c (fun w => .elim _ _ _ _ (.intro _ _ w)) (fun h => .elimX (.intro h)))).trans (.one (.iota e f g))

theorem Star.reds {t u} (h : Star t u) : Reds t u := by
  induction h with
  | refl => exact .refl
  | cons r _ ih => exact r.reds.trans ih

theorem runAt (s : Sub) (l : List Expr) (x : Expr) (r : List Expr) :
    (l ++ x::r).map (run s) = l.map (run s) ++ run s x :: r.map (run s) := by simp

theorem Red.run {t u} (h : Red t u) (s : Sub) : Red (run s t) (run s u) := by
  induction h generalizing s with
  | beta => simp only [runApp,runLam,runSub,List.map_cons,List.map_nil]; exact .beta
  | pair => simp only [runSplit,runPack,runSub,List.map_cons,List.map_nil]; exact .pair
  | iota a b c =>
    simp only [runElim,runIntro,runApps,runInputs]
    exact .iota (by simp [a]) b (by simpa using c)
  | fam _ ih => simp only [runFam,runAt]; exact .fam (ih s)
  | intro _ ih => simp only [runIntro,runAt]; exact .intro (ih s)
  | elimB _ ih => simp only [runElim,runAt]; exact .elimB (ih s)
  | _ =>
    simp only [runPi,runLam,runSigma,runSplit,runApp,runPack,runElim]
    constructor
    solve_by_elim

-- Strong normalization: every reduction sequence is finite.
abbrev SN (t : Expr) := Acc (fun u t => Red t u) t

theorem SN.red {t u} (h : SN t) (r : Red t u) : SN u := h.inv r
theorem SN.reds {t u} (h : SN t) (r : Reds t u) : SN u := by
  induction r with
  | refl => exact h
  | cons a _ ih => exact ih (h.red a)

-- Reflection along any map that preserves single steps.
theorem SN.reflect {t} (f : Expr → Expr) (k : ∀ {u v}, Red u v → Red (f u) (f v))
    (h : SN (f t)) : SN t := by
  generalize e : f t = w at h
  induction h generalizing t with
  | intro w _ ih => subst e; exact .intro _ fun u r => ih _ (k r) rfl

inductive Child : Expr → Expr → Prop where
  | piL : Child a (.pi k b a t)
  | piR : Child t (.pi k b a t)
  | lamL : Child a (.lam k b a t)
  | lamR : Child t (.lam k b a t)
  | sigmaL : Child a (.sigma b c a t)
  | sigmaR : Child t (.sigma b c a t)
  | appL : Child f (.app f x)
  | appR : Child x (.app f x)
  | packS : Child s (.pack s x y)
  | packL : Child x (.pack s x y)
  | packR : Child y (.pack s x y)
  | splitX : Child x (.split x m t)
  | splitM : Child m (.split x m t)
  | splitT : Child t (.split x m t)
  | fam : x ∈ xs → Child x (.fam key xs)
  | intro : x ∈ xs → Child x (.intro key j xs)
  | elimM : Child m (.elim key p m bs x)
  | elimB : b ∈ bs → Child b (.elim key p m bs x)
  | elimX : Child x (.elim key p m bs x)

theorem Child.red {s t s'} (c : Child s t) (r : Red s s') : ∃ t', Red t t' ∧ Child s' t' := by
  cases c with
  | piL => exact ⟨_,.piL r,.piL⟩
  | piR => exact ⟨_,.piR r,.piR⟩
  | lamL => exact ⟨_,.lamL r,.lamL⟩
  | lamR => exact ⟨_,.lamR r,.lamR⟩
  | sigmaL => exact ⟨_,.sigmaL r,.sigmaL⟩
  | sigmaR => exact ⟨_,.sigmaR r,.sigmaR⟩
  | appL => exact ⟨_,.appL r,.appL⟩
  | appR => exact ⟨_,.appR r,.appR⟩
  | packS => exact ⟨_,.packS r,.packS⟩
  | packL => exact ⟨_,.packL r,.packL⟩
  | packR => exact ⟨_,.packR r,.packR⟩
  | splitX => exact ⟨_,.splitX r,.splitX⟩
  | splitM => exact ⟨_,.splitM r,.splitM⟩
  | splitT => exact ⟨_,.splitT r,.splitT⟩
  | elimM => exact ⟨_,.elimM r,.elimM⟩
  | elimX => exact ⟨_,.elimX r,.elimX⟩
  | fam m => obtain ⟨_,_,rfl⟩ := List.append_of_mem m; exact ⟨_,.fam r,.fam (by simp)⟩
  | intro m => obtain ⟨_,_,rfl⟩ := List.append_of_mem m; exact ⟨_,.intro r,.intro (by simp)⟩
  | elimB m => obtain ⟨_,_,rfl⟩ := List.append_of_mem m; exact ⟨_,.elimB r,.elimB (by simp)⟩

theorem SN.child {s t} (h : SN t) (c : Child s t) : SN s := by
  induction h generalizing s with
  | intro t _ ih =>
    refine .intro _ fun u r => ?_
    obtain ⟨_,a,b⟩ := c.red r
    exact ih _ a b

theorem childWF : WellFounded Child := by
  refine ⟨fun t => ?_⟩
  induction t using Expr.rec (motive_2 := fun xs => ∀ x ∈ xs, Acc Child x) with
  | nil => rename_i h; cases h
  | cons _ _ a b => rename_i h; cases h with
    | head => exact a
    | tail _ h => exact b _ h
  | _ => refine .intro _ fun s c => ?_; cases c <;> first | assumption | solve_by_elim

-- Descend either by a reduction or into a direct subterm.
def Below (u t : Expr) := Red t u ∨ Child u t

theorem deepRed {s t} (c : Relation.TransGen Child s t) {s'} (r : Red s s') :
    ∃ t', Red t t' ∧ Relation.TransGen Child s' t' := by
  induction c with
  | single c => obtain ⟨_,a,b⟩ := c.red r; exact ⟨_,a,.single b⟩
  | tail _ c k => obtain ⟨_,a,b⟩ := k; obtain ⟨_,p,q⟩ := c.red a; exact ⟨_,p,.tail b q⟩

theorem SN.below {t} (h : SN t) : Acc Below t := by
  induction h with
  | intro t _ ih =>
    -- Everything beneath t, found by walking down through children.
    suffices H : ∀ s, (s = t ∨ Relation.TransGen Child s t) → Acc Below s from H t (.inl rfl)
    have down : ∀ {s u}, Relation.TransGen Child s u → Acc Below u → Acc Below s := by
      intro s u c
      induction c with
      | single c => exact fun h => h.inv (.inr c)
      | tail _ c k => exact fun h => k (h.inv (.inr c))
    intro s
    induction s using childWF.induction with
    | h s rec =>
      intro pos
      refine .intro _ fun u b => ?_
      rcases b with r | c
      · rcases pos with rfl | q
        · exact ih _ r
        · obtain ⟨_,a,b⟩ := deepRed q r; exact down b (ih _ a)
      · refine rec u c (.inr ?_)
        rcases pos with rfl | q
        · exact .single c
        · exact Relation.TransGen.trans (.single c) q

theorem headRed {t u} (h : step t = some u) : Red t u := by
  cases t <;> try contradiction
  case app f x => cases f <;> try contradiction
                  cases h; exact .beta
  case split x m t => cases x <;> try contradiction
                      cases h; exact .pair
  case elim key p m bs x =>
    cases x <;> try contradiction
    case intro k j xs =>
      by_cases e : key = k
      · subst k
        cases a : bs[j]? with
        | none => simp [step,guard,a] at h
        | some b =>
          cases r : p[j]? with
          | none => simp [step,guard,a,r] at h
          | some bits =>
            by_cases len : bits.length = xs.length
            · rw [dispatch a r len] at h
              cases h; exact .iota a r len
            · simp [step,guard,a,r,len] at h; contradiction
      · simp [step,guard,e] at h; contradiction

-- The normalizer returns an answer at some finite budget.
def Halts (t : Expr) := ∃ b u, norm b t = .ok u

theorem haltsAll {xs : List Expr} (h : ∀ x ∈ xs, Halts x) : ∃ b ys, xs.mapM (norm b) = .ok ys := by
  suffices H : ∃ b ys, ∀ n ≥ b, xs.mapM (norm n) = .ok ys by
    obtain ⟨b,ys,h⟩ := H; exact ⟨b,ys,h b (Nat.le_refl _)⟩
  induction xs with
  | nil => exact ⟨0,[],fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨i,y,p⟩ := h x (List.mem_cons_self ..)
    obtain ⟨j,ys,q⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    refine ⟨max i j,y::ys,fun n le => ?_⟩
    simp [List.mapM_cons,normMonotone p (show i ≤ n by omega),q n (by omega)]; rfl

theorem mapMMonotone {b n} {xs ys : List Expr} (h : xs.mapM (norm b) = .ok ys) (le : b ≤ n) :
    xs.mapM (norm n) = .ok ys := by
  induction xs generalizing ys with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.mapM_cons,bindOK,pureOK] at h ⊢
    obtain ⟨_,a,_,b,rfl⟩ := h
    exact ⟨_,normMonotone a le,_,ih b,rfl⟩

theorem mapMReds {b} {xs ys : List Expr} (h : xs.mapM (norm b) = .ok ys) : RedsL xs ys := by
  induction xs generalizing ys with
  | nil => cases h; intro _ _; exact .refl
  | cons x xs ih =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨_,a,_,b,rfl⟩ := h
    exact .cons (normStar a).reds (ih b)

-- A strongly normalizing term is normalized by the actual strategy, which
-- also visits erased arguments and annotations. The converse direction and
-- the version from mere existence of a normal form are not available.
theorem SN.halts {t} (h : SN t) : Halts t := by
  have acc := h.below.transGen
  induction acc with
  | intro t _ ih =>
    cases e : step t with
    | some u =>
      obtain ⟨b,w,p⟩ := ih u (.single (.inl (headRed e))) (h.red (headRed e))
      exact ⟨b+1,w,by rw [norm.eq_def]; simp only [e]; exact p⟩
    | none =>
      have sub : ∀ {s}, Child s t → Halts s := fun c => ih _ (.single (.inr c)) (h.child c)
      -- After the children are normalized, one more head step may appear.
      have finish : ∀ z, Reds t z → ∃ b w, ∀ n ≥ b, (match step z with
          | some v => norm n v | _ => pure z) = .ok w := by
        intro z r
        cases s : step z with
        | none => exact ⟨0,z,fun _ _ => rfl⟩
        | some v =>
          have k : Relation.TransGen Below v t := by
            have : ∀ {a c}, Reds a c → Red c v → Relation.TransGen Below v a := by
              intro a c r
              induction r with
              | refl => exact fun l => .single (.inl l)
              | cons x _ i => exact fun l => .tail (i l) (.inl x)
            exact this r (headRed s)
          obtain ⟨b,w,p⟩ := ih v k ((h.reds r).red (headRed s))
          exact ⟨b,w,fun n le => normMonotone p le⟩
      cases t with
      | univ | var | global => exact ⟨1,_,by rw [norm.eq_def]; rfl⟩
      | pi k b a t =>
        obtain ⟨i,x,p⟩ := sub .piL
        obtain ⟨j,y,q⟩ := sub .piR
        obtain ⟨l,w,f⟩ := finish (.pi k b x y)
          (((normStar p).reds.map (fun w => .pi _ _ w _) .piL).trans
            ((normStar q).reds.map (fun w => .pi _ _ _ w) .piR))
        refine ⟨max i (max j l)+1,w,?_⟩
        rw [norm.eq_def]; simp only [e,bindOK,pureOK]
        exact ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,rfl,f l (Nat.le_refl l)⟩
      | sigma k b a t =>
        obtain ⟨i,x,p⟩ := sub .sigmaL
        obtain ⟨j,y,q⟩ := sub .sigmaR
        obtain ⟨l,w,f⟩ := finish (.sigma k b x y)
          (((normStar p).reds.map (fun w => .sigma _ _ w _) .sigmaL).trans
            ((normStar q).reds.map (fun w => .sigma _ _ _ w) .sigmaR))
        refine ⟨max i (max j l)+1,w,?_⟩
        rw [norm.eq_def]; simp only [e,bindOK,pureOK]
        exact ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,rfl,f l (Nat.le_refl l)⟩
      | lam k b a t =>
        obtain ⟨i,x,p⟩ := sub .lamL
        obtain ⟨j,y,q⟩ := sub .lamR
        obtain ⟨l,w,f⟩ := finish (.lam k b x y)
          (((normStar p).reds.map (fun w => .lam _ _ w _) .lamL).trans
            ((normStar q).reds.map (fun w => .lam _ _ _ w) .lamR))
        refine ⟨max i (max j l)+1,w,?_⟩
        rw [norm.eq_def]; simp only [e,bindOK,pureOK]
        exact ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,rfl,f l (Nat.le_refl l)⟩
      | app a t =>
        obtain ⟨i,x,p⟩ := sub .appL
        obtain ⟨j,y,q⟩ := sub .appR
        obtain ⟨l,w,f⟩ := finish (.app x y)
          (((normStar p).reds.map (fun w => .app w _) .appL).trans
            ((normStar q).reds.map (fun w => .app _ w) .appR))
        refine ⟨max i (max j l)+1,w,?_⟩
        rw [norm.eq_def]; simp only [e,bindOK,pureOK]
        refine ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,rfl,f _ ?_⟩
        omega
      | pack s a t =>
        obtain ⟨i,x,p⟩ := sub .packS
        obtain ⟨j,y,q⟩ := sub .packL
        obtain ⟨k,z,r⟩ := sub .packR
        obtain ⟨l,w,f⟩ := finish (.pack x y z)
          ((((normStar p).reds.map (fun w => .pack w _ _) .packS).trans
            ((normStar q).reds.map (fun w => .pack _ w _) .packL)).trans
            ((normStar r).reds.map (fun w => .pack _ _ w) .packR))
        refine ⟨max i (max j (max k l))+1,w,?_⟩
        rw [norm.eq_def]; simp only [e,bindOK,pureOK]
        exact ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,normMonotone r (by omega),
          _,rfl,f l (Nat.le_refl l)⟩
      | split s a t =>
        obtain ⟨i,x,p⟩ := sub .splitX
        obtain ⟨j,y,q⟩ := sub .splitM
        obtain ⟨k,z,r⟩ := sub .splitT
        obtain ⟨l,w,f⟩ := finish (.split x y z)
          ((((normStar p).reds.map (fun w => .split w _ _) .splitX).trans
            ((normStar q).reds.map (fun w => .split _ w _) .splitM)).trans
            ((normStar r).reds.map (fun w => .split _ _ w) .splitT))
        refine ⟨max i (max j (max k l))+1,w,?_⟩
        rw [norm.eq_def]; simp only [e,bindOK,pureOK]
        refine ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,normMonotone r (by omega),
          _,rfl,f _ ?_⟩
        omega
      | fam key xs =>
        obtain ⟨i,ys,p⟩ := haltsAll (fun x m => sub (.fam m))
        obtain ⟨l,w,f⟩ := finish (.fam key ys) (mapMReds p (.fam key) .fam)
        refine ⟨max i l+1,w,?_⟩
        rw [norm.eq_def]; simp only [e,bindOK,pureOK]
        exact ⟨_,mapMMonotone p (by omega),_,rfl,f l (Nat.le_refl l)⟩
      | intro key j xs =>
        obtain ⟨i,ys,p⟩ := haltsAll (fun x m => sub (.intro m))
        obtain ⟨l,w,f⟩ := finish (.intro key j ys) (mapMReds p (.intro key j) .intro)
        refine ⟨max i l+1,w,?_⟩
        rw [norm.eq_def]; simp only [e,bindOK,pureOK]
        exact ⟨_,mapMMonotone p (by omega),_,rfl,f l (Nat.le_refl l)⟩
      | elim key ps m bs t =>
        obtain ⟨i,x,p⟩ := sub .elimM
        obtain ⟨j,ys,q⟩ := haltsAll (fun x m => sub (.elimB m))
        obtain ⟨k,z,r⟩ := sub .elimX
        obtain ⟨l,w,f⟩ := finish (.elim key ps x ys z)
          ((((normStar p).reds.map (fun w => .elim _ _ w _ _) .elimM).trans
            (mapMReds q (fun w => .elim _ _ _ w _) .elimB)).trans
            ((normStar r).reds.map (fun w => .elim _ _ _ _ w) .elimX))
        refine ⟨max i (max j (max k l))+1,w,?_⟩
        rw [norm.eq_def]; simp only [e,bindOK,pureOK]
        refine ⟨_,normMonotone p (by omega),_,mapMMonotone q (by omega),_,normMonotone r (by omega),
          _,rfl,f _ ?_⟩
        omega

#print axioms SN.halts

-- Having a normal form is not enough for the strategy of UK2.norm. The
-- normalizer enters both operands of an application whose head is not yet
-- a lambda, so a discarded argument can still make it run forever.
namespace Discarded
def dup := lam .many .index (.univ 0) (.app (.var 0) (.var 0))
def omega := app dup dup
def drop := app (.app (.lam .many .index (.univ 0) (.lam .many .index (.univ 0) (.var 1))) (.univ 0)) omega

theorem spin : step omega = some omega := by simp [omega,dup,step,UK2.subst,mapVars,lift]
theorem spins (n) : norm n omega = .error conversionExhausted := by
  induction n with
  | zero => rfl
  | succ n ih => rw [norm.eq_def]; simp only [spin]; exact ih

theorem hasNormal : Reds drop (.univ 0) := by
  refine .cons (.appL .beta) (.cons (u := .univ 0) ?_ .refl)
  have e : UK2.subst [.univ 0] (lam .many .index (.univ 0) (.var 1)) =
      lam .many .index (.univ 0) (.univ 0) := by simp [UK2.subst,mapVars,lift]
  rw [e]
  have f : UK2.subst [omega] (.univ 0) = .univ 0 := by simp [UK2.subst,mapVars]
  have r := Red.beta (k := .many) (b := .index) (a := .univ 0) (t := .univ 0) (x := omega)
  rw [f] at r
  exact r

theorem neverHalts : ¬ Halts drop := by
  rintro ⟨n,u,h⟩
  cases n with
  | zero => cases h
  | succ n =>
    rw [norm.eq_def] at h
    simp only [drop,step,bindOK,spins] at h
    obtain ⟨_,_,_,b,_⟩ := h
    cases b
#print axioms neverHalts
end Discarded
end UK3
