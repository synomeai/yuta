import research.ResourcePlans
import research.JointDerivation
import research.MorphismDemand
import research.SharingEvidence

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open YutaUsage (Mode Fits Q D rank)

variable {d : Env} {g h : Ctx} {a t r : Expr} {u : Uses} {b : Mode}

/-! ## Marks

`Yuta.Metatheory.Evident` says that every mark in a term is justified. It is what the
checker tests at the binders, and it is kept by every action and every step. -/

theorem shareOf (p : MayShare d g ⟨b,a⟩) : Share d.data ⟨b,a⟩ := by
  intro e
  unfold MayShare at p; rw [ite_eq_left e] at p
  obtain ⟨n,h,s⟩ := p
  exact ⟨n,h.2.2.1,(shareShape_iff _ _).mpr s⟩

/-- What the proofs below use of an environment. Both audits provide it. -/
structure Grounds (d : Env) : Prop extends Ready d where
  distinct : (d.globals.map Entry.name).Nodup

theorem Built.grounds (v : Built d) : Grounds d := ⟨v.foundation.ready,v.globalUnique⟩

theorem shareAt (p : Share d.data ⟨b,a⟩) (v : Grounds d) (w : Formed d g)
    (j : TypeOf d g a) : MayShare d g ⟨b,a⟩ := by
  unfold MayShare; split
  · rename_i e
    obtain ⟨n,m,x⟩ := p e
    obtain ⟨s,z⟩ := reaches (typeSN v.toBasis w j)
    have stable : StableForm _ := stableOfSettled z
    refine ⟨_,⟨w,j,s,stable⟩,(shareShape_iff _ _).mp ?_⟩
    obtain ⟨y,l,k⟩ := m.join.symm.trans s.join
    rw [stable k]; exact shapeStar l x
  · trivial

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

theorem evidentOf {g l t u} (p : Allow d g l t u) : Evident d.data t := by
  cases t <;> rw [Allow] at p
  case univ => exact .univ
  case var => exact .var
  case global => exact .global
  case pi => obtain ⟨m,_,x,_,y,_⟩ := p; exact .pi (shareOf m) (evidentOf x) (evidentOf y)
  case sigma =>
    obtain ⟨m,n,_,x,_,y,_⟩ := p
    exact .sigma (shareOf m) (shareOf n) (evidentOf x) (evidentOf y)
  case lam => obtain ⟨m,_,x,_,y,_⟩ := p; exact .lam (shareOf m) (evidentOf x) (evidentOf y)
  case app => obtain ⟨_,_,_,_,_,_,x,_,y,_⟩ := viaPi_inv p; exact .app (evidentOf x) (evidentOf y)
  case pack =>
    obtain ⟨_,_,_,_,_,_,s,_,x,_,y,_⟩ := viaPair_inv p
    exact .pack (evidentOf s) (evidentOf x) (evidentOf y)
  case split =>
    obtain ⟨_,_,_,_,_,_,x,_,m,_,t,_⟩ := viaPair_inv p
    exact .split (evidentOf x) (evidentOf m) (evidentOf t)
  case fam =>
    obtain ⟨_,_,_,a,_⟩ := p
    exact .fam fun x mem => by obtain ⟨_,_,h⟩ := actualEach a x mem; exact evidentOf h
  case intro =>
    obtain ⟨_,_,_,_,a⟩ := p
    exact .intro fun x mem => by obtain ⟨_,_,h⟩ := actualEach a x mem; exact evidentOf h
  case elim =>
    obtain ⟨_,_,_,_,m,_,x,_,a,_⟩ := p
    exact .elim (evidentOf m) (fun y mem => by obtain ⟨_,_,h⟩ := armsEach a y mem; exact evidentOf h)
      (evidentOf x)
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)

/-- What a signature morphism must do so that marks stay justified. The second
part is a real condition: a hidden type marked as data can be filled by a type
that must not be copied. -/
structure Marks (d e : Env) (θ : SigMap) : Prop where
  closed : θ.Closed
  data : ∀ k, d.data.contains k = true → e.data.contains (θ.fam k) = true
  globals : ∀ k, Evident e.data (θ.glob k)

theorem Marks.unit (d : Env) : Marks d d {} :=
  ⟨fun _ _ => runGlobal _ _,fun _ h => h,fun _ => .global⟩

/-! ## The checker's bill is the least account -/

/-- Saturation at many makes the upper bound automatic. At exact
grades it follows from the same equation as payment. -/
theorem solves_iff_pays (plans : BranchPlans) (k : Uses) :
    (∀ i c, Solves plans i c (rank ((k i).get c))) ↔
      ∀ p ∈ plans, Pays p.1 p.2.use k := by
  constructor
  · rintro h ⟨ms,b⟩ mem i c
    exact (h i c ms b mem).2
  · intro h i c ms b mem
    have eq := h (ms,b) mem i c
    refine ⟨?_,eq⟩
    by_cases low : rank ((k i).get c) ≤ 1
    · rw [eq low]; exact Nat.min_le_right _ _
    · omega

/-- A genuine witness for a charge of one rules out zero in every
other payment. This upgrades a rank bound to exact linear use. -/
theorem fairSmall {J : Type} {r : J → Nat} {v : J → Q} {x y : Q}
    (pays : ∀ j, FitsArm (r j) (v j) x) (fair : Fair r v y)
    (le : rank x ≤ rank y) : Usage.Small x y := by
  refine ⟨le,fun low => ?_⟩
  cases x <;> cases y <;> first | rfl | exact absurd le (by decide) | exact absurd low (by decide) | skip
  obtain ⟨j,h⟩ := fair.2 rfl
  have z := pays j (by decide)
  rw [h] at z
  simp [rank] at z

/-- Any total of the arms bounds the charge. With `Pays` alone this fails:
if every arm recurses, a total of one use would pay for no use. -/
theorem chargeLeast {plans : BranchPlans} {k : Uses} (b : Bill (bills plans) k) :
    Within (charge plans) k := by
  have valid := (solves_iff_pays plans k).mpr fun p m =>
    b.pays (List.mem_map.mpr ⟨p,m,rfl⟩)
  exact fun i c => fairSmall (chargeBill plans i c).1 (b i c)
    ((leastCharge plans i).2 (k i) (valid i) c)

/-- `Pays` alone would let an elimination whose only arm recurses be charged
one use that nobody makes, and `chargeLeast` would be false. -/
theorem paysLoose : ∃ (plans : BranchPlans) (k : Uses),
    (∀ p ∈ plans, Pays p.1 p.2.use k) ∧ ¬ Within (charge plans) k := by
  refine ⟨[([.pass .linear],⟨.univ 0,Yuta.Metatheory.zero⟩)],delta 0,?_,?_⟩
  · intro p m i c _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    subst m
    simp only [descentCost,Yuta.Metatheory.zero,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    match c with
    | 0 | 1 =>
      change 0 + (1+0) * _ = _
      simp
  · intro h
    have k := (h 0 0).2 (by decide)
    revert k; decide

/-! ## Every account is readmitted, for the whole syntax -/

private theorem typeHead (v : Grounds d) (w : Formed d g) (j : Judges d g t a) :
    ∃ n, Head d g t n ∧ Join a n := by
  have ok := v.toReady
  cases infer ok.toBasis ok.schema w t with
  | no bad => exact False.elim (bad ⟨_,j⟩)
  | yes A f ty =>
    obtain ⟨p,z⟩ := reaches (typeSN ok.toBasis w ty)
    have typed := f.conv p.join
    exact ⟨_,⟨w,typed,stableOfSettled z⟩,uniqueByNames ok.names j typed⟩

private theorem termNormal (v : Grounds d) (w : Formed d g) (ty : TypeOf d g a) :
    ∃ n, Normal d g a n ∧ Join a n := by
  obtain ⟨p,z⟩ := reaches (typeSN v.toBasis w ty)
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

private theorem Priced.free (all : ∀ live, Allow d g live t Yuta.Metatheory.zero)
    (only : ∀ {u}, Spends d g t u → u = Yuta.Metatheory.zero) : Priced d g t :=
  ⟨⟨_,all _⟩,fun s => by rw [only s]; exact ⟨_,all _,Usage.self _⟩⟩

private theorem Priced.arg {x : Expr} (p : Priced d g x) (b : Mode)
    (pay : b.consumes = true → Spends d g x u) :
    ∃ v, Allow d g (true && b.consumes) x v ∧ Within (times b.weight v) (times b.weight u) := by
  cases b with
  | index | copied =>
    obtain ⟨v,h⟩ := p.1
    refine ⟨v,h,?_⟩
    have z : ∀ w, times 0 w = Yuta.Metatheory.zero := fun w => funext fun _ => YutaUsage.Rig.zm _
    change Within (times 0 _) (times 0 _)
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

theorem _root_.Yuta.Metatheory.Evident.price (v : Grounds d) (x : Evident d.data t) :
    ∀ {g a}, Formed d g → Judges d g t a → Priced d g t := by
  have names := v.names
  have sig := signature v.scopeOK
  induction x with
  | var =>
    intro g a w j
    obtain ⟨_,s,_⟩ := j.shape
    refine ⟨?_,fun p => ?_⟩
    · rw [Allow]; exact ⟨_,by rw [s]; rfl,rfl⟩
    · cases p; exact ⟨_,by rw [Allow]; exact ⟨by rw [s]; rfl,rfl⟩,Usage.self _⟩
  | @global key =>
    intro g a w j
    have named : ∀ {e i}, (e,i) ∈ d.globals.zipIdx → e.name = key → ∀ live,
        Allow d g live (.global key) (delta (g.length+i)) := by
      intro e i mem name live
      subst name
      rw [Allow]; exact ⟨_,Yuta.Typing.position Entry.name v.distinct 0 mem,rfl⟩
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
    obtain ⟨_,_,l,r,_⟩ := j.shape
    have f := shareAt m v w ⟨_,l⟩
    obtain ⟨_,p⟩ := (i w l).1
    obtain ⟨_,q⟩ := (k (.cons w l) r).1
    refine .free (fun live => ?_) fun s => by cases s; rfl
    rw [Allow]
    first | exact ⟨f,_,p,_,q,rfl⟩
          | exact ⟨f,shareAt (by assumption) v (.cons w l) ⟨_,r⟩,_,p,_,q,rfl⟩
  | lam m _ _ i k =>
    intro g a w j
    obtain ⟨⟨_,l⟩,_,r,_⟩ := j.shape
    have f := shareAt m v w ⟨_,l⟩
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
    obtain ⟨_,b,_,_,f,y,_⟩ := j.ofApp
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
        obtain ⟨_,eq,_,_⟩ := ((uniqueByNames names f fn).trans view).pi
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
        obtain ⟨rfl,rfl,_,_⟩ := (view.symm.trans e).sigma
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
    obtain ⟨T,b,c,A,B,jx,e,⟨_,jm⟩,jt,_⟩ := j.shape
    obtain ⟨_,h,z⟩ := typeHead v w jx
    obtain ⟨A',B',rfl⟩ := stableSigma (e.symm.trans z) h.2.2
    obtain ⟨_,_,ea,eb⟩ := (e.symm.trans z).sigma
    have basis := v.toBasis
    have ty : TypeOf d g (.sigma b c A' B') := by
      cases infer basis v.schema w _ with
      | no bad => exact False.elim (bad ⟨_,jx⟩)
      | yes X f u =>
        obtain ⟨p,s⟩ := reaches (typeSN basis w u)
        obtain ⟨_,l,r⟩ := (uniqueByNames names h.2.1 f).trans p.join
        have same := (h.2.2 l).trans (stableOfSettled s r).symm
        rw [same]; exact stepType basis u p
    obtain ⟨_,_,ja,jb,_⟩ := ty.choose_spec.shape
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
        obtain ⟨rfl,rfl,fa,fb⟩ := (view.symm.trans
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
      Evident d.data t ∧ ∃ u, Account d g t a u := by
  constructor
  · rintro ⟨u,j,b⟩; exact ⟨evidentOf j.project.2,u,initial j b⟩
  · rintro ⟨c,u,j,s,b⟩
    obtain ⟨z,p,k⟩ := (c.price v.grounds w j).2 s
    exact ⟨z,fuse j p,k.budget b⟩

theorem unifiedReduction (v : Built d) (w : Formed d g)
    (j : Unified d g t a u) (budget : InBudget (resources d g) u) (p : Star t r) :
    ∃ z, Unified d g r a z ∧ InBudget (resources d g) z ∧ Within z u := by
  obtain ⟨z,⟨ty,s,bud⟩,k⟩ := preserve v (initial j budget) p
  obtain ⟨y,q,l⟩ := (((evidentOf j.project.2).reduce p).price v.grounds w ty).2 s
  exact ⟨y,fuse ty q,l.budget bud,Usage.trans l k⟩

/-- Every reduct of an accepted term is accepted. -/
theorem readmission {q : Request} (ok : accepts d q t = true)
    (p : Star t r) : accepts d q r = true := by
  obtain ⟨v,w,a,f,m,_,j,bud⟩ := (accepts_unified ..).mp ok
  obtain ⟨_,z,b,_⟩ := unifiedReduction v w j bud p
  exact (accepts_unified ..).mpr ⟨v,w,a,f,m,_,z,b⟩

theorem unifiedSubstitution (v : Built d) (w : Formed d h)
    (j : Unified d g t a u) {s F} (xs : Assignment d s g h F)
    (images : ∀ i, Evident d.data (s i)) :
    ∃ z, Unified d h (run s t) (run s a) z ∧ Within z (F u) := by
  have sig := signature v.foundation.scopeOK
  have ty := substitution sig j.project.1 xs.1
  have used := spendSub sig (spends j.project.2) xs
  obtain ⟨z,p,k⟩ := (((evidentOf j.project.2).sub images).price v.grounds w ty).2 used
  exact ⟨z,fuse ty p,k⟩

/-! ## Filling holes needs no second check -/

private theorem frameEach {b} (f : FrameOK d g) (m : b ∈ g) : Share d.data b ∧ Evident d.data b.ty := by
  induction g with
  | nil => contradiction
  | cons c g ih =>
    obtain ⟨rest,s,_,p⟩ := f
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨shareOf s,evidentOf p⟩
    · exact ih rest m

theorem frameOf (v : Grounds d) (w : Formed d g)
    (each : ∀ b ∈ g, Share d.data b ∧ Evident d.data b.ty) : FrameOK d g := by
  induction w with
  | nil => trivial
  | cons w j ih =>
    obtain ⟨p,c⟩ := each _ (List.mem_cons_self ..)
    exact ⟨ih fun _ m => each _ (List.mem_cons_of_mem _ m),shareAt p v w ⟨_,j⟩,(c.price v w j).1⟩

/-- A request accepted with holes is accepted after filling them, by the
conditions of `Filled`, `Marks` and the budget alone. The source environment
may contain holes, so it is not asked to be `Built`. -/
theorem RequestOK.fill {e : Env} {abs : String → Bool} {θ : SigMap} {vs : List Uses} {q : Request}
    (v : Built e) (w : Filled d e abs d.globals θ vs) (m : Marks d e θ)
    (ok : RequestOK d q t) (at_ : Yuta.Metatheory.avoids abs t = true) (aa : Yuta.Metatheory.avoids abs q.expected = true)
    (ag : ∀ b ∈ q.ctx, Yuta.Metatheory.avoids abs b.ty = true)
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
  have act : ∀ {x}, Evident d.data x → Evident e.data (θ.act x) := fun c =>
    c.move m.closed m.data m.globals
  obtain ⟨_,p,k⟩ := ((act (evidentOf pt)).price v.grounds wf' j').2 s'
  refine ⟨wf',⟨l,ty'⟩,j',frameOf v.grounds wf' ?_,((act (evidentOf pa)).price v.grounds wf' ty').1,_,p,k.budget (pays _ b)⟩
  intro b mem
  change b ∈ g.map θ.binder at mem
  obtain ⟨c,here,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,y⟩ := frameEach frame here
  exact ⟨x.move m.closed m.data,act y⟩

/-- `Marks.data` cannot be dropped: filling a hidden copyable type by one that
is not copyable makes a justified mark unjustified. -/
theorem marksNeeded : ∃ (d e : Env) (θ : SigMap) (a : Expr), θ.Closed ∧
    Share d.data ⟨.pass .reuse,a⟩ ∧ ¬ Share e.data ⟨.pass .reuse,θ.act a⟩ := by
  refine ⟨{data := ["S"]},{},{},.fam "S" [],fun _ _ => runGlobal _ _,?_,?_⟩
  · exact fun _ => ⟨_,.refl,rfl⟩
  · intro h
    obtain ⟨n,l,x⟩ := h rfl
    have keep : ∀ {t m}, Star t m → t = .fam "S" [] → m = .fam "S" [] := by
      intro t m p
      induction p with
      | refl => exact id
      | cons s _ ih => intro e; subst e; cases s with | fam xs => cases xs; exact ih rfl
    have e := keep l (by simp [SigMap.act])
    subst e
    contradiction

#print axioms RequestOK.fill
#print axioms account_iff
#print axioms unifiedReduction
#print axioms readmission
#print axioms unifiedSubstitution
end Yuta.Decision.Total

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory YutaUsage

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
    have one : ∀ u : Uses, plus (times 1 u) Yuta.Metatheory.zero = u := by
      intro u; rw [plusZero]; funext i; exact Rig.om _
    have p := h 1 Yuta.Metatheory.zero [] old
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
    | index | copied => decide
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
  obtain ⟨y,q,l⟩ := (((evidentOf j.project.2).reduce p).price v.grounds w ty).2 s
  have all := Usage.trans l (within_iff_clients.mpr k)
  exact ⟨y,fuse ty q,within_iff_clients.mp all,fun rest => (Usage.add all (Usage.self rest)).budget⟩

#print axioms within_iff_clients
#print axioms budgetTestsMissBranch
#print axioms contextualReduction
end Yuta.Decision.Total

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory YutaUsage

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
end Yuta.Decision.Total
