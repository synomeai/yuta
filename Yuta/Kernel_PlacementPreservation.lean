import Yuta.Kernel_Terms
import Yuta.Kernel_Evidence
import Yuta.Kernel_Unfold

/-! What follows from the rules in `Terms.lean` about putting visible
bodies in their places. -/
namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Grant Fits Calls)

open Yuta.Metatheory.Usage (Upper Lighter replaceTop replaceInsert)
open Yuta.Typing (Spends)

section
variable {D : Fams} {S : Scope} {F : Uses → Uses}

/-- `F` turns uses of the names into uses of the entries without a body. -/
structure Pays (D : Fams) (S : Scope) (F : Uses → Uses) : Prop where
  linear : Linear F
  capture : ∀ u, Capture S.frame u → Capture (Yuta.Typing.frame D.sig S.ctx) (F u)
  images : ∀ i m, S.names[i]? = some m → m.consumes = true → Spends (flat D.sig) S.ctx (S.sub i) (F (delta i))

theorem Pays.bind (ok : Ready D.sig) (p : Pays D S F) (b : Binder) : Pays D (S.bind b) (extend F) := by
  refine ⟨p.linear.extendUp,captureNext (b := ⟨b.mode,.univ 0⟩) (c := b) rfl p.capture,fun i m e c => ?_⟩
  · cases i with
    | zero => rw [deltaHead p.linear]; exact .var (b := b) rfl
    | succ i => rw [deltaSucc,extendInsert]; exact weakenUse ok.tidy (flatClosed _) (p.images i m e c) b

theorem Pays.put (ok : Ready D.sig) (p : Pays D S F) {b : Binder} {x w} (ty : Types D.sig S.ctx x b.ty)
    (paid : b.mode.consumes = true → Spends (flat D.sig) S.ctx x w) (hi : Upper (Yuta.Typing.frame D.sig S.ctx) (times b.mode.weight w)) :
    Pays D (S.put b.mode x) (replaceTop w ∘ extend F) := by
  have one := plugOne ty paid hi
  refine ⟨payLinear p.linear,fun u h => ?_,fun i m e' c => ?_⟩
  · exact one.policy.capture _ ((p.bind ok b).capture u h)
  · cases i with
    | zero =>
      cases e'
      have := one.images 0 b rfl c
      rw [Function.comp,deltaHead p.linear]; exact this
    | succ i =>
      rw [Function.comp,deltaSucc,extendInsert,replaceInsert]
      exact p.images i m e' c

theorem upFrame {b : Binder} {u} (h : Upper S.frame (tail u)) (f : Fits b.mode (u 0)) : Upper (S.bind b).frame u :=
  h.bind (b := ⟨b.mode,.univ 0⟩) f

theorem upCtx {b : Binder} {g} {u} (h : Upper (Yuta.Typing.frame D.sig g) (F (tail u))) (f : Fits b.mode (u 0)) :
    Upper (Yuta.Typing.frame D.sig (b::g)) (extend F u) := Upper.bind (b := b) (u := extend F u) h f

theorem onlyIf {P : Uses → Prop} {c : Prop} {u : Uses} (h : c → ∃ w, P w ∧ Within w u) : ∃ w, (c → P w) ∧ Within w u := by
  by_cases y : c
  · obtain ⟨w,s,k⟩ := h y; exact ⟨w,fun _ => s,k⟩
  · exact ⟨u,fun h => absurd h y,Usage.self _⟩
end

theorem placeMap (s : Sub) (xs : List Expr) : placeAll s xs = xs.map (place s) := by
  induction xs with
  | nil => rw [placeAll]; rfl
  | cons x xs ih => rw [placeAll,ih]; rfl

theorem spentBill (ps : Bills) : Bill ps (spent ps) := by
  have := chargeBill (ps.map fun p => (p.1,(⟨.univ 0,p.2⟩ : Info)))
  simpa [spent,bills,List.map_map,Function.comp_def] using this

/-! ## The bodies in their places -/

theorem runPut (r s : Sub) (x : Expr) : run r ∘ Sub.put s x = Sub.put (run r ∘ s) (run r x) := by funext i; cases i <;> rfl

theorem runPlace (r : Sub) (s : Sub) (t : Expr) : run r (place s t) = place (run r ∘ s) t := by
  induction s, t using place.induct (motive_2 := fun s xs => ∀ r, (placeAll s xs).map (run r) = placeAll (run r ∘ s) xs) generalizing r with
  | case7 s k b a e x ih1 ih2 => rw [place,place,ih2,runPut,ih1]
  | case8 s f x no ih1 ih2 => rw [place.eq_8 _ _ _ no,place.eq_8 _ _ _ no,runApp,ih1,ih2]
  | _ => simp_all only [place,placeAll,Compute.upFun,runGlobal,runUniv,runPi,runLam,runSigma,runPack,runSplit,runFam,runIntro,runElim,Function.comp,List.map_nil,List.map_cons]

variable {D : Fams} {S : Scope}

/-- Another way to stand for the entries without a body. -/
def Scope.map (S : Scope) (r : Sub) (h : Ctx) : Scope := ⟨S.names,h,run r ∘ S.sub⟩

theorem atMap (r : Sub) (h : Ctx) (t : Expr) : (S.map r h).at_ t = run r (S.at_ t) := (runPlace r S.sub t).symm
theorem mapBind (r : Sub) (h : Ctx) (b : Binder) : (S.bind b).map (up r) (onBinder r b::h) = (S.map r h).bind (onBinder r b) := by
  simp only [Scope.map,Scope.bind,Compute.upFun]; rfl
theorem mapPut (r : Sub) (h : Ctx) (m : Grant) (x : Expr) : (S.put m x).map r h = (S.map r h).put m (run r x) := by
  simp only [Scope.map,Scope.put,runPut]

theorem atApp {f x} (no : IsLambda f = false) : S.at_ (.app f x) = .app (S.at_ f) (S.at_ x) :=
  place.eq_8 _ _ _ (by rintro k b a e rfl; contradiction)
theorem atRedex {k b a e x} : S.at_ (.app (.lam k b a e) x) = (S.put b (S.at_ x)).at_ e := by
  unfold Scope.at_ Scope.put; rw [place]

theorem atPi {k b a e} : S.at_ (.pi k b a e) = .pi k b (S.at_ a) ((S.bind ⟨b,S.at_ a⟩).at_ e) := by unfold Scope.at_ Scope.bind; rw [place]
theorem atLam {k b a e} : S.at_ (.lam k b a e) = .lam k b (S.at_ a) ((S.bind ⟨b,S.at_ a⟩).at_ e) := by unfold Scope.at_ Scope.bind; rw [place]
theorem atSigma {b c a e} : S.at_ (.sigma b c a e) = .sigma b c (S.at_ a) ((S.bind ⟨b,S.at_ a⟩).at_ e) := by unfold Scope.at_ Scope.bind; rw [place]
theorem atPack {a x y} : S.at_ (.pack a x y) = .pack (S.at_ a) (S.at_ x) (S.at_ y) := by unfold Scope.at_; rw [place]
theorem atSplit {x m t} (p b c : Binder) : S.at_ (.split x m t) = .split (S.at_ x) ((S.bind p).at_ m) (((S.bind b).bind c).at_ t) := by
  unfold Scope.at_ Scope.bind; rw [place]
theorem atFam {k xs} : S.at_ (.fam k xs) = .fam k (xs.map S.at_) := by unfold Scope.at_; rw [place,placeMap]
theorem atIntro {k j xs} : S.at_ (.intro k j xs) = .intro k j (xs.map S.at_) := by unfold Scope.at_; rw [place,placeMap]
theorem atElim {k p m bs x} : S.at_ (.elim k p m bs x) = .elim k p (S.at_ m) (bs.map S.at_) (S.at_ x) := by unfold Scope.at_; rw [place,placeMap]
theorem mapAt (r : Sub) (h : Ctx) (xs : List Expr) : xs.map (S.map r h).at_ = (xs.map S.at_).map (run r) := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => atMap r h x

theorem atUnder (r : Sub) (h : Ctx) {p q : Binder} {e : Expr} : ((S.map r h).bind p).at_ e = run (up r) ((S.bind q).at_ e) := by
  simp only [Scope.at_,Scope.map,Scope.bind,runPlace,Compute.upFun]

theorem Moved.under {r : Sub} {h : Ctx} (ok : Ready D.sig) (m : Moved D r S.ctx h) {b : Grant} {a : Expr} (u : TypeOf D.sig S.ctx a) :
    Moved D (up r) (S.bind ⟨b,a⟩).ctx (onBinder r ⟨b,a⟩::h) := m.next ok ⟨b,a⟩ (moveType ok m u)

theorem allMap {P : Expr → Prop} {f : Expr → Expr} {xs : List Expr} (h : ∀ y ∈ xs.map f, P y) : ∀ x ∈ xs, P (f x) :=
  fun _ m => h _ (List.mem_map_of_mem m)

theorem casesMem {rs : List Row} {p : Routes} {bs : List Expr} {P : Expr → Prop} (h : ∀ b ∈ bs, P b) : ∀ c ∈ rs.zipIdx.zip (p.zip bs), P c.2.2 :=
  fun _ m => h _ (mem_zip_arm m)

/-! ## What is accepted shows its evidence with the bodies in their places -/

/-- What the names stand for. -/
structure Stands (D : Fams) (S : Scope) : Prop where
  formed : Formed D.sig S.ctx
  shown : ∀ i, i < S.names.length → Has D.sig S.ctx (S.sub i) ∧ Shown D S.ctx (S.sub i)

theorem Stands.bind (ok : Ready D.sig) (w : Stands D S) (b : Binder) (u : TypeOf D.sig S.ctx b.ty) : Stands D (S.bind b) := by
  refine ⟨formedOn w.formed u,fun i l => ?_⟩
  cases i with
  | zero => exact ⟨⟨_,.var (by rfl)⟩,.var⟩
  | succ i =>
    obtain ⟨⟨_,j⟩,s⟩ := w.shown i (by simpa [Scope.bind] using l)
    exact ⟨⟨_,weaken ok.tidy j b⟩,s.weaken ok w.formed ⟨_,j⟩ b u⟩

theorem Stands.put (w : Stands D S) {m x} (j : Has D.sig S.ctx x) (s : Shown D S.ctx x) : Stands D (S.put m x) := by
  refine ⟨w.formed,fun i l => ?_⟩
  cases i with
  | zero => exact ⟨j,s⟩
  | succ i => exact w.shown i (by simpa [Scope.put] using l)


/-- Invert the placed typing once at each written rule. Each child gives
three projections: transport, copying evidence and the bound on spending.
Only the last requires live demand and upper bounds. -/
theorem Admit.preservation (ok : Ready D.sig) {live t u} (a : Admit D S live t u) :
    Has D.sig S.ctx (S.at_ t) →
    (∀ {r h}, Moved D r S.ctx h → Admit D (S.map r h) live t u) ∧
    (Stands D S → Shown D S.ctx (S.at_ t)) ∧
    (∀ {F}, live = true → Pays D S F → Upper S.frame u → Upper (Yuta.Typing.frame D.sig S.ctx) (F u) →
      ∃ w, Spends (flat D.sig) S.ctx (S.at_ t) w ∧ Within w (F u)) := by
  induction a using Admit.induct
    (motive_2 := fun S live ms xs u _ => (∀ x ∈ xs, Has D.sig S.ctx (S.at_ x)) →
      (∀ {r h}, Moved D r S.ctx h → Hands D (S.map r h) live ms xs u) ∧
      (Stands D S → (∀ x ∈ xs, Shown D S.ctx (S.at_ x)) ∧ Given D.sig S.ctx ms (xs.map S.at_)) ∧
      (∀ {F}, live = true → Pays D S F → Upper S.frame u → Upper (Yuta.Typing.frame D.sig S.ctx) (F u) →
        ∃ w, Actuals (flat D.sig) S.ctx ms (xs.map S.at_) w ∧ Within w (F u)))
    (motive_3 := fun S live n key cs ps _ => (∀ c ∈ cs, Has D.sig S.ctx (S.at_ c.2.2)) →
      (∀ {r h}, Moved D r S.ctx h → Branches D (S.map r h) live n key cs ps) ∧
      (Stands D S → ∀ c ∈ cs, Shown D S.ctx (S.at_ c.2.2)) ∧
      (∀ {F}, live = true → Pays D S F → (∀ p ∈ ps, Upper S.frame p.2) →
        (∀ p ∈ ps, Upper (Yuta.Typing.frame D.sig S.ctx) (F p.2)) →
        ∃ qs, Alternatives (flat D.sig) S.ctx n key (cs.map fun c => (c.1,c.2.1,S.at_ c.2.2)) qs ∧ Lighter qs (through F ps))) with
  | @var i S live l =>
    intro _
    refine ⟨fun _ => .useVar l,fun w => (w.shown _ l).2,?_⟩
    intro F _ p up _
    obtain ⟨m,e⟩ : ∃ m, S.names[i]? = some m := ⟨_,List.getElem?_eq_getElem l⟩
    have c := up.live i (by simp [delta]) ⟨m,.univ 0⟩ (by simp [Scope.frame,e])
    exact ⟨_,p.images i m e c,Usage.self _⟩
  | univ =>
    intro _
    exact ⟨fun _ => .useUniv,fun _ => .univ,fun _ p _ _ => ⟨_,.univ,by rw [p.linear.empty]; exact Usage.self _⟩⟩
  | pi q _ _ x y =>
    intro j
    rw [atPi] at j ⊢
    obtain ⟨u,v⟩ := j.pi
    obtain ⟨mx,sx,_⟩ := x ⟨_,u.choose_spec⟩
    obtain ⟨my,sy,_⟩ := y ⟨_,v.choose_spec⟩
    refine ⟨?_,fun w => .pi q (sx w) (sy (w.bind ok _ u)),
      fun _ p _ _ => ⟨_,.pi,by rw [p.linear.empty]; exact Usage.self _⟩⟩
    intro r h m
    have body := my (m.under ok u)
    rw [mapBind,onBinder,← atMap (h := h)] at body
    exact .usePi (by dsimp only [Accounting.act]; rw [atMap]; exact q.sub m) (mx m) body
  | @sigma b _ T a _ e _ _ q q' _ _ x y =>
    intro j
    rw [atSigma] at j ⊢
    obtain ⟨u,v⟩ := j.sigma
    obtain ⟨mx,sx,_⟩ := x ⟨_,u.choose_spec⟩
    obtain ⟨my,sy,_⟩ := y ⟨_,v.choose_spec⟩
    refine ⟨?_,fun w => .sigma q q' (sx w) (sy (w.bind ok _ u)),
      fun _ p _ _ => ⟨_,.sigma,by rw [p.linear.empty]; exact Usage.self _⟩⟩
    intro r h m
    have m' := m.under ok (b := b) u
    have body := my m'
    have ask := Asks.sub m' (b := ⟨_,(T.bind ⟨b,T.at_ a⟩).at_ e⟩) q'
    simp only [onBinder] at ask
    rw [← atUnder r h,← atMap r h] at ask
    rw [mapBind,onBinder,← atMap (h := h)] at body
    exact .useSigma (by dsimp only [Accounting.act]; rw [atMap]; exact q.sub m) ask (mx m) body
  | lam q _ _ close x y =>
    intro j
    rw [atLam] at j ⊢
    obtain ⟨u,v⟩ := j.lam
    obtain ⟨mx,sx,_⟩ := x ⟨_,u.choose_spec⟩
    obtain ⟨my,sy,py⟩ := y v
    refine ⟨?_,fun w => .lam q (sx w) (sy (w.bind ok _ u)),?_⟩
    · intro r h m
      have body := my (m.under ok u)
      rw [mapBind,onBinder,← atMap (h := h)] at body
      exact .useLam (by dsimp only [Accounting.act]; rw [atMap]; exact q.sub m) (mx m) body close
    intro F l p up hi
    obtain ⟨c,cap⟩ := close l
    obtain ⟨w,s,k⟩ := py l (p.bind ok _) (upFrame up c) (upCtx hi c)
    exact ⟨_,.lam (by rw [flatAct]; exact s) (Usage.fits k 0 c) (fun e => Usage.cap (Usage.down k) (p.capture _ (cap e).capture)),Usage.down k⟩
  | @redex b S a _ live x v e u _ q ty arg gives _ _ _ close ann xx y =>
    intro j
    rw [atRedex] at j ⊢
    obtain ⟨mx,sx,px⟩ := xx ⟨_,arg⟩
    obtain ⟨my,sy,py⟩ := y j
    refine ⟨?_,fun w => sy (w.put ⟨_,arg⟩ (sx w)),?_⟩
    · intro r h m
      have body := my m
      rw [mapPut,← atMap (h := h)] at body
      refine .redex (by rw [atMap]; exact q.sub m) ?_ ?_ ?_ ((ann ⟨_,ty.choose_spec⟩).1 m) (mx m) body close
      · rw [atMap]; exact moveType ok m ty
      · rw [atMap,atMap]; exact substitution ok.tidy arg m.typed
      · rw [atMap]; exact gives.sub m
    intro F l p up hi
    rw [p.linear.add,p.linear.scale] at hi ⊢
    have c := close l
    obtain ⟨w,paid,k⟩ : ∃ w, (b.consumes = true → Spends (flat D.sig) S.ctx (S.at_ x) w) ∧ Within w (F v) :=
      onlyIf fun c => px (by simp [l,c]) p (up.left.arg c) (hi.left.arg c)
    have p' := p.put ok (b := ⟨b,S.at_ a⟩) arg paid (hi.left.lower (Usage.scale _ k))
    have le : Within ((replaceTop w ∘ extend F) u) (plus (times b.weight (F v)) (F (tail u))) :=
      Usage.add (Usage.trans (Usage.weight c w) (Usage.scale _ k)) (Usage.self _)
    obtain ⟨z,s,q⟩ := py l p' (Upper.bind (b := ⟨b,.univ 0⟩) up.right c) (hi.lower le)
    exact ⟨z,s,Usage.trans q le⟩
  | @app f k b a e S live u x v no fn _ _ gives xx y =>
    intro j
    rw [atApp no] at j ⊢
    obtain ⟨_,_,_,_,_,z⟩ := j.app
    obtain ⟨mx,sx,px⟩ := xx ⟨_,fn⟩
    obtain ⟨my,sy,py⟩ := y ⟨_,z⟩
    refine ⟨?_,fun w => .app fn (.refl _) (sx w) (sy w) gives,?_⟩
    · intro r h m
      have fn' := substitution ok.tidy fn m.typed
      rw [runPi,← atMap (h := h)] at fn'
      exact .useApp no fn' (mx m) (my m) (by dsimp only [Accounting.gives]; rw [atMap]; exact gives.sub m)
    intro F l p up hi
    rw [p.linear.add,p.linear.scale] at hi ⊢
    obtain ⟨w,s,q⟩ := px l p up.left hi.left
    obtain ⟨w',s',q'⟩ : ∃ w, (b.consumes = true → Spends (flat D.sig) S.ctx (S.at_ x) w) ∧ Within w (F v) :=
      onlyIf fun c => py (by simp [l,c]) p (up.right.arg c) (hi.right.arg c)
    refine ⟨_,.app (by rw [flatAct]; exact fn) (.refl _) s (.cons s' .nil),?_⟩
    rw [plusZero]; exact Usage.add q (Usage.scale _ q')
  | @pack b c _ _ S a _ live x u y v view _ _ _ q q' ann xx yy =>
    intro j
    rw [atPack] at j ⊢
    obtain ⟨⟨_,i⟩,_,_,_,_,_,jx,jy⟩ := j.pack
    obtain ⟨ma,sa,_⟩ := ann ⟨_,i⟩
    obtain ⟨mx,sx,px⟩ := xx ⟨_,jx⟩
    obtain ⟨my,sy,py⟩ := yy ⟨_,jy⟩
    refine ⟨?_,fun w => .pack view (sa w) (sx w) (sy w) q q',?_⟩
    · intro r h m
      have v' := view.runBoth r
      rw [runSigma,← atMap (h := h)] at v'
      exact .usePack v' (ma m) (mx m) (my m) (by dsimp only [Accounting.gives]; rw [atMap]; exact q.sub m) (by dsimp only [Accounting.gives]; rw [atMap]; exact q'.sub m)
    intro F l p up hi
    rw [p.linear.add,p.linear.scale,p.linear.scale] at hi ⊢
    obtain ⟨w,s,q⟩ : ∃ w, (b.consumes = true → Spends (flat D.sig) S.ctx (S.at_ x) w) ∧ Within w (F u) :=
      onlyIf fun c => px (by simp [l,c]) p (up.left.arg c) (hi.left.arg c)
    obtain ⟨w',s',q'⟩ : ∃ w, (c.consumes = true → Spends (flat D.sig) S.ctx (S.at_ y) w) ∧ Within w (F v) :=
      onlyIf fun c => py (by simp [l,c]) p (up.right.arg c) (hi.right.arg c)
    refine ⟨_,.pack (by rw [flatAct]; exact view) (.cons s (.cons s' .nil)),?_⟩
    rw [plusZero]; exact Usage.add (Usage.scale _ q) (Usage.scale _ q')
  | @split b c a e S live x' u m w t v f ty _ _ _ close x y z =>
    intro j
    rw [atSplit (.index (.sigma b c a e)) ⟨b,a⟩ ⟨c,e⟩] at j ⊢
    obtain ⟨n,z'⟩ := Has.split ok.tidy f j
    obtain ⟨l,r'⟩ := Has.sigma ⟨_,ty.choose_spec⟩
    obtain ⟨mx,sx,px⟩ := x ⟨_,f⟩
    obtain ⟨my,sy,_⟩ := y ⟨_,n.choose_spec⟩
    obtain ⟨mz,sz,pz⟩ := z ⟨_,z'⟩
    refine ⟨?_,fun w => .split f ty (sx w) (sy (w.bind ok (.index _) ty))
      (sz ((w.bind ok ⟨b,a⟩ l).bind ok ⟨c,e⟩ r')),?_⟩
    · intro r h move
      have f' := substitution ok.tidy f move.typed
      have ty' := moveType ok move ty
      rw [runSigma] at ty'
      rw [runSigma,← atMap (h := h)] at f'
      have m1 := move.under ok (b := b) l
      have mot := my (move.under ok ty)
      simp only [Binder.index] at mot
      rw [mapBind,onBinder,runSigma] at mot
      have body := mz (m1.under ok (S := S.bind ⟨b,a⟩) (b := c) r')
      rw [mapBind,mapBind] at body
      exact .split f' ty' (mx move) mot body close
    intro F l p up hi
    obtain ⟨c1,c0⟩ := close l
    rw [p.linear.add] at hi ⊢
    obtain ⟨w,s,q⟩ := px l p up.left hi.left
    obtain ⟨w',s',q'⟩ := pz l ((p.bind ok ⟨b,a⟩).bind ok ⟨c,e⟩) (upFrame (upFrame (b := ⟨b,a⟩) up.right c1) c0)
      (upCtx (b := ⟨c,e⟩) (upCtx (b := ⟨b,a⟩) hi.right c1) c0)
    exact ⟨_,.split (by rw [flatAct]; exact f) (.refl _) s s' (Usage.fits q' 1 c1) (Usage.fits q' 0 c0),
      Usage.add q (Usage.down (Usage.down q'))⟩
  | fam f _ q x =>
    intro j
    rw [atFam] at j ⊢
    obtain ⟨mx,sx,_⟩ := x (allMap j.indices)
    exact ⟨fun m => .useFam f (mx m) (by dsimp only [Accounting.filled]; rw [mapAt]; exact q.sub m),
      fun w => .fam (List.forall_mem_map.mpr (sx w).1) q,
      fun _ p _ _ => ⟨_,.fam,by rw [p.linear.empty]; exact Usage.self _⟩⟩
  | intro f t _ q x =>
    intro j
    rw [atIntro] at j ⊢
    obtain ⟨mx,sx,px⟩ := x (allMap j.fields)
    refine ⟨fun m => .useIntro f t (mx m) (by dsimp only [Accounting.filled]; rw [mapAt]; exact q.sub m),
      fun w => .intro f t (List.forall_mem_map.mpr (sx w).1) q (sx w).2,?_⟩
    intro F l p up hi
    obtain ⟨w,s,q⟩ := px l p up hi
    exact ⟨w,.intro f t s,q⟩
  | elim f lp lb _ _ _ x y z =>
    intro j
    rw [atElim] at j ⊢
    obtain ⟨_,_,_,⟨_,lp',lb',_,_,⟨_,n⟩,i⟩,s,_⟩ := Yuta.Typing.Types.elimination j.choose_spec
    obtain ⟨mx,sx,_⟩ := x ⟨_,n⟩
    obtain ⟨my,sy,py⟩ := y ⟨_,s⟩
    obtain ⟨mz,sz,pz⟩ := z (casesMem (allMap (armsAll lp' lb' i)))
    refine ⟨fun m => .useElim f lp lb (mx m) (my m) (mz m),?_,?_⟩
    · intro w
      refine .elim (sx w) (List.forall_mem_map.mpr fun b mem => ?_) (sy w)
      obtain ⟨z,hz,rfl⟩ := caseOfArm lp lb mem
      exact sz w z hz
    intro F l p up hi
    rw [p.linear.add] at hi ⊢
    obtain ⟨w,s,q⟩ := py l p up.left hi.left
    have bill := spentBill
    have bill' := fun ps => p.linear.bill (bill ps)
    obtain ⟨qs,alt,light⟩ := pz l p (fun _ m => up.right.arm ((bill _).pays m))
      (fun _ m => hi.right.arm ((bill' _).pays (List.mem_map_of_mem m)))
    refine ⟨_,.elim f lp (by simpa using lb) s ?_ (light.bill (bill' _)),Usage.add q (Usage.self _)⟩
    simp only [List.zip_map_right]; exact alt
  | nil =>
    exact ⟨fun _ => .useNil,fun _ => ⟨fun _ m => (nomatch m),.nil⟩,
      fun _ p _ _ => ⟨_,.nil,by rw [p.linear.empty]; exact Usage.self _⟩⟩
  | @cons S live x u b bs xs v _ q _ x' y =>
    rename_i j
    obtain ⟨mx,sx,px⟩ := x' (j _ (List.mem_cons_self ..))
    obtain ⟨my,sy,py⟩ := y (fun x n => j x (List.mem_cons_of_mem _ n))
    refine ⟨fun m => .useCons (mx m) (by dsimp only [Accounting.gives]; rw [atMap]; exact q.sub m) (my m),?_,?_⟩
    · intro w
      exact ⟨List.forall_mem_cons.mpr ⟨sx w,(sy w).1⟩,.cons q (sy w).2⟩
    intro F l p up hi
    rw [p.linear.add,p.linear.scale] at hi ⊢
    obtain ⟨w,s,q⟩ : ∃ w, (b.consumes = true → Spends (flat D.sig) S.ctx (S.at_ x) w) ∧ Within w (F u) :=
      onlyIf fun c => px (by simp [l,c]) p (up.left.arg c) (hi.left.arg c)
    obtain ⟨w',s',q'⟩ := py l p up.right hi.right
    exact ⟨_,.cons s s',Usage.add (Usage.scale _ q) q'⟩
  | empty => exact ⟨fun _ => .useEmpty,fun _ _ m => (nomatch m),fun _ _ _ _ => ⟨_,.empty,.nil⟩⟩
  | branch scope _ _ x y =>
    rename_i j
    obtain ⟨mx,sx,px⟩ := x (j _ (List.mem_cons_self ..))
    obtain ⟨my,sy,py⟩ := y (fun c n => j c (List.mem_cons_of_mem _ n))
    refine ⟨fun m => .useBranch scope (mx m) (my m),fun w => List.forall_mem_cons.mpr ⟨sx w,sy w⟩,?_⟩
    intro F l p up hi
    obtain ⟨w,s,q⟩ := px l p (up _ (List.mem_cons_self ..)) (hi _ (List.mem_cons_self ..))
    obtain ⟨qs,s',q'⟩ := py l p (fun p n => up p (List.mem_cons_of_mem _ n)) (fun p n => hi p (List.mem_cons_of_mem _ n))
    exact ⟨_,.branch scope s s',.cons q q'⟩

/-- A substitution preserves the type up to its action on the placed
context, the exact name bill, and copyability of the placed term. -/
theorem Judgment.move (ok : Ready D.sig) {live t A u} (j : Judgment D S t (fun ty use => ty A ∧ use live u))
    {r h} (m : Moved D r S.ctx h) :
    Judgment D (S.map r h) t (fun ty use => ty (run r A) ∧ use live u) ∧
    (Copyable D.sig (marks S.ctx) (S.at_ t) → Copyable D.sig (marks h) ((S.map r h).at_ t)) := by
  refine ⟨⟨?_,(j.2.preservation ok ⟨_,j.1⟩).1 m⟩,fun g => ?_⟩
  · rw [atMap]; exact substitution ok.tidy j.1 m.typed
  · rw [atMap]; exact g.sub m.images

/-- Placing the bodies exhibits the copying evidence and bounds actual
spending by the same linear image of the name bill. -/
theorem Judgment.place (ok : Ready D.sig) {t A u F} (j : Judgment D S t (fun ty use => ty A ∧ use true u))
    (st : Stands D S) (p : Pays D S F) (up : Upper S.frame u)
    (hi : Upper (Yuta.Typing.frame D.sig S.ctx) (F u)) :
    Shown D S.ctx (S.at_ t) ∧ ∃ w, Spends (flat D.sig) S.ctx (S.at_ t) w ∧ Within w (F u) := by
  obtain ⟨_,e,b⟩ := j.2.preservation ok ⟨_,j.1⟩
  exact ⟨e st,b rfl p up hi⟩

/-- Filling holes, weakening and substitution are one theorem: a map of the
entries without a body that keeps types and marks keeps what is accepted, and
the names pay the same. -/
theorem Admit.move (ok : Ready D.sig) {live t u} (a : Admit D S live t u) :
    ∀ {r h}, Has D.sig S.ctx (S.at_ t) → Moved D r S.ctx h → Admit D (S.map r h) live t u :=
  fun j m => (a.preservation ok j).1 m

/-- The types of the context may be replaced by equal ones. -/
theorem Admit.retype (ok : Ready D.sig) {live t u h} (a : Admit D S live t u) (j : Has D.sig S.ctx (S.at_ t)) (w : Formed D.sig h)
    (same : Retypes S.ctx h) :
    Admit D ⟨S.names,h,S.sub⟩ live t u := by
  have := a.move ok j (Renamed.same w same).moved
  have e : run Expr.var ∘ S.sub = S.sub := by funext i; simp [idRun]
  rwa [Scope.map,e] at this

#print axioms Admit.move

theorem Admit.shown (ok : Ready D.sig) {live t u} (a : Admit D S live t u) :
    Stands D S → Has D.sig S.ctx (S.at_ t) → Shown D S.ctx (S.at_ t) :=
  fun w j => (a.preservation ok j).2.1 w

/-- Putting the bodies in their places never costs more than the names do. -/
theorem Admit.pays (ok : Ready D.sig) {live t u} (a : Admit D S live t u) :
    ∀ {F}, live = true → Has D.sig S.ctx (S.at_ t) → Pays D S F → Upper S.frame u → Upper (Yuta.Typing.frame D.sig S.ctx) (F u) →
      ∃ w, Spends (flat D.sig) S.ctx (S.at_ t) w ∧ Within w (F u) :=
  fun l j => (a.preservation ok j).2.2 l

#print axioms Admit.shown
#print axioms Admit.pays
end Yuta.Admission
