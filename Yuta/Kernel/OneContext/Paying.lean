import Yuta.Kernel.OneContext.Rules
import Yuta.Kernel.Parameters.Unfold

/-! What a term pays for the names is a bound on what it pays for the entries
without a body once every visible body is in its place. -/
namespace OneContext
open UK2 UK3 Expr Param
open YutaUsage (Mode Fits Calls)
open UK3.Usage (Upper Lighter replaceTop replaceLinear replaceInsert)
open Param (Spends)

variable {D : Fams} {S : Scope} {F : Uses → Uses}

/-- `F` turns uses of the names into uses of the entries without a body. -/
structure Pays (D : Fams) (S : Scope) (F : Uses → Uses) : Prop where
  linear : Linear F
  capture : ∀ u, Capture S.frame u → Capture (Param.frame D.sig S.ctx) (F u)
  images : ∀ i m, S.names[i]? = some m → m.consumes = true → Spends (flat D.sig) S.ctx (S.sub i) (F (delta i))

theorem Pays.bind (ok : Ready D.sig) (p : Pays D S F) (b : Binder) : Pays D (S.bind b) (extend F) := by
  refine ⟨p.linear.extendUp,fun u h i a e => ?_,fun i m e c => ?_⟩
  · cases i with
    | zero => cases e; exact h 0 ⟨b.mode,.univ 0⟩ rfl
    | succ i => exact p.capture (tail u) (fun i a e => h (i+1) a e) i a e
  · cases i with
    | zero => rw [deltaHead p.linear]; exact .var (b := b) rfl
    | succ i => rw [deltaSucc,extendInsert]; exact weakenUse ok.tidy (flatClosed _) (p.images i m e c) b

theorem Pays.put (ok : Ready D.sig) (p : Pays D S F) {b : Binder} {x w} (ty : Types D.sig S.ctx x b.ty)
    (paid : b.mode.consumes = true → Spends (flat D.sig) S.ctx x w) (hi : Upper (Param.frame D.sig S.ctx) (times b.mode.weight w)) :
    Pays D (S.put b.mode x) (replaceTop w ∘ extend F) := by
  have one := plugOne ty paid hi
  have a := replaceLinear w
  have e := p.linear.extendUp
  refine ⟨⟨by simp [e.empty,a.empty],by simp [e.add,a.add],by simp [e.scale,a.scale],fun h => a.arms (e.arms h)⟩,fun u h => ?_,fun i m e' c => ?_⟩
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

theorem upCtx {b : Binder} {g} {u} (h : Upper (Param.frame D.sig g) (F (tail u))) (f : Fits b.mode (u 0)) :
    Upper (Param.frame D.sig (b::g)) (extend F u) := Upper.bind (b := b) (u := extend F u) h f

theorem onlyIf {P : Uses → Prop} {c : Prop} {u : Uses} (h : c → ∃ w, P w ∧ Within w u) : ∃ w, (c → P w) ∧ Within w u := by
  by_cases y : c
  · obtain ⟨w,s,k⟩ := h y; exact ⟨w,fun _ => s,k⟩
  · exact ⟨u,fun h => absurd h y,Usage.self _⟩

/-- Putting the bodies in their places never costs more than the names do. -/
theorem Admit.pays (ok : Ready D.sig) {live t u} (a : Admit D S live t u) :
    ∀ {F}, live = true → Has D.sig S.ctx (S.at_ t) → Pays D S F → Upper S.frame u → Upper (Param.frame D.sig S.ctx) (F u) →
      ∃ w, Spends (flat D.sig) S.ctx (S.at_ t) w ∧ Within w (F u) := by
  have sig := ok.tidy
  induction a using Admit.rec
    (motive_2 := fun S live ms xs u _ => ∀ {F}, live = true → (∀ x ∈ xs, Has D.sig S.ctx (S.at_ x)) → Pays D S F → Upper S.frame u →
      Upper (Param.frame D.sig S.ctx) (F u) → ∃ w, Actuals (flat D.sig) S.ctx ms (xs.map S.at_) w ∧ Within w (F u))
    (motive_3 := fun S live n key cs ps _ => ∀ {F}, live = true → (∀ c ∈ cs, Has D.sig S.ctx (S.at_ c.2.2)) → Pays D S F →
      (∀ p ∈ ps, Upper S.frame p.2) → (∀ p ∈ ps, Upper (Param.frame D.sig S.ctx) (F p.2)) →
      ∃ qs, Alternatives (flat D.sig) S.ctx n key (cs.map fun c => (c.1,c.2.1,S.at_ c.2.2)) qs ∧ Lighter qs (through F ps)) with
  | @var i S live l =>
    intro F _ _ p up _
    obtain ⟨m,e⟩ : ∃ m, S.names[i]? = some m := ⟨_,List.getElem?_eq_getElem l⟩
    have c := up.live i (by simp [delta]) ⟨m,.univ 0⟩ (by simp [Scope.frame,e])
    exact ⟨_,p.images i m e c,Usage.self _⟩
  | univ => intro F _ _ p _ _; exact ⟨_,.univ,by rw [p.linear.empty]; exact Usage.self _⟩
  | pi => intro F _ _ p _ _; exact ⟨_,by rw [atPi]; exact .pi,by rw [p.linear.empty]; exact Usage.self _⟩
  | sigma => intro F _ _ p _ _; exact ⟨_,by rw [atSigma]; exact .sigma,by rw [p.linear.empty]; exact Usage.self _⟩
  | fam => intro F _ _ p _ _; exact ⟨_,by rw [atFam]; exact .fam,by rw [p.linear.empty]; exact Usage.self _⟩
  | lam _ _ _ close _ y =>
    intro F l j p up hi
    rw [atLam] at j ⊢
    obtain ⟨u,v⟩ := needs j.choose_spec
    obtain ⟨c,cap⟩ := close l
    obtain ⟨w,s,k⟩ := y l v (p.bind ok _) (upFrame up c) (upCtx hi c)
    refine ⟨_,.lam (by rw [flatAct]; exact s) (Usage.fits k 0 c) (fun e => Usage.cap (Usage.down k) (p.capture _ (cap e))),Usage.down k⟩
  | @redex b S a _ live x v e u _ _ ty arg _ _ _ _ close _ x' y =>
    intro F l j p up hi
    rw [atRedex] at j ⊢
    rw [p.linear.add,p.linear.scale] at hi ⊢
    have c := close l
    obtain ⟨w,paid,k⟩ : ∃ w, (b.consumes = true → Spends (flat D.sig) S.ctx (S.at_ x) w) ∧ Within w (F v) :=
      onlyIf fun c => x' (by simp [l,c]) ⟨_,arg⟩ p (up.left.arg c) (hi.left.arg c)
    have p' := p.put ok (b := ⟨b,S.at_ a⟩) arg paid (hi.left.lower (Usage.scale _ k))
    have le : Within ((replaceTop w ∘ extend F) u) (plus (times b.weight (F v)) (F (tail u))) :=
      Usage.add (Usage.trans (Usage.weight c w) (Usage.scale _ k)) (Usage.self _)
    obtain ⟨z,s,q⟩ := y l j p' (Upper.bind (b := ⟨b,.univ 0⟩) up.right c) (hi.lower le)
    exact ⟨z,s,Usage.trans q le⟩
  | @app f k b a e S live u x v no fn _ _ _ x' y =>
    intro F l j p up hi
    rw [atApp no] at j ⊢
    rw [p.linear.add,p.linear.scale] at hi ⊢
    obtain ⟨_,_,_,_,_,z⟩ := needs j.choose_spec
    obtain ⟨w,s,q⟩ := x' l ⟨_,fn⟩ p up.left hi.left
    obtain ⟨w',s',q'⟩ : ∃ w, (b.consumes = true → Spends (flat D.sig) S.ctx (S.at_ x) w) ∧ Within w (F v) :=
      onlyIf fun c => y (by simp [l,c]) ⟨_,z⟩ p (up.right.arg c) (hi.right.arg c)
    refine ⟨_,.app (by rw [flatAct]; exact fn) (.refl _) s (.cons s' .nil),?_⟩
    rw [plusZero]; exact Usage.add q (Usage.scale _ q')
  | @pack b c _ _ S a _ live x u y v view _ _ _ _ _ _ x' y' =>
    intro F l j p up hi
    rw [atPack] at j ⊢
    rw [p.linear.add,p.linear.scale,p.linear.scale] at hi ⊢
    obtain ⟨_,_,_,_,_,_,jx,jy⟩ := packNeeds j
    obtain ⟨w,s,q⟩ : ∃ w, (b.consumes = true → Spends (flat D.sig) S.ctx (S.at_ x) w) ∧ Within w (F u) :=
      onlyIf fun c => x' (by simp [l,c]) ⟨_,jx⟩ p (up.left.arg c) (hi.left.arg c)
    obtain ⟨w',s',q'⟩ : ∃ w, (c.consumes = true → Spends (flat D.sig) S.ctx (S.at_ y) w) ∧ Within w (F v) :=
      onlyIf fun c => y' (by simp [l,c]) ⟨_,jy⟩ p (up.right.arg c) (hi.right.arg c)
    refine ⟨_,.pack (by rw [flatAct]; exact view) (.cons s (.cons s' .nil)),?_⟩
    rw [plusZero]; exact Usage.add (Usage.scale _ q) (Usage.scale _ q')
  | @split b c a e S live x' u m w t v f ty _ _ _ close x y z =>
    intro F l j p up hi
    rw [atSplit (.index (.sigma b c a e)) ⟨b,a⟩ ⟨c,e⟩] at j ⊢
    obtain ⟨n,z'⟩ := splitNeeds ok f j
    obtain ⟨c1,c0⟩ := close l
    rw [p.linear.add] at hi ⊢
    obtain ⟨w,s,q⟩ := x l ⟨_,f⟩ p up.left hi.left
    obtain ⟨w',s',q'⟩ := z l ⟨_,z'⟩ ((p.bind ok ⟨b,a⟩).bind ok ⟨c,e⟩) (upFrame (upFrame (b := ⟨b,a⟩) up.right c1) c0)
      (upCtx (b := ⟨c,e⟩) (upCtx (b := ⟨b,a⟩) hi.right c1) c0)
    exact ⟨_,.split (by rw [flatAct]; exact f) (.refl _) s s' (Usage.fits q' 1 c1) (Usage.fits q' 0 c0),
      Usage.add q (Usage.down (Usage.down q'))⟩
  | intro f t _ q x =>
    intro F l j p up hi
    rw [atIntro] at j ⊢
    obtain ⟨_,_,_,_,i⟩ := declNeeds j
    obtain ⟨w,s,q⟩ := x l (allMap (instHas i)) p up hi
    exact ⟨w,.intro f t s,q⟩
  | elim f lp lb _ _ _ x y z =>
    intro F l j p up hi
    rw [atElim] at j ⊢
    obtain ⟨_,_,_,_,lp',lb',s,_,_,n,i⟩ := declNeeds j
    rw [p.linear.add] at hi ⊢
    obtain ⟨w,s,q⟩ := y l ⟨_,s⟩ p up.left hi.left
    have bill := spentBill
    have bill' := fun ps => p.linear.bill (bill ps)
    obtain ⟨qs,alt,light⟩ := z l (casesMem (allMap (armsAll lp' lb' i))) p (fun _ m => up.right.arm ((bill _).pays m))
      (fun _ m => hi.right.arm ((bill' _).pays (List.mem_map_of_mem m)))
    refine ⟨_,.elim f lp (by simpa using lb) s ?_ (light.bill (bill' _)),Usage.add q (Usage.self _)⟩
    simp only [List.zip_map_right]; exact alt
  | nil => rename_i F _ _ p _ _; exact ⟨_,.nil,by rw [p.linear.empty]; exact Usage.self _⟩
  | @cons S live x u b bs xs v _ _ _ x' y =>
    rename_i F l j p up hi
    rw [p.linear.add,p.linear.scale] at hi ⊢
    obtain ⟨w,s,q⟩ : ∃ w, (b.consumes = true → Spends (flat D.sig) S.ctx (S.at_ x) w) ∧ Within w (F u) :=
      onlyIf fun c => x' (by simp [l,c]) (j _ (List.mem_cons_self ..)) p (up.left.arg c) (hi.left.arg c)
    obtain ⟨w',s',q'⟩ := y l (fun x n => j x (List.mem_cons_of_mem _ n)) p up.right hi.right
    exact ⟨_,.cons s s',Usage.add (Usage.scale _ q) q'⟩
  | empty => exact ⟨_,.empty,.nil⟩
  | branch scope _ _ x y =>
    rename_i F l j p up hi
    obtain ⟨w,s,q⟩ := x l (j _ (List.mem_cons_self ..)) p (up _ (List.mem_cons_self ..)) (hi _ (List.mem_cons_self ..))
    obtain ⟨qs,s',q'⟩ := y l (fun c n => j c (List.mem_cons_of_mem _ n)) p (fun p n => up p (List.mem_cons_of_mem _ n)) (fun p n => hi p (List.mem_cons_of_mem _ n))
    exact ⟨_,.branch scope s s',.cons q q'⟩

#print axioms Admit.pays
end OneContext
