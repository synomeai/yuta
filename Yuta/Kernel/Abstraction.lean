import Yuta.Kernel.ClosedElimination

/-! The abstraction theorem: a typed term keeps every relation that is given
for the hidden types. The proof is by the size of the term, because what a
motive does below its unused binders is typed again there. -/
namespace Yuta.Admission.Many
open Yuta.Term Yuta.Metatheory Expr
open Yuta.Typing (Decl Meet self Sig Types Insts Formed Ready TypeOf given)

/-! ### Size, which renaming does not change -/

def mass : Expr → Nat
  | .univ _ | .var _ | .global _ => 1
  | .pi _ _ a t | .sigma _ _ a t | .lam _ _ a t => mass a + mass t + 1
  | .app f x => mass f + mass x + 1
  | .pack s x y => mass s + mass x + mass y + 1
  | .split x m t => mass x + mass m + mass t + 1
  | .fam _ xs | .intro _ _ xs => (xs.map mass).sum + 1
  | .elim _ _ m bs x => mass m + (bs.map mass).sum + mass x + 1

theorem massRenamed {s} (r : Renaming s) (t : Expr) : mass (run s t) = mass t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ {s}, Renaming s → (xs.map (run s)).map mass = xs.map mass) generalizing s with
  | var i => obtain ⟨j,e⟩ := r i; rw [runVar,e]; simp only [mass]
  | univ => rw [runUniv]
  | global => rw [runGlobal]
  | pi _ _ _ _ a b | lam _ _ _ _ a b | sigma _ _ _ _ a b => simp only [runPi,runLam,runSigma,mass,a r,b r.up]
  | app _ _ a b => simp only [runApp,mass,a r,b r]
  | pack _ _ _ a b c => simp only [runPack,mass,a r,b r,c r]
  | split _ _ _ a b c => simp only [runSplit,mass,a r,b r.up,c r.up.up]
  | fam _ _ a => simp only [runFam,mass,a r]
  | intro _ _ _ a => simp only [runIntro,mass,a r]
  | elim _ _ _ _ _ a b c => simp only [runElim,mass,a r,b r,c r]
  | nil => intros; rfl
  | cons _ _ a b => rename_i r; simp only [List.map_cons,a r,b r]

theorem massLift (n t) : mass (lift n t) = mass t := by rw [← runShift]; exact massRenamed (shiftRenaming n) t

theorem Under.mass {n t b} (w : Under n t b) : Many.mass b ≤ Many.mass t := by
  induction w with
  | bare => exact Nat.le_refl _
  | under _ ih => simp only [Many.mass,massLift]; omega

theorem massMem {x : Expr} {xs : List Expr} (h : x ∈ xs) : mass x ≤ (xs.map mass).sum := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons]
    cases h with
    | head => omega
    | tail _ h => have := ih h; omega

/-! ### Typing below unused binders -/

section
variable {d : Sig} {g : Ctx}

/-- The type of a term is equal to one that is typed itself. -/
structure Regular (d : Sig) : Prop where
  tidy : Yuta.Typing.Tidy d
  type : ∀ {g t a}, Formed d g → Types d g t a → ∃ b, Join a b ∧ TypeOf d g b

theorem Regular.of (ok : Ready d) : Regular d := by
  refine ⟨ok.tidy,fun {g t a} w j => ?_⟩
  cases Yuta.Typing.inferType ok w t with
  | no bad => exact absurd ⟨_,j⟩ bad
  | yes b k f => exact ⟨b,Yuta.Typing.typeUnique j k,f⟩

/-- The parameters in the type of a subject are typed, up to conversion. -/
theorem parameters (R : Regular d) (w : Formed d g) {x ty key ix f} (found : d.find key = some f)
    (j : Types d g x ty) (v : Join ty (.fam key ix)) :
    ∃ zs, Meet (ix.take f.params) zs ∧ Insts d g [] ((f.shape.indices.take f.params).map Binder.index) zs := by
  obtain ⟨b,e,_,k⟩ := R.type w j
  obtain ⟨_,l,r⟩ := v.symm.trans e
  obtain ⟨ys,rfl,m⟩ := Yuta.Typing.starFam l
  exact ⟨_,m.take _,((Yuta.Typing.Types.args found (Yuta.Typing.multiType R.tidy k r)).params (Yuta.Typing.uniformLength (R.tidy.fams _ _ found).1)).1⟩

/-- What a term does below its unused binders has the type below them. -/
theorem below (R : Regular d) {k n t Ps ps zs a} (i : Yuta.Typing.Idle n t) (len : zs.length = n) (j : Types d g t (given k [] Ps ps a))
    (args : Insts d g [] (Ps.map Binder.index) zs) (m : Meet ps zs) : ∃ b, Under n t b ∧ Types d g b a := by
  obtain ⟨b,w⟩ := Under.of i
  have := w.star zs len []
  rw [List.append_nil] at this
  exact ⟨b,w,Yuta.Typing.multiType R.tidy (Yuta.Typing.applyGiven j args .nil m) this⟩
end

theorem idleArm {d : Sig} {g : Ctx} {n Ps key ps m} {cs : Yuta.Metatheory.Cases} (ok : Yuta.Typing.Arms d g n Ps key ps m cs) {z} (mem : z ∈ cs) : Yuta.Typing.Idle n z.2.2 := by
  induction cs with
  | nil => cases mem
  | cons _ _ ih =>
    cases ok with
    | branch _ i _ r =>
      cases mem with
      | head => exact i
      | tail _ h => exact ih r h

/-- A term is unchanged by `θ` when it names no family that `θ` renames. The
part below unused binders is then unchanged too. -/
theorem Under.act {θ : SigMap} (cl : θ.Closed) {n t b} (w : Under n t b) (h : θ.act t = t) : θ.act b = b := by
  induction w with
  | bare => exact h
  | under _ ih =>
    rw [SigMap.act,SigMap.actLift cl] at h
    have := congrArg (Yuta.Term.subst [.univ 0]) (Expr.lam.inj h).2.2.2
    rw [Yuta.Typing.dropOne,Yuta.Typing.dropOne] at this
    exact ih this

theorem actMem {θ : SigMap} {xs : List Expr} (h : xs.map θ.act = xs) : ∀ x ∈ xs, θ.act x = x :=
  List.map_inj_left.mp (h.trans (List.map_id xs).symm)

/-! ### Contexts -/

variable {ι : Type} [Conv]
/-- Values of a context, related at its types. -/
abbrev Valid (T : Yuta.Typing.Table) (G H : Reading ι) := Logical.Valid (Logical.Member (Means T G H))

theorem Valid.bind {T : Yuta.Typing.Table} {G H : Reading ι} {s : Env ι} {g a b x P} (v : Valid T G H s g) (h : Means T G H (image s a) P) (m : P x) :
    Valid T G H (Many.bind s x) (⟨b,a⟩::g) :=
  Logical.Valid.extend (a := a) (x := x) v ⟨P,h,m⟩

/-- Whatever the parameters of a declared family are, its fields have meanings.
Families that `θ` renames are left out. -/
def Adequate (d : Sig) (T : Yuta.Typing.Table) (θ : SigMap) (G : Reading ι) : Prop := ∀ key f, d.find key = some f → θ.fam key = key → T.find key = some f ∧ key ≠ self ∧
  ∀ H, Given H → (∀ A P, G A P → H A P) → ∀ ps, Args (Means T G H) base ((f.shape.indices.take f.params).map Binder.index) ps →
    Frame f.params (Small T G) key f.shape ps

theorem imageEq (s : Env ι) (t : Expr) : image s t = fun i => run (s i) t := rfl
theorem bindOpen (s : Env ι) (x : Tup ι) (t : Expr) : image (Many.bind s x) t = fun k => Yuta.Term.subst [x k] (run (up (s k)) t) :=
  funext fun _ => (Compute.beta ..).symm
theorem rowImage (i : ι) (ts : List Expr) (ys : List (Tup ι)) : row i (ts.map (image (after base ys))) = ts.map (Yuta.Term.subst (row i ys)) := by
  simp only [row,List.map_map]
  exact List.map_congr_left fun t _ => by simp only [Function.comp_apply,image,after,overPlug,runPlug]
theorem imageAt (s : Env ι) (t : Expr) (i : ι) : image s t i = run (s i) t := rfl


theorem Same.run {a b : Expr} (h : Join a b) (s : Env ι) : Same (image s a) (image s b) := .of fun i => h.runBoth (s i)

section
variable [Inhabited ι] {T : Yuta.Typing.Table} {G H : Reading ι} (gg : Given G) (good : Given H) (low : ∀ A P, G A P → H A P)
include gg good low

omit gg low in
theorem Args.lower {I : Reading ι} (h : ∀ {A P}, I A P → Means T G H A P) {s : Env ι} {bs xs} (a : Args (Means T G H) s bs xs) (t : TelOK I s bs) :
    Args I s bs xs :=
  Telescope.Args.lower a t (fun p q => Interp.unique good p (h q))

theorem Args.fields {key : String} {f : Decl} {ps} (found : T.find key = some f) (ne : key ≠ self)
    (F : Frame f.params (Small T G) key f.shape ps) {s : Env ι} {fs xs r} (a : Args (Means T G H) s (fs.map (Field.binding key)) xs)
    (t : RowOK (Small T G) (Data f.params (Small T G) key f.shape) (Fine f.params (Small T G) f.shape ps) r s fs) :
    Fields (Small T G) (Data f.params (Small T G) key f.shape) s fs xs ∧
      Fine f.params (Small T G) f.shape ps (r.map (image (after s xs.reverse))) := by
  induction fs generalizing s xs with
  | nil => cases a; exact ⟨.nil,t⟩
  | cons x fs ih =>
    cases a with
    | cons a b c =>
      cases x with
      | stored v =>
        obtain ⟨⟨Q,q⟩,t⟩ := t
        cases Interp.unique good a (Small.lift low q)
        obtain ⟨l,m⟩ := ih c (t _ _ q b)
        exact ⟨.stored q b l,by rw [List.reverse_cons,after_append]; exact m⟩
      | child m ix =>
        have fam : Means T G H (image s (Field.binding key (.child m ix)).ty) (Data f.params (Small T G) key f.shape (ix.map (image s))) :=
          .step (.eq fun i => by simp [image,Field.binding]) (Interp.fam _ found ne (smallTame gg) (fun _ _ h => h.lift low) ⟨ps,F,t.1⟩)
        cases Interp.unique good a fam
        obtain ⟨l,m⟩ := ih c (t.2 _ b)
        exact ⟨.child b l,by rw [List.reverse_cons,after_append]; exact m⟩

omit gg good low [Inhabited ι] in
/-- Values for a closed telescope. -/
theorem argsOf {d g} {s : Env ι} {seen bs xs} (one : ∀ x ∈ xs, ∀ a, Types d g x a → ∃ P, Means T G H (image s a) P ∧ P (image s x))
    (j : Insts d g seen bs xs) (cl : ClosedTel seen.length bs) :
    Args (Means T G H) (after base (seen.map (image s))) bs (xs.map (image s)) := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons b bs ih =>
    cases j with
    | cons a k =>
      obtain ⟨P,p,m⟩ := one _ (List.mem_cons_self ..) _ a
      refine .cons (.step (.eq fun k => ?_) p) m (ih (fun x h => one x (List.mem_cons_of_mem _ h)) k cl.cons.2)
      simp only [image,runOver]
      have := cl.cons.1.any (xs := seen.map (run (s k))) (by simp) .var (s k)
      simpa [after,row,Function.comp_def] using this

omit gg low in
theorem level {l} {A : Tup ι} {P} (p : Means T G H (fun _ => .univ l) P) (m : P A) : Level T G l A := by
  cases (p.ofUniv good (k := l) (.refl _)).1; exact m

/-- **A family type has a meaning** once its indices are values of their types. -/
theorem famLevel {d : Sig} (sig : Yuta.Typing.Tidy d) {θ : SigMap} (ad : Adequate d T θ G) {key f} {xs : List (Tup ι)} (found : d.find key = some f)
    (kept : θ.fam key = key) (h : Args (Means T G H) base (f.shape.indices.map Binder.index) xs) : Level T G 0 fun i => .fam key (row i xs) := by
  obtain ⟨tf,ne,frame⟩ := ad _ _ found kept
  have lx := Yuta.Typing.uniformLength (sig.fams _ _ found).1
  rw [Yuta.Typing.indicesCut] at h
  obtain ⟨a,b⟩ := Args.split h
  simp only [List.length_map,List.length_take,Nat.min_eq_left lx] at a b
  have F := frame H good low _ a
  exact levelIff.mpr ⟨_,Interp.fam (Small T G) tf ne (smallTame gg) (fun _ _ h => h) ⟨_,F,.refl _,Args.lower good (fun h => h.lift low) b F.2.1⟩⟩

/-- **A constructor builds a member** once its fields are values of their types. -/
theorem introMeans {d : Sig} (sig : Yuta.Typing.Tidy d) {θ : SigMap} (ad : Adequate d T θ G) {key f j r} {ys : List (Tup ι)} (found : d.find key = some f)
    (kept : θ.fam key = key) (tag : f.shape.rows[j]? = some r) (h : Args (Means T G H) base (r.fields.map (Field.binding key)) ys) :
    ∃ P, Means T G H (fun i => .fam key (r.result.map (Yuta.Term.subst (row i ys).reverse))) P ∧ P fun i => .intro key j (row i ys) := by
  obtain ⟨tf,ne,frame⟩ := ad _ _ found kept
  obtain ⟨un,_⟩ := sig.fams _ _ found
  have lx := Yuta.Typing.uniformLength un
  have mem := List.mem_of_getElem? tag
  have kept := Yuta.Typing.uniformRow un mem
  have len : ys.length = r.fields.length := by simpa using h.length
  rw [← List.take_append_drop f.params r.fields,List.map_append,kept.fields,List.map_map,
    show Field.binding key ∘ (fun a => Field.stored (Binder.index a)) = Binder.index from rfl] at h
  obtain ⟨a,b⟩ := Args.split h
  simp only [List.length_map,List.length_take,Nat.min_eq_left lx] at a b
  have F := frame H good low _ a
  obtain ⟨fields,i⟩ := Args.fields gg good low tf ne F b (F.2.2 r mem)
  rw [← after_append,← List.reverse_append,List.take_append_drop] at i
  refine ⟨_,.step (.eq fun k => ?_) (Interp.fam _ tf ne (smallTame gg) (fun _ _ h => h.lift low) ⟨_,F,i⟩),?_⟩
  · rw [rowImage,row,row,List.map_reverse]
  · refine .fold ⟨j,r,ys,tag,.refl _,?_,.refl _,fields⟩
    rw [← List.map_take,kept.result]
    intro i
    have := Yuta.Typing.paramValues (n := f.params) (xs := Many.row i ys) (by simp [len]; exact kept.length lx)
    rw [rowImage,show Many.row i ys.reverse = (Many.row i ys).reverse from List.map_reverse ..,show r.fields.length = (Many.row i ys).length by simp [len],this]
    simpa [Many.row,List.map_take] using Each.refl Conv.refl _

variable {d : Sig} (R : Regular d) (shut : d.holes = []) {θ : SigMap} (cl : θ.Closed) (ad : Adequate d T θ G)
include R shut cl ad

theorem fundamental (n : Nat) : ∀ t, mass t ≤ n → θ.act t = t → ∀ {g a}, Types d g t a → Formed d g →
    Logical.Preserves (Means T G H) g t a := by
  induction n with
  | zero => intro t h; cases t <;> simp [mass] at h
  | succ n deep =>
  intro t le hk g a j
  have sig := R.tidy
  induction j using Types.induct (motive_2 := fun _ _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | nil | cons | empty | branch => trivial
  | conv _ c ih =>
    intro w s v
    obtain ⟨P,p,m⟩ := ih le hk w s v
    exact ⟨P,.step (Same.run c s).symm p,m⟩
  | var e =>
    intro _ s v
    obtain ⟨P,p,m⟩ := v _ _ e
    exact ⟨P,p,by simpa only [imageEq,runVar] using m⟩
  | global e => simp [Yuta.Typing.Selected,Sig.hole?,shut] at e
  | univ =>
    rename_i l
    intro _ s _
    simp only [imageEq,runUniv]
    exact ⟨_,.univ trivial,levelIff.mpr ⟨_,.univ (Nat.lt_succ_self l)⟩⟩
  | pi a b =>
    rename_i i _ u j _ _ _
    simp only [mass] at le
    simp only [SigMap.act,Expr.pi.injEq,true_and] at hk
    intro w s v
    obtain ⟨_,p,m⟩ := deep _ (by omega) hk.1 a w s v
    simp only [imageEq,runUniv] at p
    obtain ⟨P,hP,up'⟩ := (level good p m).means low
    refine ⟨_,.step (.eq fun _ => runUniv ..) (.univ trivial),levelIff.mpr ?_⟩
    simp only [imageEq,runPi]
    refine ⟨_,.pi (fun x Q => P x ∧ Interp T G (Level T G) (· < max i j)
      (fun k => Yuta.Term.subst [x k] (run (up (s k)) u)) Q) (up' _ (Nat.le_max_left _ _)) ?_ fun _ _ h => h.2⟩
    intro x hx
    obtain ⟨_,q,m⟩ := deep _ (by omega) hk.2 b (.cons w a) _ (Valid.bind v hP hx)
    simp only [imageEq,runUniv] at q
    obtain ⟨Q,_,z⟩ := (level good q m).means low
    exact ⟨Q,hx,by simpa only [bindOpen] using z _ (Nat.le_max_right _ _)⟩
  | sigma a b =>
    rename_i i _ u j _ _ _
    simp only [mass] at le
    simp only [SigMap.act,Expr.sigma.injEq,true_and] at hk
    intro w s v
    obtain ⟨_,p,m⟩ := deep _ (by omega) hk.1 a w s v
    simp only [imageEq,runUniv] at p
    obtain ⟨P,hP,up'⟩ := (level good p m).means low
    refine ⟨_,.step (.eq fun _ => runUniv ..) (.univ trivial),levelIff.mpr ?_⟩
    simp only [imageEq,runSigma]
    refine ⟨_,.sigma (fun x Q => P x ∧ Interp T G (Level T G) (· < max i j)
      (fun k => Yuta.Term.subst [x k] (run (up (s k)) u)) Q) (up' _ (Nat.le_max_left _ _)) ?_ fun _ _ h => h.2⟩
    intro x hx
    obtain ⟨_,q,m⟩ := deep _ (by omega) hk.2 b (.cons w a) _ (Valid.bind v hP hx)
    simp only [imageEq,runUniv] at q
    obtain ⟨Q,_,z⟩ := (level good q m).means low
    exact ⟨Q,hx,by simpa only [bindOpen] using z _ (Nat.le_max_right _ _)⟩
  | lam a b =>
    rename_i e u _ _ _
    simp only [mass] at le
    simp only [SigMap.act,Expr.lam.injEq,true_and] at hk
    intro w s v
    obtain ⟨_,p,m⟩ := deep _ (by omega) hk.1 a w s v
    simp only [imageEq,runUniv] at p
    obtain ⟨P,hP,_⟩ := (level good p m).means low
    simp only [imageEq,runPi,runLam]
    have body : ∀ x, P x → ∃ Q, Means T G H (fun k => Yuta.Term.subst [x k] (run (up (s k)) u)) Q ∧
        Q fun k => Yuta.Term.subst [x k] (run (up (s k)) e) := by
      intro x hx
      simpa only [bindOpen] using deep _ (by omega) hk.2 b (.cons w a) _ (Valid.bind v hP hx)
    refine ⟨_,.pi (fun x Q => P x ∧ Means T G H (fun k => Yuta.Term.subst [x k] (run (up (s k)) u)) Q) hP
      (fun x hx => (body x hx).imp fun _ h => ⟨hx,h.1⟩) fun _ _ h => h.2,?_⟩
    rintro x hx Q ⟨_,q⟩
    obtain ⟨Q',q',n⟩ := body x hx
    cases Interp.unique good q q'
    exact q.closed good (.of fun i => (Par.join (.beta (.same _) (.same _))).symm) n
  | app a c b =>
    rename_i k b₀ a₀ e x _ _
    simp only [mass] at le
    simp only [SigMap.act,Expr.app.injEq] at hk
    intro w s v
    obtain ⟨P,p,m⟩ := deep _ (by omega) hk.1 a w s v
    obtain ⟨P',R,a',t,q,rfl⟩ := p.ofPi good (k := k) (b := b₀) (a := image s a₀) (e := fun i => run (up (s i)) e)
      ((Same.run c s).trans (.eq fun i => runPi ..))
    cases b with
    | cons x _ =>
      rw [runEmpty,id_eq] at x
      obtain ⟨_,x,n⟩ := deep _ (by omega) hk.2 x w s v
      cases Interp.unique good a' x
      obtain ⟨Q,hQ⟩ := t _ n
      exact ⟨Q,.step (.eq fun i => runSub ..) (q _ _ hQ),by simpa only [imageEq,runApp] using m _ n _ hQ⟩
  | pack a c b =>
    rename_i lv b₀ c₀ a₀ e x y _ _
    simp only [mass] at le
    simp only [SigMap.act,Expr.pack.injEq] at hk
    intro w s v
    obtain ⟨_,p,m⟩ := deep _ (by omega) hk.1 a w s v
    simp only [imageEq,runUniv] at p
    obtain ⟨P,hP,_⟩ := (level good p m).means low
    refine ⟨P,hP,?_⟩
    obtain ⟨P',R,a',t,q,rfl⟩ := hP.ofSigma good (k := b₀) (b := c₀) (a := image s a₀) (e := fun i => run (up (s i)) e)
      ((Same.run c s).trans (.eq fun i => runSigma ..))
    cases b with
    | cons x r =>
      cases r with
      | cons y _ =>
        rw [runEmpty,id_eq] at x
        obtain ⟨_,x,n⟩ := deep _ (by omega) hk.2.1 x w s v
        obtain ⟨_,y,k⟩ := deep _ (by omega) hk.2.2 y w s v
        cases Interp.unique good a' x
        refine ⟨_,_,_,.eq fun i => runPack ..,n,fun Q hQ => ?_⟩
        cases Interp.unique good (.step (.eq fun i => (runSub ..).symm) y) (q _ _ hQ)
        exact k
  | split j c hm he =>
    rename_i g x ty b c' a u m lv e _ _ _
    simp only [mass] at le
    simp only [SigMap.act,Expr.split.injEq] at hk
    intro w s v
    -- The type of the pair, in a form that is typed itself.
    obtain ⟨S,k,f⟩ := R.type w j
    obtain ⟨_,l,r⟩ := c.symm.trans k
    obtain ⟨a',u',rfl,_,_⟩ := l.sigma
    have f : TypeOf d g (.sigma b c' a' u') := f.imp fun _ f => Yuta.Typing.multiType sig f r
    obtain ⟨⟨lv,hm⟩,he⟩ := Yuta.Typing.Has.split R.tidy (j.conv (k.trans r.join)) ⟨_,.split j c hm he⟩
    obtain ⟨P,p,hx⟩ := deep _ (by omega) hk.1 (j.conv (k.trans r.join)) w s v
    obtain ⟨_,q,n⟩ := deep _ (by omega) hk.2.1 hm (f.elim fun _ f => .cons w f) _ (Valid.bind v p hx)
    simp only [imageEq,runUniv] at q
    obtain ⟨Q,hQ,_⟩ := (level good q n).means low
    have hQ' : Means T G H (image s (Yuta.Term.subst [x] m)) Q := .step (.eq fun i => by rw [bindOpen]; exact runSub ..) hQ
    refine ⟨Q,hQ',?_⟩
    obtain ⟨P',R,ha,t,q,rfl⟩ := p.ofSigma good (k := b) (b := c') (a := image s a') (e := fun i => run (up (s i)) u') (.eq fun i => runSigma ..)
    obtain ⟨s',y,z',red,hy,hz⟩ := hx
    obtain ⟨R1,hR⟩ := t _ hy
    have second := q _ _ hR
    rw [← bindOpen] at second
    obtain ⟨B,hB,n⟩ := deep _ (by omega) hk.2.2 he (Yuta.Typing.pairScope w f) _ ((Valid.bind v ha hy).bind second (hz _ hR))
    have eB : Same (image (Many.bind (Many.bind s y) z') (exposePair (.sigma b c' a' u') m)) (image s (Yuta.Term.subst [x] m)) := by
      refine .trans (u := fun i => Yuta.Term.subst [.pack (run (s i) (.sigma b c' a' u')) (y i) (z' i)] (run (up (s i)) m)) (.eq fun i => ?_) ?_
      · show run (Yuta.Metatheory.Sub.put (Yuta.Metatheory.Sub.put (s i) (y i)) (z' i)) _ = _
        rw [← Compute.two,runExpose,unpack_expose]
      · refine .trans (Same.open _ fun i => ?_) (.eq fun i => (runSub (s i) [x] m).symm)
        have := Conv.symm (red i)
        simpa only [erase] using this
    cases hB.agree good hQ' eB
    refine hQ'.closed good (.symm (.trans (u := fun i => Yuta.Term.subst [z' i,y i] (run (up (up (s i))) e)) (fun i => ?_)
      (.eq fun i => Compute.two ..))) n
    simp only [runSplit,erase]
    refine Conv.trans (Conv.split (red i)) (Conv.of (Par.join ?_))
    simp only [erase,eraseSub,List.map_cons,List.map_nil]
    exact .pair (.same _) (.same _) (.same _)
  | fam found args =>
    rename_i key f _ xs _
    simp only [mass] at le
    simp only [SigMap.act,Expr.fam.injEq] at hk
    intro w s v
    have sc := (sig.fams _ _ found).2
    simp only [familyScoped,Bool.and_eq_true] at sc
    have h := argsOf (s := s) (fun x h a j => deep x (by have := massMem h; omega) (actMem hk.2 _ h) j w s v) args (fixedTel sc.1.2)
    exact ⟨_,.step (.eq fun _ => runUniv ..) (.univ trivial),(levelClosed 0) (.eq fun k => by simp [Many.row]) (famLevel gg good low sig ad found hk.1 h)⟩
  | intro found tag args =>
    rename_i key f j row g xs _
    simp only [mass] at le
    simp only [SigMap.act,Expr.intro.injEq,true_and] at hk
    intro w s v
    have sc := (sig.fams _ _ found).2
    simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at sc
    obtain ⟨closed,tele⟩ := sc.2 row (List.mem_of_getElem? tag)
    have h := argsOf (s := s) (fun x h a j => deep x (by have := massMem h; omega) (actMem hk.2 _ h) j w s v) args (fixedTel tele)
    have len : xs.length = row.fields.length := by simpa using h.length
    obtain ⟨P,p,m⟩ := introMeans gg good low sig ad found hk.1 tag h
    refine ⟨P,.step (.eq fun k => ?_) p,(p.closed good) (.eq fun k => by simp [Many.row]) m⟩
    simp only [imageEq,runFam,List.map_map]
    congr 1
    refine List.map_congr_left fun t m => ?_
    have cl : Closed row.fields.length t := fixedRun (List.all_eq_true.mp closed _ m)
    simp only [Function.comp_apply,runOver]
    simpa [after,Many.row,Function.comp_def,← overPlug,← runPlug] using cl.any (xs := (xs.map (run (s k))).reverse) (by simp [len]) (s k) .var
  | elim found routes arms jx c len i jm ja =>
    rename_i key f g x ty ix m lv p bs _ _ _
    simp only [mass] at le
    simp only [SigMap.act,Expr.elim.injEq,true_and] at hk
    intro w s v
    obtain ⟨tf,ne,frame⟩ := ad _ _ found hk.1
    obtain ⟨un,sc⟩ := sig.fams _ _ found
    have lx := Yuta.Typing.uniformLength un
    have fixed := Yuta.Typing.motiveFixed sc lx
    simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at sc
    obtain ⟨P,px,hx⟩ := deep _ (by omega) hk.2.2.2 jx w s v
    obtain ⟨f',I,ys,tf',tame,sub,near,⟨ps,F,fine⟩,rfl⟩ := px.ofFam good ne (key := key) (xs := ix.map (image s))
      ((Same.run c s).trans (.eq fun i => by simp))
    cases tf.symm.trans tf'
    obtain ⟨zs,mz,iz⟩ := parameters R w found jx c
    have lz : zs.length = f.params := by have := Yuta.Typing.instLength iz; simp at this; omega
    obtain ⟨m₀,wm,jm⟩ := below R i lz jm iz mz
    obtain ⟨Pm,tm,hm⟩ := deep _ (by have := wm.mass; omega) (wm.act cl hk.2.1) jm w s v
    have at_ : Meets ps ((ix.take f.params).map (image s)) := by
      have := fine.1.symm.trans (near.take f.params).symm
      rwa [← List.map_take] at this
    have tm : Means T G H (image (after base ((ix.take f.params).map (image s)).reverse) (Yuta.Typing.motiveTy key f lv)) Pm := by
      refine .step (.eq fun k => ?_) tm
      have cl : Closed f.params (Yuta.Typing.motiveTy key f lv) := fun s => fixed s lv
      simp only [runOver]
      simpa [imageAt,after,Many.row,Function.comp_def] using cl.any (xs := ((ix.take f.params).map (run (s k))).reverse) (by simpa using len) .var (s k)
    have mot := fun ix x (a : Fine f.params I f.shape ps ix) (b : Data f.params I key f.shape ix x) =>
      motiveAt good low tf ne tame sub F at_ (fun i => wm.run (s i)) lx tm hm a b
    have hx' : Data f.params I key f.shape ys (image s x) := by rw [← dataStable near]; exact hx
    obtain ⟨Q,q⟩ := mot _ _ fine hx'
    refine ⟨Q,.step (.trans (.eq fun i => ?_) (applied_same near (.refl (image s x)))) q,?_⟩
    · simp [runApps,Function.comp_def,applied]
    have done := eliminate good tf ne tame sub F at_ (p := p) (bs := bs.map (image s)) rfl mot lx ?_ (fun row m => Yuta.Typing.uniformRow un m) ?_ hx' fine.1 Q q
    · exact q.closed good (.eq fun i => by simp [imageAt,Function.comp_def]) done
    · intro j row tag
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp tag
      have hb := List.getElem?_eq_getElem (show j < bs.length by omega)
      have hp := List.getElem?_eq_getElem (show j < p.length by omega)
      have here : ((row,j),p[j],bs[j]) ∈ f.shape.rows.zipIdx.zip (p.zip bs) := List.mem_of_getElem? (zipAt (i := j) (by simp [tag]) (zipAt hp hb))
      obtain ⟨sc,scope,jb⟩ := Yuta.Typing.selected ja here
      have idle : Yuta.Typing.Idle f.params bs[j] := idleArm ja here
      obtain ⟨b₀,wb,jb⟩ := below R idle lz jb iz mz
      obtain ⟨B,tb,hb'⟩ := deep _ (by have := wb.mass; have := massMem (List.getElem_mem (show j < bs.length by omega)); omega) (wb.act cl (actMem hk.2.2.1 _ (List.getElem_mem _))) jb w s v
      exact ⟨_,image s b₀,_,sc,B,by rw [List.getElem?_map,hb]; rfl,hp,scope,tb,hb',fun i => wb.run (s i)⟩
    · intro row mem
      have := Yuta.Typing.scopedDrop f.params 0 (sc.2 row mem).2 (by simpa using (Yuta.Typing.uniformRow un mem).length lx)
      rw [Nat.zero_add,← List.map_drop] at this
      exact ⟨fixedTel this,fun a h => fixedRun (List.all_eq_true.mp (sc.2 row mem).1 _ h)⟩

/-- The relation keeps the original cross-coordinate constraint while
recovering reduction closure and normalization at every coordinate. -/
theorem fundamentalReducible {g t a} (fixed : θ.act t = t) (j : Types d g t a) (w : Formed d g)
    (s : Env ι) (v : Valid T G H s g) (typed : Yuta.Typing.Adequate d T)
    (red : ∀ i, Yuta.Typing.Valid T {} (s i) g) :
    ∃ P R, Means T G H (image s a) P ∧ Refinement P R ∧ R (image s t) := by
  obtain ⟨P,p,m⟩ := fundamental gg good low R shut cl ad _ t (Nat.le_refl _) fixed j w s v
  obtain ⟨Q,q,n⟩ := Yuta.Typing.fundamentalMany Yuta.Typing.noHole typed j s (Logical.valid_iff.mpr red)
  have c := Logical.product_candidate (Yuta.Typing.Means.candidate Yuta.Typing.noHole) q
  exact ⟨P,_,p,Saturated.refine (P := P) (p.closed good) c,n,m⟩

/-- The relational conclusion and normalization hold simultaneously when
the environment also supplies reducibility at each coordinate. -/
theorem fundamentalStrong {g t a} (fixed : θ.act t = t) (j : Types d g t a) (w : Formed d g)
    (s : Env ι) (v : Valid T G H s g) (typed : Yuta.Typing.Adequate d T)
    (red : ∀ i, Yuta.Typing.Valid T {} (s i) g) :
    ∃ P, Means T G H (image s a) P ∧ P (image s t) ∧ ∀ i, SN (image s t i) := by
  obtain ⟨P,_,p,c,m⟩ := fundamentalReducible gg good low R shut cl ad fixed j w s v typed red
  exact ⟨P,p,c.2 m,c.1.strong m⟩
end
end Yuta.Admission.Many
