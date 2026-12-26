import Yuta.Kernel.OneContext.Evidence

/-! The rules of the form with one context.

    Γ ::= · | Γ, x :ᵐ A [:= t]

A term is written with the names of Γ. It is typed with every visible body in
its place, over the entries that have no body, and it pays for the names. A
redex `(λ x. e) t` is the second way to put a body into the context. -/
namespace OneContext
open UK2 UK3 Expr Param
open YutaUsage (Mode Fits Calls)

/-- `x` for the newest variable, `s` for the older ones. -/
def put (s : Sub) (x : Expr) : Sub
  | 0 => x
  | i+1 => s i

mutual
/-- The term with `s` for its variables and every visible body in its place. -/
def place (s : Sub) : Expr → Expr
  | .var i => s i
  | .global k => .global k
  | .univ l => .univ l
  | .pi k b a e => .pi k b (place s a) (place (up s) e)
  | .lam k b a e => .lam k b (place s a) (place (up s) e)
  | .sigma b c a e => .sigma b c (place s a) (place (up s) e)
  | .app (.lam _ _ _ e) x => place (put s (place s x)) e
  | .app f x => .app (place s f) (place s x)
  | .pack a x y => .pack (place s a) (place s x) (place s y)
  | .split x m t => .split (place s x) (place (up s) m) (place (up (up s)) t)
  | .fam k xs => .fam k (placeAll s xs)
  | .intro k j xs => .intro k j (placeAll s xs)
  | .elim k p m bs x => .elim k p (place s m) (placeAll s bs) (place s x)
def placeAll (s : Sub) : List Expr → List Expr
  | [] => []
  | x::xs => place s x::placeAll s xs
end

theorem placeMap (s : Sub) (xs : List Expr) : placeAll s xs = xs.map (place s) := by
  induction xs with
  | nil => rw [placeAll]; rfl
  | cons x xs ih => rw [placeAll,ih]; rfl

/-- `names` has a mode for every entry. `ctx` has the entries without a body, and
`sub` says what each name stands for there. -/
structure Scope where
  names : List Mode := []
  ctx : Ctx := []
  sub : Sub := .var

namespace Scope
def frame (S : Scope) : Ctx := S.names.map (⟨·,.univ 0⟩)
def at_ (S : Scope) (t : Expr) : Expr := place S.sub t
/-- An entry without a body. -/
def bind (S : Scope) (b : Binder) : Scope := ⟨b.mode::S.names,b::S.ctx,up S.sub⟩
/-- An entry with a body, given in its place. -/
def put (S : Scope) (m : Mode) (x : Expr) : Scope := ⟨m::S.names,S.ctx,OneContext.put S.sub x⟩
end Scope

/-- The least total for the branches of an `elim`. -/
def spent (ps : Bills) : Uses := charge (ps.map fun p => (p.1,⟨.univ 0,p.2⟩))
theorem spentBill (ps : Bills) : Bill ps (spent ps) := by
  have := chargeBill (ps.map fun p => (p.1,(⟨.univ 0,p.2⟩ : Info)))
  simpa [spent,bills,List.map_map,Function.comp_def] using this

def IsLambda : Expr → Bool | .lam .. => true | _ => false

mutual
/-- `t` shows its evidence and pays `u` for the names. -/
inductive Admit (D : Fams) : Scope → Bool → Expr → Uses → Prop where
  | var : i < S.names.length → Admit D S live (.var i) (delta i)
  | univ : Admit D S live (.univ l) zero
  | pi : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Admit D S false a u → Admit D (S.bind ⟨b,S.at_ a⟩) false e v → Admit D S live (.pi k b a e) zero
  | sigma : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Asks D.sig (⟨b,S.at_ a⟩::S.ctx) ⟨c,(S.bind ⟨b,S.at_ a⟩).at_ e⟩ →
      Admit D S false a u → Admit D (S.bind ⟨b,S.at_ a⟩) false e v → Admit D S live (.sigma b c a e) zero
  | lam : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → Admit D S false a u → Admit D (S.bind ⟨b,S.at_ a⟩) live e v →
      (live = true → Fits b (v 0) ∧ (k = .many → Capture S.frame (tail v))) → Admit D S live (.lam k b a e) (tail v)
  /-- The body of a visible redex sees its argument, as after a definition. -/
  | redex : Asks D.sig S.ctx ⟨b,S.at_ a⟩ → TypeOf D.sig S.ctx (S.at_ a) → Types D.sig S.ctx (S.at_ x) (S.at_ a) →
      Gives D.sig S.ctx b (S.at_ x) → Admit D S false a w → Admit D S (live && b.consumes) x v → Admit D (S.put b (S.at_ x)) live e u →
      (live = true → Fits b (u 0)) → Admit D S live (.app (.lam k b a e) x) (plus (times b.weight v) (tail u))
  | app : IsLambda f = false → Types D.sig S.ctx (S.at_ f) (.pi k b a e) → Admit D S live f u → Admit D S (live && b.consumes) x v →
      Gives D.sig S.ctx b (S.at_ x) → Admit D S live (.app f x) (plus u (times b.weight v))
  | pack : Join (S.at_ a) (.sigma b c l r) → Admit D S false a w → Admit D S (live && b.consumes) x u → Admit D S (live && c.consumes) y v →
      Gives D.sig S.ctx b (S.at_ x) → Gives D.sig S.ctx c (S.at_ y) →
      Admit D S live (.pack a x y) (plus (times b.weight u) (times c.weight v))
  | split : Types D.sig S.ctx (S.at_ x) (.sigma b c a e) → TypeOf D.sig S.ctx (.sigma b c a e) → Admit D S live x u →
      Admit D (S.bind (.index (.sigma b c a e))) false m w → Admit D ((S.bind ⟨b,a⟩).bind ⟨c,e⟩) live t v →
      (live = true → Fits b (v 1) ∧ Fits c (v 0)) → Admit D S live (.split x m t) (plus u (tail (tail v)))
  | fam : D.sig.find key = some f → Hands D S false (f.shape.indices.map fun _ => .index) xs u → Filled D.sig S.ctx (D.need key) (xs.map S.at_) →
      Admit D S live (.fam key xs) zero
  | intro : D.sig.find key = some f → f.shape.rows[j]? = some row →
      Hands D S live ((row.fields.map (Field.binding key)).map Binder.mode) xs u → Filled D.sig S.ctx (D.need key) (xs.map S.at_) →
      Admit D S live (.intro key j xs) u
  | elim : D.sig.find key = some f → p.length = f.shape.rows.length → bs.length = f.shape.rows.length →
      Admit D S false m w → Admit D S live x u → Branches D S live f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps →
      Admit D S live (.elim key p m bs x) (plus u (spent ps))
/-- Arguments for binders of these modes. -/
inductive Hands (D : Fams) : Scope → Bool → List Mode → List Expr → Uses → Prop where
  | nil : Hands D S live [] [] zero
  | cons : Admit D S (live && b.consumes) x u → Gives D.sig S.ctx b (S.at_ x) → Hands D S live bs xs v →
      Hands D S live (b::bs) (x::xs) (plus (times b.weight u) v)
inductive Branches (D : Fams) : Scope → Bool → Nat → String → Cases → Bills → Prop where
  | empty : Branches D S live n key [] []
  | branch : branchScope n key qs row bits m = .ok b → Admit D S live arm u → Branches D S live n key rest ps →
      Branches D S live n key (((row,j),bits,arm)::rest) ((b.recursive,u)::ps)
end

/-! ## The bodies in their places -/

theorem runPut (r s : Sub) (x : Expr) : run r ∘ put s x = put (run r ∘ s) (run r x) := by funext i; cases i <;> rfl

theorem runUp (r s : Sub) : run (up r) ∘ up s = up (run r ∘ s) := by
  funext i
  cases i with
  | zero => simp [up,runVar]
  | succ i => simp only [Function.comp,up]; exact runLift r 1 (s i)

theorem runPlace (r : Sub) (s : Sub) (t : Expr) : run r (place s t) = place (run r ∘ s) t := by
  induction s, t using place.induct (motive_2 := fun s xs => ∀ r, (placeAll s xs).map (run r) = placeAll (run r ∘ s) xs) generalizing r with
  | case7 s k b a e x ih1 ih2 => rw [place,place,ih2,runPut,ih1]
  | case8 s f x no ih1 ih2 => rw [place.eq_8 _ _ _ no,place.eq_8 _ _ _ no,runApp,ih1,ih2]
  | _ => simp_all only [place,placeAll,runUp,runGlobal,runUniv,runPi,runLam,runSigma,runPack,runSplit,runFam,runIntro,runElim,Function.comp,List.map_nil,List.map_cons]

variable {D : Fams} {S : Scope}

/-- Another way to stand for the entries without a body. -/
def Scope.map (S : Scope) (r : Sub) (h : Ctx) : Scope := ⟨S.names,h,run r ∘ S.sub⟩

theorem atMap (r : Sub) (h : Ctx) (t : Expr) : (S.map r h).at_ t = run r (S.at_ t) := (runPlace r S.sub t).symm
theorem mapBind (r : Sub) (h : Ctx) (b : Binder) : (S.bind b).map (up r) (onBinder r b::h) = (S.map r h).bind (onBinder r b) := by
  simp only [Scope.map,Scope.bind,runUp]; rfl
theorem mapPut (r : Sub) (h : Ctx) (m : Mode) (x : Expr) : (S.put m x).map r h = (S.map r h).put m (run r x) := by
  simp only [Scope.map,Scope.put,runPut]

theorem atApp {f x} (no : IsLambda f = false) : S.at_ (.app f x) = .app (S.at_ f) (S.at_ x) :=
  place.eq_8 _ _ _ (by rintro k b a e rfl; contradiction)
theorem atRedex {k b a e x} : S.at_ (.app (.lam k b a e) x) = (S.put b (S.at_ x)).at_ e := by
  unfold Scope.at_ Scope.put; rw [place]

theorem moveType {s : Sub} {g h : Ctx} (ok : Ready D.sig) (m : Moved D s g h) {a} (u : TypeOf D.sig g a) : TypeOf D.sig h (run s a) := by
  obtain ⟨l,u⟩ := u
  exact ⟨l,by simpa using substitution ok.tidy u m.typed⟩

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
  simp only [Scope.at_,Scope.map,Scope.bind,runPlace,runUp]

theorem Moved.under {r : Sub} {h : Ctx} (ok : Ready D.sig) (m : Moved D r S.ctx h) {b : Mode} {a : Expr} (u : TypeOf D.sig S.ctx a) :
    Moved D (up r) (S.bind ⟨b,a⟩).ctx (onBinder r ⟨b,a⟩::h) := m.next ok ⟨b,a⟩ (moveType ok m u) (mapsHas m.typed)

theorem allMap {P : Expr → Prop} {f : Expr → Expr} {xs : List Expr} (h : ∀ y ∈ xs.map f, P y) : ∀ x ∈ xs, P (f x) :=
  fun _ m => h _ (List.mem_map_of_mem m)

theorem casesMem {rs : List Row} {p : Routes} {bs : List Expr} {P : Expr → Prop} (h : ∀ b ∈ bs, P b) : ∀ c ∈ rs.zipIdx.zip (p.zip bs), P c.2.2 :=
  fun _ m => h _ (List.of_mem_zip (List.of_mem_zip m).2).2

/-- Filling holes, weakening and substitution are one theorem: a map of the
entries without a body that keeps types and marks keeps what is accepted, and
the names pay the same. -/
theorem Admit.move (ok : Ready D.sig) {live t u} (a : Admit D S live t u) :
    ∀ {r h}, Has D.sig S.ctx (S.at_ t) → Moved D r S.ctx h → Admit D (S.map r h) live t u := by
  have sig := ok.tidy
  induction a using Admit.rec
    (motive_2 := fun S live ms xs u _ => ∀ {r h}, (∀ x ∈ xs, Has D.sig S.ctx (S.at_ x)) → Moved D r S.ctx h → Hands D (S.map r h) live ms xs u)
    (motive_3 := fun S live n key cs ps _ => ∀ {r h}, (∀ c ∈ cs, Has D.sig S.ctx (S.at_ c.2.2)) → Moved D r S.ctx h →
      Branches D (S.map r h) live n key cs ps) with
  | var l => intro r h _ _; exact .var l
  | univ => intro r h _ _; exact .univ
  | pi q _ _ x y =>
    intro r h j m
    rw [atPi] at j
    obtain ⟨u,v⟩ := needs j.choose_spec
    have y := y ⟨_,v.choose_spec⟩ (m.under ok u)
    rw [mapBind,onBinder,← atMap (h := h)] at y
    exact .pi (by rw [atMap]; exact q.sub ok m ⟨_,u.choose_spec⟩) (x ⟨_,u.choose_spec⟩ m) y
  | @sigma b _ T a _ e _ _ q q' _ _ x y =>
    intro r h j m
    rw [atSigma] at j
    obtain ⟨u,v⟩ := needs j.choose_spec
    have m' := m.under ok (b := b) u
    have y := y ⟨_,v.choose_spec⟩ m'
    have q' := Asks.sub ok m' (b := ⟨_,(T.bind ⟨b,T.at_ a⟩).at_ e⟩) ⟨_,v.choose_spec⟩ q'
    simp only [onBinder] at q'
    rw [← atUnder r h,← atMap r h] at q'
    rw [mapBind,onBinder,← atMap (h := h)] at y
    exact .sigma (by rw [atMap]; exact q.sub ok m ⟨_,u.choose_spec⟩) q' (x ⟨_,u.choose_spec⟩ m) y
  | lam q _ _ close x y =>
    intro r h j m
    rw [atLam] at j
    obtain ⟨u,v⟩ := needs j.choose_spec
    have y := y v (m.under ok u)
    rw [mapBind,onBinder,← atMap (h := h)] at y
    exact .lam (by rw [atMap]; exact q.sub ok m ⟨_,u.choose_spec⟩) (x ⟨_,u.choose_spec⟩ m) y close
  | redex q ty arg gives _ _ _ close w x y =>
    intro r h j m
    rw [atRedex] at j
    have y := y j m
    rw [mapPut,← atMap (h := h)] at y
    refine .redex (by rw [atMap]; exact q.sub ok m ⟨_,ty.choose_spec⟩) ?_ ?_ ?_ (w ⟨_,ty.choose_spec⟩ m) (x ⟨_,arg⟩ m) y close
    · rw [atMap]; exact moveType ok m ty
    · rw [atMap,atMap]; exact substitution sig arg m.typed
    · rw [atMap]; exact gives.sub ok m ⟨_,arg⟩
  | app no f _ _ gives x y =>
    intro r h j m
    rw [atApp no] at j
    obtain ⟨_,_,_,_,_,z⟩ := needs j.choose_spec
    have f' := substitution sig f m.typed
    rw [runPi,← atMap (h := h)] at f'
    exact .app no f' (x ⟨_,f⟩ m) (y ⟨_,z⟩ m) (by rw [atMap]; exact gives.sub ok m ⟨_,z⟩)
  | pack v _ _ _ q q' a b c =>
    intro r h j m
    rw [atPack] at j
    obtain ⟨⟨_,i⟩,_,_,_,_,_,x,y⟩ := packNeeds j
    have v := v.runBoth r
    rw [runSigma,← atMap (h := h)] at v
    exact .pack v (a ⟨_,i⟩ m) (b ⟨_,x⟩ m) (c ⟨_,y⟩ m) (by rw [atMap]; exact q.sub ok m ⟨_,x⟩) (by rw [atMap]; exact q'.sub ok m ⟨_,y⟩)
  | @split b c a e S _ x' _ _ _ _ _ f ty _ _ _ close x y z =>
    intro r h j m
    rw [atSplit (.index (.sigma b c a e)) ⟨b,a⟩ ⟨c,e⟩] at j
    obtain ⟨n,z'⟩ := splitNeeds ok f j
    obtain ⟨l,r'⟩ := needs ty.choose_spec
    have f' := substitution sig f m.typed
    have ty' := moveType ok m ty
    rw [runSigma] at ty'
    rw [runSigma,← atMap (h := h)] at f'
    have m1 := m.under ok (b := b) l
    have y := y ⟨_,n.choose_spec⟩ (m.under ok ty)
    simp only [Binder.index] at y
    rw [mapBind,onBinder,runSigma] at y
    have z := z ⟨_,z'⟩ (m1.under ok (S := S.bind ⟨b,a⟩) (b := c) r')
    rw [mapBind,mapBind] at z
    exact .split f' ty' (x ⟨_,f⟩ m) y z close
  | fam f _ q x =>
    intro r h j m
    rw [atFam] at j
    obtain ⟨_,_,i⟩ := declNeeds j
    exact .fam f (x (allMap (instHas i)) m) (by rw [mapAt]; exact q.sub ok m (instHas i))
  | intro f t _ q x =>
    intro r h j m
    rw [atIntro] at j
    obtain ⟨_,_,_,_,i⟩ := declNeeds j
    exact .intro f t (x (allMap (instHas i)) m) (by rw [mapAt]; exact q.sub ok m (instHas i))
  | elim f lp lb _ _ _ x y z =>
    intro r h j m
    rw [atElim] at j
    obtain ⟨_,_,_,_,lp',lb',s,_,_,n,i⟩ := declNeeds j
    exact .elim f lp lb (x ⟨_,n⟩ m) (y ⟨_,s⟩ m) (z (casesMem (allMap (armsAll lp' lb' i))) m)
  | nil => exact .nil
  | cons _ q _ x y =>
    rename_i r h j m
    have t := j _ (List.mem_cons_self ..)
    exact .cons (x t m) (by rw [atMap]; exact q.sub ok m t) (y (fun x n => j x (List.mem_cons_of_mem _ n)) m)
  | empty => exact .empty
  | branch scope _ _ x y =>
    rename_i r h j m
    exact .branch scope (x (j _ (List.mem_cons_self ..)) m) (y (fun c n => j c (List.mem_cons_of_mem _ n)) m)

/-- The types of the context may be replaced by equal ones. -/
theorem Admit.retype (ok : Ready D.sig) {live t u h} (a : Admit D S live t u) (j : Has D.sig S.ctx (S.at_ t)) (w : Formed D.sig h)
    (same : ∀ (i : Nat) (b : Binder), S.ctx[i]? = some b → ∃ b' : Binder, h[i]? = some b' ∧ b'.mode = b.mode ∧ Join (lift (i+1) b'.ty) (lift (i+1) b.ty)) :
    Admit D ⟨S.names,h,S.sub⟩ live t u := by
  have := a.move ok j (Renamed.same w same).moved
  have e : run Expr.var ∘ S.sub = S.sub := by funext i; simp [idRun]
  rwa [Scope.map,e] at this

#print axioms Admit.move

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

theorem Admit.shown (ok : Ready D.sig) {live t u} (a : Admit D S live t u) :
    Stands D S → Has D.sig S.ctx (S.at_ t) → Shown D S.ctx (S.at_ t) := by
  have sig := ok.tidy
  induction a using Admit.rec
    (motive_2 := fun S _ ms xs _ _ => Stands D S → (∀ x ∈ xs, Has D.sig S.ctx (S.at_ x)) → (∀ x ∈ xs, Shown D S.ctx (S.at_ x)) ∧ Given D.sig S.ctx ms (xs.map S.at_))
    (motive_3 := fun S _ _ _ cs _ _ => Stands D S → (∀ c ∈ cs, Has D.sig S.ctx (S.at_ c.2.2)) → ∀ c ∈ cs, Shown D S.ctx (S.at_ c.2.2)) with
  | var l => intro w _; exact (w.shown _ l).2
  | univ => intro _ _; exact .univ
  | pi q _ _ x y =>
    intro w j
    rw [atPi] at j ⊢
    obtain ⟨u,v⟩ := needs j.choose_spec
    exact .pi q (x w ⟨_,u.choose_spec⟩) (y (w.bind ok ⟨_,_⟩ u) ⟨_,v.choose_spec⟩)
  | sigma q q' _ _ x y =>
    intro w j
    rw [atSigma] at j ⊢
    obtain ⟨u,v⟩ := needs j.choose_spec
    exact .sigma q q' (x w ⟨_,u.choose_spec⟩) (y (w.bind ok ⟨_,_⟩ u) ⟨_,v.choose_spec⟩)
  | lam q _ _ _ x y =>
    intro w j
    rw [atLam] at j ⊢
    obtain ⟨u,v⟩ := needs j.choose_spec
    exact .lam q (x w ⟨_,u.choose_spec⟩) (y (w.bind ok ⟨_,_⟩ u) v)
  | redex _ _ arg _ _ _ _ _ _ x y =>
    intro w j
    rw [atRedex] at j ⊢
    exact y (w.put ⟨_,arg⟩ (x w ⟨_,arg⟩)) j
  | app no f _ _ gives x y =>
    intro w j
    rw [atApp no] at j ⊢
    obtain ⟨_,_,_,_,_,z⟩ := needs j.choose_spec
    exact .app f (.refl _) (x w ⟨_,f⟩) (y w ⟨_,z⟩) gives
  | pack v _ _ _ q q' a b c =>
    intro w j
    rw [atPack] at j ⊢
    obtain ⟨⟨_,i⟩,_,_,_,_,_,x,y⟩ := packNeeds j
    exact .pack v (a w ⟨_,i⟩) (b w ⟨_,x⟩) (c w ⟨_,y⟩) q q'
  | @split b c a e S _ x' _ _ _ _ _ f ty _ _ _ close x y z =>
    intro w j
    rw [atSplit (.index (.sigma b c a e)) ⟨b,a⟩ ⟨c,e⟩] at j ⊢
    obtain ⟨n,z'⟩ := splitNeeds ok f j
    obtain ⟨l,r'⟩ := needs ty.choose_spec
    exact .split f ty (x w ⟨_,f⟩) (y (w.bind ok (.index _) ty) ⟨_,n.choose_spec⟩) (z ((w.bind ok ⟨b,a⟩ l).bind ok ⟨c,e⟩ r') ⟨_,z'⟩)
  | fam _ _ q x =>
    intro w j
    rw [atFam] at j ⊢
    obtain ⟨_,_,i⟩ := declNeeds j
    exact .fam (List.forall_mem_map.mpr (x w (allMap (instHas i))).1) q
  | intro f t _ q x =>
    intro w j
    rw [atIntro] at j ⊢
    obtain ⟨_,_,_,_,i⟩ := declNeeds j
    have := x w (allMap (instHas i))
    exact .intro f t (List.forall_mem_map.mpr this.1) q this.2
  | elim f lp lb _ _ _ x y z =>
    intro w j
    rw [atElim] at j ⊢
    obtain ⟨_,_,_,_,lp',lb',s,_,_,n,i⟩ := declNeeds j
    refine .elim (x w ⟨_,n⟩) (List.forall_mem_map.mpr fun b mem => ?_) (y w ⟨_,s⟩)
    obtain ⟨i',lt,rfl⟩ := List.getElem_of_mem mem
    exact z w (casesMem (allMap (armsAll lp' lb' i))) _ (List.mem_of_getElem? (zipAt (i := i') (List.getElem?_eq_getElem (by simp; omega))
      (zipAt (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem lt))))
  | nil => exact ⟨fun _ m => (nomatch m),.nil⟩
  | cons _ q _ x y =>
    rename_i w j
    obtain ⟨all,g⟩ := y w fun x n => j x (List.mem_cons_of_mem _ n)
    refine ⟨fun z m => ?_,.cons q g⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact x w (j _ (List.mem_cons_self ..))
    · exact all z m
  | empty => rename_i m; cases m
  | branch _ _ _ x y =>
    rename_i w j c m
    rcases List.mem_cons.mp m with rfl | m
    · exact x w (j _ (List.mem_cons_self ..))
    · exact y w (fun c n => j c (List.mem_cons_of_mem _ n)) c m

#print axioms Admit.shown
end OneContext
