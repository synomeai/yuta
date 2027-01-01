import Yuta.Kernel_Moves

/-! The members of a type, where two terms that differ by the rule for moves are
one. Kernel typing does not know that rule, so a source that is read again has
no kernel types in between. Its values are members of its types instead: `El T t A`
says that `t` is in the meaning of `A`, as `Relation` gives it for one side.

Every term is equal to a closed one here (`byClosing`), so a function type asks
only about closed arguments (`Ty.pi`, `El.lam`), and a member of data or of a
pair type is a constructor of closed members (`El.data`, `El.pair`). -/
namespace Yuta.Admission.Moves
open Yuta.Term Yuta.Metatheory Expr
open Yuta.Typing (Decl Sig Types Declared self)
open Many
attribute [-instance] Many.byComputing
attribute [local instance] byClosing

abbrev One := Unit
def nothing : Reading One := fun _ _ => False
theorem nothingGiven : Hides nothing where
  agree h := h.elim
  closed h := h.elim
  odd h := h.elim
  bare h := h.elim
theorem nothingGood : Given nothing := nothingGiven.toGiven

/-- `P` holds of the members of `A`. -/
abbrev Of (T : Yuta.Typing.Table) (A : Expr) (P : Rel One) := Means T nothing nothing (fun _ => A) P
def Ty (T : Yuta.Typing.Table) (A : Expr) := ∃ P, Of T A P
def El (T : Yuta.Typing.Table) (t A : Expr) := ∃ P, Of T A P ∧ P fun _ => t

/-- Equal by computation and the rule for moves, up to the annotations. -/
def Ev (a b : Expr) := Even (erase a) (erase b)
theorem Ev.refl (a) : Ev a a := Even.refl _
theorem Ev.symm {a b} (h : Ev a b) : Ev b a := Even.symm h
theorem Ev.trans {a b c} (h : Ev a b) (k : Ev b c) : Ev a c := Even.trans h k
theorem Ev.same {a b} (h : Ev a b) : Same (ι := One) (fun _ => a) (fun _ => b) := fun _ => Even.run h _

/-- Nothing can be put in for a variable. -/
def Shut (t : Expr) := ∀ s, run s t = t
theorem closeErase (t : Expr) : run closing (erase t) = erase (run closing t) := by
  rw [eraseRun]; congr 1; funext i; simp [closing,erase]
theorem Shut.ev {a b} (ha : Shut a) (hb : Shut b) (h : Same (ι := One) (fun _ => a) (fun _ => b)) : Ev a b := by
  have := h ()
  change Even _ _ at this
  rwa [closeErase,closeErase,ha,hb] at this
theorem shutClose (t : Expr) : Shut (run closing t) := closed t
theorem closeSame (t : Expr) : Same (ι := One) (fun _ => t) (fun _ => run closing t) := fun _ => by
  show Even _ _
  rw [closeErase,closeErase,closed]; exact .refl _

variable {T : Yuta.Typing.Table} {A B t u : Expr}

theorem El.ty (h : El T t A) : Ty T A := h.imp fun _ h => h.1
theorem Ty.move (h : Ty T A) (e : Same (ι := One) (fun _ => A) (fun _ => B)) : Ty T B := h.imp fun _ p => .step e.symm p
theorem El.move (h : El T t A) (e : Same (ι := One) (fun _ => A) (fun _ => B)) : El T t B := h.imp fun _ p => ⟨.step e.symm p.1,p.2⟩
theorem El.swap (h : El T t A) (e : Same (ι := One) (fun _ => t) (fun _ => u)) : El T u A := h.imp fun _ p => ⟨p.1,p.1.closed nothingGood e p.2⟩
theorem Ty.conv (h : Ty T A) (e : Ev A B) : Ty T B := h.move e.same
theorem El.conv (h : El T t A) (e : Ev A B) : El T t B := h.move e.same
theorem El.even (h : El T t A) (e : Ev t u) : El T u A := h.swap e.same
theorem El.close (h : El T t A) : El T (run closing t) A := h.swap (closeSame t)
theorem El.at_ {P} (h : El T t A) (p : Of T A P) : P fun _ => t := by
  obtain ⟨Q,q,m⟩ := h; cases Interp.unique nothingGood p q; exact m

theorem openClose (x B : Expr) : Same (ι := One) (fun _ => Yuta.Term.subst [x] B) (fun _ => Yuta.Term.subst [run closing x] B) :=
  Same.open (fun _ => B) (closeSame x)

/-! ### Functions and pairs -/

theorem Ty.over (_ : Ty T A) (k : ∀ x, Shut x → El T x A → Ty T (Yuta.Term.subst [x] B)) (x) (m : El T x A) : Ty T (Yuta.Term.subst [x] B) :=
  (k _ (shutClose x) m.close).move (openClose x B).symm

theorem Ty.pi {k b} (ha : Ty T A) (w : ∀ x, Shut x → El T x A → Ty T (Yuta.Term.subst [x] B)) : Ty T (.pi k b A B) := by
  have w := ha.over w
  obtain ⟨P,p⟩ := ha
  exact ⟨_,.pi (a := fun _ => A) (e := fun _ => B) (k := k) (b := b) (fun (x : Tup One) Q => Means T nothing nothing (fun i => Yuta.Term.subst [x i] B) Q) p (fun x m => w (x ()) ⟨P,p,m⟩) fun _ _ q => q⟩
theorem Ty.sigma {k b} (ha : Ty T A) (w : ∀ x, Shut x → El T x A → Ty T (Yuta.Term.subst [x] B)) : Ty T (.sigma k b A B) := by
  have w := ha.over w
  obtain ⟨P,p⟩ := ha
  exact ⟨_,.sigma (a := fun _ => A) (e := fun _ => B) (b := k) (c := b) (fun (x : Tup One) Q => Means T nothing nothing (fun i => Yuta.Term.subst [x i] B) Q) p (fun x m => w (x ()) ⟨P,p,m⟩) fun _ _ q => q⟩

theorem Ty.ofPi {k b} (h : Ty T (.pi k b A B)) : Ty T A ∧ ∀ x, El T x A → Ty T (Yuta.Term.subst [x] B) := by
  obtain ⟨P,p⟩ := h
  obtain ⟨P',R,a,w,q,rfl⟩ := p.ofPi nothingGood (k := k) (b := b) (a := fun _ => A) (e := fun _ => B) (.refl _)
  exact ⟨⟨_,a⟩,fun x m => (w _ (m.at_ a)).imp fun _ r => q _ _ r⟩
theorem Ty.ofSigma {k b} (h : Ty T (.sigma k b A B)) : Ty T A ∧ ∀ x, El T x A → Ty T (Yuta.Term.subst [x] B) := by
  obtain ⟨P,p⟩ := h
  obtain ⟨P',R,a,w,q,rfl⟩ := p.ofSigma nothingGood (k := k) (b := b) (a := fun _ => A) (e := fun _ => B) (.refl _)
  exact ⟨⟨_,a⟩,fun x m => (w _ (m.at_ a)).imp fun _ r => q _ _ r⟩

theorem El.app {k b f} (h : El T f (.pi k b A B)) (m : El T t A) : El T (.app f t) (Yuta.Term.subst [t] B) := by
  obtain ⟨P,p,n⟩ := h
  obtain ⟨P',R,a,w,q,rfl⟩ := p.ofPi nothingGood (k := k) (b := b) (a := fun _ => A) (e := fun _ => B) (.refl _)
  obtain ⟨Q,r⟩ := w _ (m.at_ a)
  exact ⟨Q,q _ _ r,n _ (m.at_ a) _ r⟩

theorem El.lam {k b k' b' A'} (h : Ty T (.pi k b A B)) (w : ∀ x, Shut x → El T x A → El T (Yuta.Term.subst [x] t) (Yuta.Term.subst [x] B)) :
    El T (.lam k' b' A' t) (.pi k b A B) := by
  obtain ⟨P,p⟩ := h
  obtain ⟨P',R,a,_,q,rfl⟩ := p.ofPi nothingGood (k := k) (b := b) (a := fun _ => A) (e := fun _ => B) (.refl _)
  refine ⟨_,p,fun x m Q r => ?_⟩
  have m' : El T (x ()) A := ⟨P',a,m⟩
  have := ((w _ (shutClose (x ())) m'.close).move (openClose _ _).symm).swap (openClose _ _).symm
  exact Means.closed nothingGood (q _ _ r) (Same.of fun _ => (Par.join (.beta (.same _) (.same _))).symm) (this.at_ (q _ _ r))

theorem El.pack {k b S x y} (h : Ty T (.sigma k b A B)) (m : El T x A) (n : El T y (Yuta.Term.subst [x] B)) : El T (.pack S x y) (.sigma k b A B) := by
  obtain ⟨P,p⟩ := h
  obtain ⟨P',R,a,_,q,rfl⟩ := p.ofSigma nothingGood (k := k) (b := b) (a := fun _ => A) (e := fun _ => B) (.refl _)
  exact ⟨_,p,fun _ => S,fun _ => x,fun _ => y,.refl _,m.at_ a,fun Q r => n.at_ (q _ _ r)⟩

/-- A closed member of a pair type is a pair of closed members. -/
theorem El.pair {k b} (h : El T t (.sigma k b A B)) (c : Shut t) (S : Expr) (cs : Shut S) : ∃ x y, Shut x ∧ Shut y ∧ Ev t (.pack S x y) ∧ El T x A ∧ El T y (Yuta.Term.subst [x] B) := by
  obtain ⟨P,p,n⟩ := h
  obtain ⟨P',R,a,w,q,rfl⟩ := p.ofSigma nothingGood (k := k) (b := b) (a := fun _ => A) (e := fun _ => B) (.refl _)
  obtain ⟨S',x,y,e,m,n⟩ := n
  obtain ⟨Q,r⟩ := w _ m
  have mx : El T (x ()) A := ⟨_,a,m⟩
  have my : El T (y ()) (Yuta.Term.subst [x ()] B) := ⟨_,q _ _ r,n _ r⟩
  refine ⟨_,_,shutClose (x ()),shutClose (y ()),Shut.ev c (fun s => by simp only [runPack,closed,cs s]) (e.trans fun i => ?_),mx.close,(my.move (openClose _ _)).close⟩
  show Even _ _
  simp only [erase,closeErase,runPack,closed]
  exact .refl _

/-! ### Data -/

/-- Values for the binders `bs`, below the values `seen`. -/
def Vals (T : Yuta.Typing.Table) : List Expr → Ctx → List Expr → Prop
  | _,[],[] => True
  | seen,b::bs,x::xs => El T x (Yuta.Term.subst seen b.ty) ∧ Vals T (x::seen) bs xs
  | _,_,_ => False

abbrev const (xs : List Expr) : List (Tup One) := xs.map fun x _ => x
theorem rowConst (xs : List Expr) (i : One) : row i (const xs) = xs := by simp [row,const,Function.comp_def]
theorem imageConst (seen : List Expr) (t : Expr) : image (after base (const seen)) t = fun _ => Yuta.Term.subst seen t := by
  funext i; rw [image,after,rowConst,overPlug,runPlug]
theorem bindConst (seen : List Expr) (x : Expr) : Many.bind (after base (const seen)) (fun _ => x) = after base (const (x::seen)) := rfl

theorem Vals.args : ∀ {bs seen xs}, Vals T seen bs xs → Args (Means T nothing nothing) (after base (const seen)) bs (const xs)
  | [],_,[],_ => .nil
  | b::bs,seen,x::xs,⟨⟨P,p,m⟩,r⟩ => by
    refine .cons (Q := P) ?_ m r.args
    rw [imageConst]; exact p
  | [],_,_::_,h => h.elim
  | _::_,_,[],h => h.elim

theorem Vals.length : ∀ {bs seen xs}, Vals T seen bs xs → xs.length = bs.length
  | [],_,[],_ => rfl
  | _::_,_,_::_,h => by simp [h.2.length]
  | [],_,_::_,h => h.elim
  | _::_,_,[],h => h.elim

variable {d : Sig} (D : Declared d) (shut : d.holes = [])
include D shut
theorem covers : Adequate d d.fams {} nothing := adequate nothingGiven D shut fun _ _ e => e

/-- A term that the kernel types is a member. -/
theorem El.of {t a} (j : Types d [] t a) : El d.fams t a := by
  obtain ⟨P,p,m⟩ := fundamental nothingGood nothingGood (fun _ _ h => h) (Regular.of D.ready) shut (θ := {}) (fun _ _ => runGlobal ..)
    (covers D shut) _ _ (Nat.le_refl _) (SigMap.actId _) j .nil (fun _ => .var) (fun _ _ e => by simp at e)
  simp only [imageEq,idRun,id] at p m
  exact ⟨P,p,m⟩
theorem Ty.of {a l} (j : Types d [] a (.univ l)) : Ty d.fams a := by
  obtain ⟨P,p,m⟩ := El.of D shut j
  exact (level nothingGood p m).means (fun _ _ h => h) |>.imp fun _ h => h.1

theorem Ty.fam {key f xs} (found : d.find key = some f) (h : Vals d.fams [] (f.shape.indices.map Binder.index) xs) : Ty d.fams (.fam key xs) := by
  obtain ⟨P,p,_⟩ := (famLevel nothingGood nothingGood (fun _ _ h => h) (Regular.of D.ready).tidy (covers D shut) found rfl h.args).means (H := nothing) fun _ _ h => h
  simp only [rowConst] at p
  exact ⟨P,p⟩

theorem El.intro {key f j r ys} (found : d.find key = some f) (tag : f.shape.rows[j]? = some r) (h : Vals d.fams [] (r.fields.map (Field.binding key)) ys) :
    El d.fams (.intro key j ys) (.fam key (r.result.map (Yuta.Term.subst ys.reverse))) := by
  obtain ⟨P,p,m⟩ := introMeans nothingGood nothingGood (fun _ _ h => h) (Regular.of D.ready).tidy (covers D shut) found rfl tag h.args
  simp only [rowConst] at p m
  exact ⟨P,p,m⟩

omit D shut in
theorem sameInst {xs ys : List Expr} (h : Many.Meets (const xs) (const ys)) (t : Expr) : Same (ι := One) (fun _ => Yuta.Term.subst xs t) (fun _ => Yuta.Term.subst ys t) := by
  have := (h.near base).inst t
  rwa [imageConst,imageConst] at this
omit D shut in
theorem closeAll (xs : List Expr) : Many.Meets (const xs) (const (xs.map (run closing))) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (closeSame x) ih

omit D shut in
theorem Vals.close : ∀ {bs seen xs}, Vals T seen bs xs → Vals T (seen.map (run closing)) bs (xs.map (run closing))
  | [],_,[],_ => trivial
  | _::_,seen,_::_,⟨m,r⟩ => ⟨(m.move (sameInst (closeAll seen) _)).close,r.close⟩
  | [],_,_::_,h => h.elim
  | _::_,_,[],h => h.elim

omit D shut in
theorem shutSubst {t : Expr} {xs : List Expr} (h : Many.Closed xs.length t) (k : ∀ x ∈ xs, Shut x) : Shut (Yuta.Term.subst xs t) := by
  intro s
  rw [runSub,h s]
  congr 1
  exact (List.map_congr_left fun x m => k x m s).trans (List.map_id _)

omit D shut in
theorem Shut.each : ∀ {xs ys : List Expr}, (∀ x ∈ xs, Shut x) → (∀ y ∈ ys, Shut y) → Many.Meets (const xs) (const ys) → Paired Ev xs ys
  | [],[],_,_,_ => .nil
  | [],_::_,_,_,h => by cases h ()
  | _::_,[],_,_,h => by cases h ()
  | _::_,_::_,a,b,h => by
    have w := h ()
    cases w with
    | cons p r => exact .cons (Shut.ev (a _ (.head _)) (b _ (.head _)) fun _ => p) (Shut.each (fun x m => a x (.tail _ m)) (fun x m => b x (.tail _ m)) fun _ => r)

omit D shut in
/-- The values of the fields, from what a member of data knows of them. -/
theorem Vals.fields {I : Reading One} (sub : ∀ A P, I A P → Means d.fams nothing nothing A P) {key f} (tf : d.fams.find key = some f) (ne : key ≠ self)
    (tame : Tame I) {ps} (F : Frame f.params I key f.shape ps) {res} : ∀ {fs seen xs},
    Fields I (Data f.params I key f.shape) (after base (const seen)) fs xs →
    RowOK I (Data f.params I key f.shape) (Fine f.params I f.shape ps) res (after base (const seen)) fs →
    Vals d.fams seen (fs.map (Field.binding key)) (xs.map (· ()))
  | [],_,_,.nil,_ => trivial
  | .stored _::_,seen,_,.stored (Q := Q) (x := x) (xs := xs) q m r,o => by
    have q' := sub _ _ q
    rw [imageConst] at q'
    exact ⟨⟨Q,q',m⟩,Vals.fields sub tf ne tame F (seen := x ()::seen) r (o.2 _ _ q m)⟩
  | .child _ _::_,seen,_,.child (x := x) (xs := xs) q r,o => by
    refine ⟨⟨_,?_,q⟩,Vals.fields sub tf ne tame F (seen := x ()::seen) r (o.2 _ q)⟩
    refine .step (.eq fun i => ?_) (Many.Interp.fam I tf ne tame sub ⟨ps,F,o.1⟩)
    simp only [Field.binding,← runPlug,runFam,row,List.map_map]
    congr 1
    simp only [runPlug]
    exact List.map_congr_left fun t _ => (congrFun (imageConst seen t) i).symm

/-- **A closed member of data is a constructor** of closed members, at its own
indices. -/
theorem El.data {key f ix} (found : d.find key = some f) (none : f.params = 0) (h : El d.fams t (.fam key ix)) (c : Shut t) (ci : ∀ x ∈ ix, Shut x) :
    ∃ j r ys, f.shape.rows[j]? = some r ∧ (∀ y ∈ ys, Shut y) ∧ Ev t (.intro key j ys) ∧
      Vals d.fams [] (r.fields.map (Field.binding key)) ys ∧ Paired Ev ix (r.result.map (Yuta.Term.subst ys.reverse)) := by
  obtain ⟨P,p,m⟩ := h
  obtain ⟨tf,ne,_⟩ := covers D shut _ _ found rfl
  obtain ⟨g,I,ys,tf',tame,sub,near,⟨ps,F,fine⟩,rfl⟩ := p.ofFam nothingGood ne (key := key) (xs := const ix) (.eq fun i => by rw [rowConst])
  cases tf.symm.trans tf'
  obtain ⟨j,r,zs,tag,st,_,land,fs⟩ := m.unfold Many.Step.mono
  obtain ⟨ys,rfl⟩ : ∃ ys, zs = const ys := ⟨zs.map (· ()),by rw [const,List.map_map]; exact (List.map_id _).symm⟩
  have ok := F.2.2 r (List.mem_of_getElem? tag)
  have pe : ps = [] := List.length_eq_zero_iff.mp (F.1.trans none)
  subst pe
  have v := Vals.fields sub tf ne tame F (seen := []) (fs := r.fields) (xs := const ys) (by simpa [none,Many.Data] using fs) (by simpa [none] using ok)
  rw [show (const ys).map (· ()) = ys from rowConst ys ()] at v
  have size : ys.length = r.fields.length := by simpa using v.length
  have sc := ((Regular.of D.ready).tidy.fams _ _ found).2
  simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at sc
  have cl := (sc.2 r (List.mem_of_getElem? tag)).1
  have sh : ∀ y ∈ ys.map (run closing), Shut y := by
    intro y m; obtain ⟨z,_,rfl⟩ := List.mem_map.mp m; exact shutClose z
  refine ⟨j,r,ys.map (run closing),tag,sh,Shut.ev c (fun s => ?_) (st.trans (((closeAll ys).intro key j).trans (.eq fun i => ?_))),v.close,?_⟩
  · rw [runIntro]; congr 1
    exact (List.map_congr_left fun x m => sh x m s).trans (List.map_id _)
  · rw [rowConst]
  · refine Shut.each ci (fun y m => ?_) (land.trans ?_)
    · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
      exact shutSubst (fixedRun (by rw [List.length_reverse,List.length_map,size]; exact List.all_eq_true.mp cl t mt)) (by simpa using sh)
    · have := ((closeAll ys).reverse.near base).insts r.result
      refine this.trans fun i => ?_
      rw [rowImage,rowConst,show row i (const (ys.map (run closing))).reverse = (ys.map (run closing)).reverse by
        rw [row,List.map_reverse]; exact congrArg _ (rowConst _ i)]
      exact .refl Conv.refl _

/-! ### What the parts of a member are -/

omit D shut in
theorem Drift.pack {a x y t} (h : Drift (.pack a x y) t) : ∃ a' x' y', t = .pack a' x' y' ∧ Even x x' ∧ Even y y' := by
  refine h.keeps (I := fun t => ∃ a' x' y', t = .pack a' x' y' ∧ Even x x' ∧ Even y y') ?_ ?_ ⟨_,_,_,rfl,.refl _,.refl _⟩
  · rintro _ _ ⟨_,_,_,rfl,p,q⟩ h; cases h with | pack _ r s => exact ⟨_,_,_,rfl,p.trans (.par r),q.trans (.par s)⟩
  · rintro _ _ ⟨_,_,_,rfl,p,q⟩ h; cases h with | pack _ r s => exact ⟨_,_,_,rfl,p.trans (.drop r),q.trans (.drop s)⟩
omit D shut in
theorem samePack {a x y a' x' y' : Expr} (h : Same (ι := One) (fun _ => .pack a x y) (fun _ => .pack a' x' y')) :
    Same (ι := One) (fun _ => x) (fun _ => x') ∧ Same (ι := One) (fun _ => y) (fun _ => y') := by
  have := h ()
  change Even _ _ at this
  simp only [erase,runPack] at this
  obtain ⟨_,l,r⟩ := this
  obtain ⟨_,_,_,rfl,a,b⟩ := l.pack
  obtain ⟨_,_,_,e,c,d⟩ := r.pack
  cases e
  exact ⟨fun _ => Even.trans a c.symm,fun _ => Even.trans b d.symm⟩

omit D shut in
/-- The parts of a pair are members. -/
theorem El.parts {k b S x y} (h : El T (.pack S x y) (.sigma k b A B)) : El T x A ∧ El T y (Yuta.Term.subst [x] B) := by
  obtain ⟨P,p,n⟩ := h
  obtain ⟨P',R,a,w,q,rfl⟩ := p.ofSigma nothingGood (k := k) (b := b) (a := fun _ => A) (e := fun _ => B) (.refl _)
  obtain ⟨S',x',y',e,m,n⟩ := n
  obtain ⟨Q,r⟩ := w _ m
  obtain ⟨ex,ey⟩ := samePack (a' := S' ()) (x' := x' ()) (y' := y' ()) e
  have mx : El T (x' ()) A := ⟨_,a,m⟩
  have my : El T (y' ()) (Yuta.Term.subst [x' ()] B) := ⟨_,q _ _ r,n _ r⟩
  exact ⟨mx.swap ex.symm,(my.move (Same.open (fun _ => B) ex.symm)).swap ey.symm⟩

omit D shut in
theorem Vals.move : ∀ {bs seen seen' xs xs'}, Vals T seen bs xs → Many.Meets (const seen) (const seen') → Many.Meets (const xs) (const xs') → Vals T seen' bs xs'
  | [],_,_,[],[],_,_,_ => trivial
  | _::_,_,_,x::_,x'::_,⟨m,r⟩,h,k => by
    have p := k ()
    cases p with
    | cons p q =>
      have e : Same (ι := One) (fun _ => x) (fun _ => x') := fun _ => p
      exact ⟨(m.move (sameInst h _)).swap e,r.move (.cons e h) fun _ => q⟩
  | _,_,_,[],_::_,_,_,k => by cases k ()
  | _,_,_,_::_,[],_,_,k => by cases k ()
  | [],_,_,_::_,_,h,_,_ => h.elim
  | _::_,_,_,[],_,h,_,_ => h.elim

omit D shut in
theorem constMeets {xs ys : List Expr} (h : Paired Ev xs ys) : Many.Meets (const xs) (const ys) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a.same ih

omit D shut in
theorem Args.vals : ∀ {bs seen xs}, Args (Means T nothing nothing) (after base (const seen)) bs xs → Vals T seen bs (xs.map (· ()))
  | _,_,_,.nil => trivial
  | _,seen,_,.cons (x := x) p m r => by
    rw [imageConst] at p
    exact ⟨⟨_,p,m⟩,Args.vals (seen := x ()::seen) r⟩

/-- The indices of a family type are values of their types. -/
theorem Ty.ofFam {key f ix} (found : d.find key = some f) (none : f.params = 0) (h : Ty d.fams (.fam key ix)) :
    Vals d.fams [] (f.shape.indices.map Binder.index) ix := by
  obtain ⟨P,p⟩ := h
  obtain ⟨tf,ne,_⟩ := covers D shut _ _ found rfl
  obtain ⟨g,I,ys,tf',tame,sub,near,⟨ps,F,fine⟩,rfl⟩ := p.ofFam nothingGood ne (key := key) (xs := const ix) (.eq fun i => by rw [rowConst])
  cases tf.symm.trans tf'
  have pe : ps = [] := List.length_eq_zero_iff.mp (F.1.trans none)
  subst pe
  have a := Args.vals (seen := []) (by simpa [none] using fine.2.map sub)
  refine a.move (.refl _) ?_
  have : const (ys.map (· ())) = ys := by rw [const,List.map_map]; exact List.map_id _
  rw [this]; exact near.symm

/-- The fields of a constructor are values of their types. -/
theorem El.fields {key f ix k j ys} (found : d.find key = some f) (none : f.params = 0) (h : El d.fams (.intro k j ys) (.fam key ix))
    (c : ∀ y ∈ ys, Shut y) (ci : ∀ x ∈ ix, Shut x) :
    ∃ r, f.shape.rows[j]? = some r ∧ Vals d.fams [] (r.fields.map (Field.binding key)) ys ∧ Many.Meets (const ix) (const (r.result.map (Yuta.Term.subst ys.reverse))) := by
  obtain ⟨j',r,zs,tag,_,e,v,l⟩ := h.data D shut found none (fun s => by rw [runIntro]; congr 1; exact (List.map_congr_left fun x m => c x m s).trans (List.map_id _)) ci
  simp only [Ev,erase] at e
  obtain ⟨_,rfl,m⟩ := e.ofIntro
  have m : Many.Meets (const zs) (const ys) := by
    refine constMeets ?_
    have := (Paired.map_iff (F := Even) (f := erase)).mp m
    exact this.symm Even.symm
  refine ⟨r,tag,v.move (.refl _) m,(constMeets l).trans ?_⟩
  have := (m.reverse.near base).insts r.result
  refine (Many.Meets.trans (fun i => ?_) this).trans fun i => ?_
  · rw [rowConst,rowImage,show row i (const zs).reverse = zs.reverse by rw [row,List.map_reverse]; exact congrArg _ (rowConst _ i)]
    exact .refl Conv.refl _
  · rw [rowConst,rowImage,show row i (const ys).reverse = ys.reverse by rw [row,List.map_reverse]; exact congrArg _ (rowConst _ i)]
    exact .refl Conv.refl _

/-! ### Types below earlier values -/

/-- Each type of `bs` has a meaning, whatever members the earlier ones have. -/
def Tells (T : Yuta.Typing.Table) : List Expr → Ctx → Prop
  | _,[] => True
  | seen,b::bs => Ty T (Yuta.Term.subst seen b.ty) ∧ ∀ x, El T x (Yuta.Term.subst seen b.ty) → Tells T (x::seen) bs

omit D shut in
theorem Tells.rest : ∀ {bs seen xs cs}, Tells T seen (bs ++ cs) → Vals T seen bs xs → Tells T (xs.reverse ++ seen) cs
  | [],_,[],_,h,_ => by simpa using h
  | _::_,_,_::_,_,h,⟨m,r⟩ => by simpa using Tells.rest (h.2 _ m) r
  | [],_,_::_,_,_,h => h.elim
  | _::_,_,[],_,_,h => h.elim

theorem Tells.of : ∀ {bs g seen}, Yuta.Typing.Tele d g bs → Yuta.Typing.Formed d g → Many.Valid d.fams nothing nothing (Many.after Many.base (const seen)) g → Tells d.fams seen bs
  | [],_,_,_,_,_ => trivial
  | b::bs,g,seen,⟨⟨l,j⟩,r⟩,w,v => by
    obtain ⟨P,p,m⟩ := fundamental nothingGood nothingGood (fun _ _ h => h) (Regular.of D.ready) shut (θ := {}) (fun _ _ => runGlobal ..)
      (covers D shut) _ _ (Nat.le_refl _) (SigMap.actId _) j w _ v
    rw [imageConst] at m
    rw [imageConst,← runPlug,runUniv] at p
    obtain ⟨Q,q⟩ := (level nothingGood p m).means (fun _ _ h => h)
    refine ⟨⟨Q,q.1⟩,fun x mx => Tells.of (g := b::g) r (.cons w j) ?_⟩
    rw [← bindConst]
    obtain ⟨P,p,m⟩ := mx
    exact v.bind (by rw [imageConst]; exact p) m
end Yuta.Admission.Moves
