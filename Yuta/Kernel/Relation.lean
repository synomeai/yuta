import Yuta.Kernel.RelationalConversion

/-! Types as relations between `ι`-many terms. With two terms it is the
relation between two implementations of the variables of a context.

A hidden type is a variable `X`, and terms are read with `X` left in its place.
Any relation may be given for `X x₁ … xₙ`. Termination is known already, so
relations are closed under conversion and need no case for terms that wait.
A family type is read through the readings of its fields, as in `Param`. -/
namespace Yuta.Admission.Many
open Yuta.Term Yuta.Metatheory Expr
open Yuta.Typing (Decl Meet self)

/-! ### Tuples -/

variable {ι : Type} [Conv]
abbrev Tup (ι : Type) := ι → Expr
abbrev Rel (ι : Type) := Tup ι → Prop
/-- Which relation a tuple of types stands for. -/
abbrev Reading (ι : Type) := Tup ι → Rel ι → Prop

/-- Conversion on every side, up to the annotations. -/
def Same (t u : Tup ι) := ∀ i, Conv.eq (erase (t i)) (erase (u i))
theorem Same.refl (t : Tup ι) : Same t t := fun _ => Conv.refl _
theorem Same.symm {t u : Tup ι} (h : Same t u) : Same u t := fun i => Conv.symm (h i)
theorem Same.trans {t u v : Tup ι} (h : Same t u) (k : Same u v) : Same t v := fun i => Conv.trans (h i) (k i)
theorem Same.of {t u : Tup ι} (h : ∀ i, Join (t i) (u i)) : Same t u := fun i => Conv.of (eraseJoin (h i))
theorem Same.eq {t u : Tup ι} (h : ∀ i, t i = u i) : Same t u := fun i => h i ▸ Conv.refl _

abbrev Saturated (P : Rel ι) := StableUnder Same P

theorem Same.ofStep {x y : Tup ι} (r : Logical.Step x y) : Same x y := by
  obtain ⟨i,r,e⟩ := r
  apply Same.of
  intro j
  by_cases a : j = i
  · subst j; exact r.par.join
  · rw [e j a]; exact .refl _

/-- The observation may relate different coordinates. A neutral tuple can
expand only when it satisfies that observation. -/
def Refinement (P R : Rel ι) :=
  Reducible Logical.Step Logical.Normal (fun x => Logical.Neutral x ∧ P x) R ∧
  ∀ {x}, R x → P x

theorem Saturated.refine {P Q : Rel ι} (p : Saturated P) (q : Logical.TupleCandidate Q) :
    Refinement P (fun x => Q x ∧ P x) :=
  ⟨q.restrict (fun r => p (Same.ofStep r)),fun m => m.2⟩

/-- Unconditional expansion is possible exactly when the observation
admits every irreducible neutral tuple. -/
theorem Saturated.candidate_iff {P Q : Rel ι} (p : Saturated P) (q : Logical.TupleCandidate Q) :
    Logical.TupleCandidate (fun x => Q x ∧ P x) ↔
      ∀ x, Logical.Neutral x → (∀ y, ¬ Logical.Step x y) → P x := by
  constructor
  · exact fun c x n stuck => (c.expand n fun y r => (stuck y r).elim).2
  · intro admit
    have c := (p.refine q).1
    refine ⟨c.strong,c.closed,?_⟩
    intro x n h
    refine c.expand ⟨n,?_⟩ h
    by_cases e : ∃ y, Logical.Step x y
    · obtain ⟨y,r⟩ := e
      exact p (Same.ofStep r).symm (h y r).2
    · exact admit x n fun y r => e ⟨y,r⟩

/-- One side of a list of tuples. -/
abbrev row (i : ι) (xs : List (Tup ι)) := xs.map (· i)
def Meets (xs ys : List (Tup ι)) := ∀ i, Each Conv.eq ((row i xs).map erase) ((row i ys).map erase)

/-- `xs` in front of `s`, the first for variable 0. -/
def over (s : Sub) : List Expr → Sub
  | [] => s
  | x::xs => Yuta.Metatheory.Sub.put (over s xs) x

/-- What the variables stand for on every side. -/
abbrev Env (ι : Type) := ι → Sub
export Yuta.Metatheory.Logical (image)
def bind (s : Env ι) (x : Tup ι) : Env ι := fun i => Yuta.Metatheory.Sub.put (s i) (x i)
def after (s : Env ι) (xs : List (Tup ι)) : Env ι := fun i => over (s i) (row i xs)
/-- A closed term does not see its environment. This one is given to it. -/
abbrev base : Env ι := fun _ => .var

theorem over_append (s : Sub) (xs ys : List Expr) : over s (xs ++ ys) = over (over s ys) xs := by
  induction xs <;> simp_all [over]
theorem after_append (s : Env ι) (xs ys : List (Tup ι)) : after s (xs ++ ys) = after (after s ys) xs := by
  funext i; simp [after,over_append]

theorem overLift (s : Sub) (xs : List Expr) (t : Expr) : run (over s xs) (lift xs.length t) = run s t := by
  induction xs with
  | nil => rw [List.length_nil,lift_zero]; rfl
  | cons x xs ih => rw [List.length_cons,← lift_add,over,snocLift,ih]

theorem overPlug (xs : List Expr) : over .var xs = plug xs := by
  induction xs with
  | nil => funext i; simp [over,plug]
  | cons x xs ih => rw [over,ih,plugSnoc]

theorem overRaise (s : Sub) (xs : List Expr) (t : Expr) : Yuta.Term.subst xs (run (raises s xs.length) t) = run (over s xs) t := by
  induction xs generalizing t with
  | nil => rw [runEmpty]; rfl
  | cons x xs ih =>
    rw [← openOne]
    have : run (plug xs) ∘ raises s xs.length = over s xs := by
      funext i
      have := ih (.var i)
      simpa [runVar,← runPlug] using this
    have e : run (up (plug xs)) (run (raises s (x::xs).length) t) = run (up (over s xs)) t := by
      rw [runRun]
      congr 1
      funext i
      cases i with
      | zero => simp [raises,up,runVar]
      | succ i =>
        simp only [Function.comp_apply,List.length_cons,raises,up,← this]
        exact runLift (plug xs) 1 _
    rw [e,Compute.beta]; rfl

theorem runOver (s : Sub) (xs : List Expr) (t : Expr) : run s (Yuta.Term.subst xs t) = run (over s (xs.map (run s))) t := by
  rw [runSub,← overRaise,List.length_map]

/-- The same environment, up to conversion of the values in front. -/
def Near (s r : Env ι) := ∃ (b : Env ι) (xs ys : List (Tup ι)), s = after b xs ∧ r = after b ys ∧ Meets xs ys

section
variable {xs ys zs us vs : List (Tup ι)} {x y : Tup ι}
theorem Meets.nil : Meets ([] : List (Tup ι)) [] := fun _ => .nil
theorem Meets.refl (xs : List (Tup ι)) : Meets xs xs := fun _ => .refl Conv.refl _
theorem Meets.symm (h : Meets xs ys) : Meets ys xs := fun i => (h i).symm Conv.symm
theorem Meets.trans (h : Meets xs ys) (k : Meets ys zs) : Meets xs zs := fun i => (h i).trans Conv.trans (k i)
theorem Meets.cons (h : Same x y) (k : Meets xs ys) : Meets (x::xs) (y::ys) := fun i => .cons (h i) (k i)
theorem Meets.append (h : Meets xs ys) (k : Meets us vs) : Meets (xs ++ us) (ys ++ vs) := fun i => by simpa [row] using (h i).append (k i)
theorem Meets.reverse (h : Meets xs ys) : Meets xs.reverse ys.reverse := fun i => by simpa [row,List.map_reverse] using (h i).reverse
theorem Meets.take (h : Meets xs ys) (n) : Meets (xs.take n) (ys.take n) := fun i => by simpa [row,List.map_take] using (h i).take n
theorem Meets.near (h : Meets xs ys) (b : Env ι) : Near (after b xs) (after b ys) := ⟨b,_,_,rfl,rfl,h⟩
theorem Near.refl (s : Env ι) : Near s s := ⟨s,[],[],rfl,rfl,.nil⟩
theorem Near.symm {s r : Env ι} : Near s r → Near r s := fun ⟨b,xs,ys,e,f,m⟩ => ⟨b,ys,xs,f,e,m.symm⟩
theorem Near.bind {s r : Env ι} (h : Near s r) (x : Tup ι) : Near (Many.bind s x) (Many.bind r x) := by
  obtain ⟨b,xs,ys,rfl,rfl,m⟩ := h
  exact ⟨b,x::xs,x::ys,rfl,rfl,.cons (.refl _) m⟩
theorem Near.inst {s r : Env ι} (h : Near s r) (t : Expr) : Same (image s t) (image r t) := by
  obtain ⟨b,xs,ys,rfl,rfl,m⟩ := h
  intro i
  have l : (row i ys).length = (row i xs).length := by simpa using (m i).size.symm
  simp only [image,after]
  rw [← overRaise,← overRaise,l,eraseSub,eraseSub]
  exact Conv.inst _ (m i)
theorem Near.insts {s r : Env ι} (h : Near s r) (ts : List Expr) : Meets (ts.map (image s)) (ts.map (image r)) := by
  induction ts with
  | nil => exact .nil
  | cons t _ ih => exact .cons (h.inst t) ih
theorem Meets.fam (h : Meets xs ys) (key) : Same (fun i => .fam key (row i xs)) (fun i => .fam key (row i ys)) := fun i => by
  simp only [erase]; exact Conv.fam (h i)
theorem Meets.intro (h : Meets xs ys) (key j) : Same (fun i => .intro key j (row i xs)) (fun i => .intro key j (row i ys)) := fun i => by
  simp only [erase]; exact Conv.intro (h i)
theorem Meets.apps (h : Meets xs ys) (t : Tup ι) : Same (fun i => Yuta.Term.apps (t i) (row i xs)) (fun i => Yuta.Term.apps (t i) (row i ys)) := fun i => by
  simp only [eraseApps]; exact Conv.apps (Conv.refl _) (h i)
theorem Meets.of [Inhabited ι] {k l} (h : Same (fun i => .fam k (row i xs)) (fun i => .fam l (row i ys))) : k = l ∧ Meets xs ys := by
  have g := fun i => Conv.ofFam (show Conv.eq (.fam k ((row i xs).map erase)) (.fam l ((row i ys).map erase)) by simpa only [erase] using h i)
  exact ⟨(g default).1,fun i => (g i).2⟩
theorem Meets.size [Inhabited ι] (h : Meets xs ys) : xs.length = ys.length := by simpa using (h default).size
end

theorem Same.app {f g x y : Tup ι} (h : Same f g) (k : Same x y) :
    Same (fun i => .app (f i) (x i)) (fun i => .app (g i) (y i)) := fun i => by simpa only [erase] using Conv.app (h i) (k i)
theorem Same.pi {k b k' b'} {a a' e e' : Tup ι} (h : Same (fun i => .pi k b (a i) (e i)) fun i => .pi k' b' (a' i) (e' i)) :
    Same a a' ∧ ∀ {x y : Tup ι}, Same x y → Same (fun i => Yuta.Term.subst [x i] (e i)) fun i => Yuta.Term.subst [y i] (e' i) := by
  have j := fun i => Conv.ofPi (show Conv.eq (Expr.pi _ _ _ _) (.pi _ _ _ _) by simpa only [erase] using h i)
  exact ⟨fun i => (j i).1,fun p i => by simpa only [eraseSub,List.map_cons,List.map_nil] using (j i).2 (p i)⟩
theorem Same.sigma {k b k' b'} {a a' e e' : Tup ι} (h : Same (fun i => .sigma k b (a i) (e i)) fun i => .sigma k' b' (a' i) (e' i)) :
    Same a a' ∧ ∀ {x y : Tup ι}, Same x y → Same (fun i => Yuta.Term.subst [x i] (e i)) fun i => Yuta.Term.subst [y i] (e' i) := by
  have j := fun i => Conv.ofSigma (show Conv.eq (Expr.sigma _ _ _ _) (.sigma _ _ _ _) by simpa only [erase] using h i)
  exact ⟨fun i => (j i).1,fun p i => by simpa only [eraseSub,List.map_cons,List.map_nil] using (j i).2 (p i)⟩
theorem Same.open {x y : Tup ι} (a : Tup ι) (p : Same x y) :
    Same (fun i => Yuta.Term.subst [x i] (a i)) (fun i => Yuta.Term.subst [y i] (a i)) := fun i => by
  simp only [eraseSub,List.map_cons,List.map_nil]
  exact Conv.inst _ (.cons (p i) .nil)

theorem headErase (t : Expr) : Canonical.head (erase t) = Canonical.head t := by cases t <;> simp only [erase,Canonical.head]
theorem Same.head [Inhabited ι] {t u : Tup ι} {h k} (p : Same t u) (e : Canonical.head (t default) = some h)
    (f : Canonical.head (u default) = some k) : h = k :=
  Conv.head (p default) ((headErase _).trans e) ((headErase _).trans f)

/-! ### Relations for the type formers -/

/-- Functions that keep the relation. -/
abbrev applyAt (f x : Tup ι) : Tup ι := fun i => .app (f i) (x i)
abbrev Arrow := ArrowOf (applyAt (ι := ι))

omit [Conv] in
private theorem appStep {f x u : Tup ι} (n : Logical.Neutral f) (r : Logical.Step (applyAt f x) u) :
    (∃ g, Logical.Step f g ∧ u = applyAt g x) ∨ (∃ y, Logical.Step x y ∧ u = applyAt f y) := by
  obtain ⟨i,r,e⟩ := r
  rcases Red.inertApp (n i) r with ⟨_,s,b⟩ | ⟨_,s,b⟩
  · obtain ⟨g,h,a,z⟩ := Logical.Step.replace s
    refine .inl ⟨g,h,?_⟩
    funext j; by_cases p : j = i
    · subst j; simpa only [applyAt,a] using b
    · simpa only [applyAt,z j p] using e j p
  · obtain ⟨y,h,a,z⟩ := Logical.Step.replace s
    refine .inr ⟨y,h,?_⟩
    funext j; by_cases p : j = i
    · subst j; simpa only [applyAt,a] using b
    · simpa only [applyAt,z j p] using e j p

omit [Conv] in
theorem Arrow.candidate {P : Rel ι} {R : Reading ι} (is : List ι) (cover : ∀ i, i ∈ is)
    (cp : Logical.TupleCandidate P) (total : ∀ x, P x → ∃ Q, R x Q)
    (cq : ∀ x Q, R x Q → Logical.TupleCandidate Q)
    (stable : ∀ {x y Q Q'}, Logical.Step x y → R x Q → R y Q' → Q = Q') :
    Logical.TupleCandidate (Arrow P R) := by
  refine ⟨?_,?_,?_⟩
  · intro f m
    have v : P (fun _ => .var 0) := cp.expand (fun _ => rfl) fun _ ⟨_,r,_⟩ => nomatch r
    obtain ⟨Q,r⟩ := total _ v
    exact fun i => ((cq _ _ r).strong (m _ v Q r) i).reflect (.app · (.var 0)) .appL
  · refine ArrowOf.closed (app := applyAt) ?_ fun x Q r => (cq x Q r).closed
    rintro f g ⟨i,r,e⟩ x
    exact ⟨i,.appL r,fun j h => by simp only [applyAt,e j h]⟩
  · exact ArrowOf.expand (app := applyAt) (fun _ _ _ => rfl) appStep
      (fun _ h => Logical.Normal.acc (cp.strong h) is cover) cp.closed total cq stable

/-- Pairs whose parts are related. The annotations may differ. -/
def observePair (fields : Tup ι → Tup ι → Prop) (t : Tup ι) :=
  ∃ s x y : Tup ι, Same t (fun i => .pack (s i) (x i) (y i)) ∧ fields x y

abbrev Both := BothOf (observePair (ι := ι))

/-- Each coordinate may take a different number of steps to its pair.
No finiteness assumption is needed for this observation. -/
abbrev PackedAt (T : Tup ι) := BothOf (Packed Logical.Normal
  (fun t u => ∀ i, Reds (t i) (u i)) (fun s a => ∀ i, Join (s i) (a i))
  (fun s x y i => .pack (s i) (x i) (y i)) T)

/-- An actual packing supplies the witness needed by conversion semantics. -/
theorem PackedAt.observe {T t s x y : Tup ι} {P : Rel ι} {R : Reading ι}
    (h : PackedAt T P R t) (r : ∀ i, Reds (t i) (.pack (s i) (x i) (y i))) : Both P R t :=
  ⟨s,x,y,Same.of fun i => (r i).star.join,(h.2 s x y r).2⟩

omit [Conv] in
theorem PackedAt.candidate [Inhabited ι] {T : Tup ι} {P : Rel ι} {R : Reading ι} :
    Logical.TupleCandidate (PackedAt T P R) := by
  unfold PackedAt BothOf
  refine Packed.candidate (Logical.tuple (P := fun _ => SN) fun _ => strongCandidate) ?_ ?_
  · rintro t u v ⟨i,r,e⟩ w j
    by_cases a : j = i
    · subst j; exact .cons r (w i)
    · rw [← e j a]; exact w j
  · intro t s x y n w
    obtain ⟨v,r,q⟩ := Reds.inertPack (n default) (w default)
    obtain ⟨u,h,e,z⟩ := Logical.Step.replace r
    refine ⟨u,h,fun i => ?_⟩
    by_cases a : i = default
    · subst i; rw [e]; exact q
    · rw [z i a]; exact w i

abbrev Args := Telescope.Args (image (ι := ι)) bind
abbrev Fields := Telescope.Fields (image (ι := ι)) bind
abbrev TelOK := Telescope.TelOK (image (ι := ι)) bind
abbrev RowOK := Telescope.RowOK (image (ι := ι)) bind

/-- What a reading must satisfy by itself. -/
structure Tame (I : Reading ι) : Prop where
  join : ∀ {A B P}, I A P → Same A B → I B P
  same : ∀ {A P Q}, I A P → I A Q → P = Q
  closed : ∀ {A P}, I A P → Saturated P

/-! ### Members of a family -/

/-- The same constructor on every side, with related fields. -/
def Step (n : Nat) (I : Reading ι) (D : List (Tup ι) → Rel ι) (key : String) (f : Family) (xs : List (Tup ι)) : Rel ι := fun t =>
  ∃ j r ys, f.rows[j]? = some r ∧ Same t (fun i => .intro key j (row i ys)) ∧ Meets (ys.take n) (xs.take n) ∧
    Meets xs (r.result.map (image (after base ys.reverse))) ∧ Fields I D (after base (ys.take n).reverse) (r.fields.drop n) (ys.drop n)

section
variable {n : Nat} {I J : Reading ι} {key : String} {f : Family}

theorem Step.mono {D E : List (Tup ι) → Rel ι} {xs t} (h : Step n I D key f xs t) (w : ∀ ix t, D ix t → E ix t) : Step n I E key f xs t := by
  obtain ⟨j,r,ys,a,b,c,d,e⟩ := h; exact ⟨j,r,ys,a,b,c,d,e.mono w⟩

abbrev Data (n : Nat) (I : Reading ι) (key : String) (f : Family) :=
  Least (fun D => Step n I D key f) Step.mono

theorem dataClosed (xs) : Saturated (Data n I key f xs) := by
  intro t u j h
  obtain ⟨k,r,ys,a,b,c⟩ := h.unfold
  exact .fold ⟨k,r,ys,a,j.symm.trans b,c⟩

theorem dataStable {xs ys} (m : Meets xs ys) : Data n I key f xs = Data n I key f ys := by
  have : ∀ {xs ys}, Meets xs ys → ∀ t, Data n I key f xs t → Data n I key f ys t := by
    intro xs ys m t h
    obtain ⟨k,r,zs,a,b,c,d,e⟩ := h.unfold
    exact .fold ⟨k,r,zs,a,b,c.trans (m.take n),m.symm.trans d,e⟩
  funext t; exact propext ⟨this m t,this m.symm t⟩

theorem Data.move {xs ys t} (m : Meets xs ys) (h : Data n I key f xs t) : Data n I key f ys t :=
  dataStable m ▸ h

theorem Args.move (T : Tame I) {s r bs xs} (h : Args I s bs xs) (p : Near s r) : Args I r bs xs := by
  induction h generalizing r with
  | nil => exact .nil
  | cons a b _ ih => exact .cons (T.join a (p.inst _)) b (ih (p.bind _))

/-- Seen from equal values, fields have the same members. -/
theorem Fields.move {D : List (Tup ι) → Rel ι} (T : Tame I) (st : ∀ {ix iy x}, Meets ix iy → D ix x → D iy x)
    {s r fs xs} (h : Fields I D s fs xs) (p : Near s r) : Fields I D r fs xs := by
  induction h generalizing r with
  | nil => exact .nil
  | stored q hx _ ih => exact .stored (T.join q (p.inst _)) hx (ih (p.bind _))
  | child hx _ ih => exact .child (st (p.insts _) hx) (ih (p.bind _))

theorem Args.append {s bs xs cs ys} (a : Args I s bs xs) (b : Args I (after s xs.reverse) cs ys) : Args I s (bs ++ cs) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons p q _ ih =>
    refine .cons p q (ih ?_)
    rw [List.reverse_cons,after_append] at b
    exact b

theorem Args.split {s bs cs xs} (h : Args I s (bs ++ cs) xs) :
    Args I s bs (xs.take bs.length) ∧ Args I (after s (xs.take bs.length).reverse) cs (xs.drop bs.length) := by
  induction bs generalizing s xs with
  | nil => exact ⟨.nil,h⟩
  | cons b bs ih =>
    cases h with
    | cons a q t =>
      obtain ⟨u,v⟩ := ih t
      refine ⟨.cons a q u,?_⟩
      rw [List.length_cons,List.take_succ_cons,List.drop_succ_cons,List.reverse_cons,after_append]
      exact v

/-! ### When a family type has a meaning -/

def Fine (n : Nat) (I : Reading ι) (f : Family) (ps xs : List (Tup ι)) : Prop :=
  Meets (xs.take n) ps ∧ Args I (after base ps.reverse) ((f.indices.drop n).map Binder.index) (xs.drop n)

/-- The index and field types, once the parameters are `ps`. -/
def Frame (n : Nat) (I : Reading ι) (key : String) (f : Family) (ps : List (Tup ι)) : Prop :=
  ps.length = n ∧ TelOK I (after base ps.reverse) ((f.indices.drop n).map Binder.index) ∧
  ∀ r ∈ f.rows, RowOK I (Data n I key f) (Fine n I f ps) r.result (after base ps.reverse) (r.fields.drop n)

/-- `ps` need not be the parameters that are written: they are equal to them. -/
def Shape (n : Nat) (I : Reading ι) (key : String) (f : Family) (xs : List (Tup ι)) : Prop := ∃ ps, Frame n I key f ps ∧ Fine n I f ps xs

theorem Fine.near {ps qs xs} (T : Tame I) (h : Fine n I f ps xs) (p : Meets ps qs) : Fine n I f qs xs :=
  ⟨h.1.trans p,Args.move T h.2 (p.reverse.near _)⟩

/-- Two readings that agree on types give a family the same members. -/
theorem Fields.agree (U : Tame J) (same : ∀ {A P Q}, I A P → J A Q → P = Q) {ps qs res fs s r xs}
    (h : Fields I (fun ix y => Data n I key f ix y ∧ (Meets (ix.take n) ps → Data n J key f ix y)) s fs xs) (m : Near s r)
    (o : RowOK I (Data n I key f) (Fine n I f ps) res s fs) (t : RowOK J (Data n J key f) (Fine n J f qs) res r fs) :
    Fields J (Data n J key f) r fs xs := by
  induction h generalizing r with
  | nil => exact .nil
  | @stored s b Q x fs xs q hx _ ih =>
    obtain ⟨⟨Q',q'⟩,t⟩ := t
    cases same q (U.join q' (m.inst _).symm)
    exact .stored q' hx (ih (m.bind _) (o.2 _ _ q hx) (t _ _ q' hx))
  | @child s c ix x fs xs hx _ ih =>
    have b := hx.2 o.1.1
    rw [dataStable (m.insts ix)] at b
    exact .child b (ih (m.bind _) (o.2 _ hx.1) (t.2 _ b))

theorem Data.agree (T : Tame I) (U : Tame J) (same : ∀ {A P Q}, I A P → J A Q → P = Q) {ps qs}
    (h : Frame n I key f ps) (k : Frame n J key f qs) (m : Meets ps qs) {xs t}
    (e : Meets (xs.take n) ps) (d : Data n I key f xs t) : Data n J key f xs t := by
  refine Least.induct (H := fun xs t => Meets (xs.take n) ps → Data n J key f xs t) ?_ d e
  rintro xs t ⟨j,r,ys,tag,st,a,l,fs⟩ e
  have a' := a.trans e
  have mem := List.mem_of_getElem? tag
  have fs' := Fields.move T (fun p h => ⟨Data.move p h.1,fun z =>
    Data.move p (h.2 ((p.take n).trans z))⟩) fs (a'.reverse.near _)
  have out := Fields.agree U same fs' (m.reverse.near _) (h.2.2 r mem) (k.2.2 r mem)
  exact .fold ⟨j,r,ys,tag,st,a,l,Fields.move (D := Data n J key f) U Data.move out ((a'.trans m).symm.reverse.near _)⟩
end

/-! ### The meaning of types -/

/-- What is given from outside: the hidden types, and the family whose fields
are being checked. -/
structure Given (G : Reading ι) : Prop where
  agree : ∀ {A B P Q}, G A P → G B Q → Same A B → P = Q
  closed : ∀ {A P}, G A P → Saturated P
  odd : ∀ {A P B h}, G A P → Same A B → (∀ i, Canonical.head (B i) = some h) → h = (3,self)

abbrev tupleForms (ι : Type) : TypeForms (Tup ι) where
  univ k _ := .univ k
  pi k b a e i := .pi k b (a i) (e i)
  sigma b c a e i := .sigma b c (a i) (e i)
  fam key xs i := .fam key (row i xs)
  inst x e i := Yuta.Term.subst [x i] (e i)
  app := applyAt
  observe _ := observePair
  step := Same

inductive FamilyMeaning (T : Yuta.Typing.Table) : FamiliesOf (Tup ι) where
  | declared : T.find key = some f → key ≠ self → Tame I → Shape f.params I key f.shape xs →
      FamilyMeaning T I key xs (Data f.params I key f.shape xs)

abbrev Interp (T : Yuta.Typing.Table) (G : Reading ι) :=
  ReadsType (tupleForms ι) G (FamilyMeaning T)

section
variable {T : Yuta.Typing.Table} {G K : Reading ι} {S S' : Nat → Rel ι} {ok ok' : Nat → Prop} {A B : Tup ι} {P Q : Rel ι}

theorem Interp.fam {key f xs} (I : Reading ι) (a : T.find key = some f) (b : key ≠ self)
    (c : Tame I) (d : ∀ A P, I A P → Interp T G S ok A P) (s : Shape f.params I key f.shape xs) :
    Interp T G S ok (fun i => .fam key (row i xs)) (Data f.params I key f.shape xs) :=
  .read I (.declared a b c s) d

theorem Interp.mono (h : Interp T G S ok A P) (w : ∀ k, ok k → ok' k ∧ S k = S' k) (z : ∀ A P, G A P → K A P) : Interp T K S' ok' A P :=
  ReadsType.map h w z (fun f => f)

variable [Inhabited ι] (good : Given G)
include good

theorem Interp.ofUniv {k} (h : Interp T G S ok A P) (j : Same A fun _ => .univ k) : P = S k ∧ ok k := by
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | univ o => have e := j default; simp only [erase] at e; cases Conv.ofUniv e; exact ⟨rfl,o⟩
  | given g => cases good.odd g j fun _ => rfl
  | _ => cases Same.head j rfl rfl

theorem Interp.ofPi {k b} {a e : Tup ι} (h : Interp T G S ok A P) (j : Same A fun i => .pi k b (a i) (e i)) :
    ∃ P' R, Interp T G S ok a P' ∧ (∀ x, P' x → ∃ Q, R x Q) ∧
      (∀ x Q, R x Q → Interp T G S ok (fun i => Yuta.Term.subst [x i] (e i)) Q) ∧ P = Arrow P' R := by
  refine ReadsType.binder (a := a) (e := e) (form := Arrow) h
    (fun B => Same B ((tupleForms ι).pi k b a e)) j (fun p r => r.symm.trans p)
    ?base ?_ ?_ ?pi ?sigma
  case base => intro _ _ g p; cases good.odd g p fun _ => rfl
  case pi =>
    intro _ _ _ _ _ v p
    exact ReadsType.Binder.transport v (.step p.pi.1.symm ·)
      (fun x => (.step (p.pi.2 (.refl x)).symm ·)) (fun _ _ => rfl)
  all_goals intros; rename_i p; cases Same.head p rfl rfl

theorem Interp.ofSigma {k b} {a e : Tup ι} (h : Interp T G S ok A P) (j : Same A fun i => .sigma k b (a i) (e i)) :
    ∃ P' R, Interp T G S ok a P' ∧ (∀ x, P' x → ∃ Q, R x Q) ∧
      (∀ x Q, R x Q → Interp T G S ok (fun i => Yuta.Term.subst [x i] (e i)) Q) ∧ P = Both P' R := by
  refine ReadsType.binder (a := a) (e := e) (form := Both) h
    (fun B => Same B ((tupleForms ι).sigma k b a e)) j (fun p r => r.symm.trans p)
    ?base ?_ ?_ ?pi ?sigma
  case base => intro _ _ g p; cases good.odd g p fun _ => rfl
  case sigma =>
    intro _ _ _ _ _ v p
    exact ReadsType.Binder.transport v (.step p.sigma.1.symm ·)
      (fun x => (.step (p.sigma.2 (.refl x)).symm ·)) (fun _ _ => rfl)
  all_goals intros; rename_i p; cases Same.head p rfl rfl

theorem Interp.ofFam {key} {xs : List (Tup ι)} (ne : key ≠ self) (h : Interp T G S ok A P) (j : Same A fun i => .fam key (row i xs)) :
    ∃ f I ys, T.find key = some f ∧ Tame I ∧ (∀ A P, I A P → Interp T G S ok A P) ∧ Meets xs ys ∧
      Shape f.params I key f.shape ys ∧ P = Data f.params I key f.shape xs := by
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | read I rule d =>
    obtain ⟨a,_,c,s⟩ := rule
    obtain ⟨rfl,m⟩ := Meets.of j; exact ⟨_,I,_,a,c,d,m.symm,s,dataStable m⟩
  | given g => cases good.odd g j fun _ => rfl; exact absurd rfl ne
  | _ => cases Same.head j rfl rfl

omit good [Inhabited ι] in
theorem Interp.ofGiven (good : Given G) (h : Interp T G S ok A P) (g : G B Q) (j : Same A B) : P = Q := by
  have no : ∀ {C : Tup ι} {h}, Same C B → (∀ i, Canonical.head (C i) = some h) → h = (3,self) := fun j e => good.odd g j.symm e
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | given g' => exact good.agree g' g j
  | read _ rule => obtain ⟨_,ne,_,_⟩ := rule; cases no j fun _ => rfl; exact absurd rfl ne
  | _ => cases no j fun _ => rfl

/-- Equal types have the same relation. If `X` were replaced by the type `B`
that it stands for, `B` would have both its own relation and the one given for
`X`. So types are read with `X` in its place. -/
theorem Interp.agree (h : Interp T G S ok A P) (k : Interp T G S ok B Q) (j : Same A B) : P = Q := by
  refine ReadsType.unique (L := tupleForms ι) (F := FamilyMeaning T) (G := G) (S := S) (ok := ok)
    (fun r m => .step (Same.symm r) m)
    (fun g m => (Interp.ofGiven good m g (.refl _)).symm)
    (fun m => (Interp.ofUniv good m (.refl _)).1)
    (fun m => Interp.ofPi good m (.refl _)) (fun m => Interp.ofSigma good m (.refl _))
    ?_ h (.step j k)
  intro I key xs U V rule ih other
  obtain ⟨a,ne,c,s⟩ := rule
  obtain ⟨f',J,ys,a',c',d',m,s',rfl⟩ := Interp.ofFam good ne other (.refl _)
  cases a.symm.trans a'
  obtain ⟨ps,F,g⟩ := s
  obtain ⟨qs,G,g'⟩ := s'
  have e := (m.symm.take _).trans g.1
  funext t
  exact propext ⟨Data.agree c c' (fun p q => ih _ _ p _ (d' _ _ q)) F G (e.symm.trans g'.1) g.1,
    Data.agree c' c (fun p q => (ih _ _ q _ (d' _ _ p)).symm) G F (g'.1.symm.trans e) ((m.take _).trans g'.1)⟩

theorem Interp.unique (h : Interp T G S ok A P) (k : Interp T G S ok A Q) : P = Q := h.agree good k (.refl _)

omit [Inhabited ι] in
/-- Every type means a relation that conversion does not leave. -/
theorem Interp.closed (low : ∀ k, ok k → Saturated (S k)) (h : Interp T G S ok A P) : Saturated P := by
  refine ReadsType.closedUnder Saturated good.closed low ?_ ?_ ?_ h
  · intro _ _ _ _ rule; cases rule; exact dataClosed _
  · exact fun j ⟨s,x,y,r,m,n⟩ => ⟨s,x,y,j.symm.trans r,m,n⟩
  · intro _ _ _ _ _ _ body
    exact ArrowOf.closed (app := applyAt) (fun j x => j.app (.refl x)) body

end

/-! ### Universes -/

/-- Related types are types with a relation, whichever it is. -/
abbrev Level (T : Yuta.Typing.Table) (G : Reading ι) :=
  ReadsType.level (tupleForms ι) G (FamilyMeaning T) (fun _ p => p)

theorem levelIff {T : Yuta.Typing.Table} {G : Reading ι} {n A} : Level T G n A ↔ ∃ Q, Interp T G (Level T G) (· < n) A Q :=
  ReadsType.levelIff (guard := fun _ p => p)

theorem levelClosed {T : Yuta.Typing.Table} {G : Reading ι} (n) : Saturated (Level T G n) := by
  intro t u j h
  rw [levelIff] at h ⊢
  exact h.imp fun _ q => .step j.symm q

/-- `H` is what is given now and `G` what is given at every level: a level does
not know the family whose fields are being checked. -/
abbrev Means (T : Yuta.Typing.Table) (G H : Reading ι) := Interp T H (Level T G) (fun _ => True)
/-- Types of fields and indices. -/
abbrev Small (T : Yuta.Typing.Table) (G : Reading ι) := Interp T G (Level T G) (· < 0)

section
variable {T : Yuta.Typing.Table} {G H : Reading ι} {A : Tup ι} {P : Rel ι}

theorem Means.closed (good : Given H) (h : Means T G H A P) : Saturated P := Interp.closed good (fun k _ => fun {_ _} => levelClosed k) h

theorem Small.lift (sub : ∀ A P, G A P → H A P) (h : Small T G A P) : Means T G H A P := h.mono (fun _ _ => ⟨trivial,rfl⟩) sub

theorem smallTame [Inhabited ι] (good : Given G) : Tame (Small T G) :=
  ⟨fun h j => .step j.symm h,fun h k => h.unique good k,fun h => h.closed good fun k _ => fun {_ _} => levelClosed k⟩

theorem Level.means (sub : ∀ A P, G A P → H A P) {n} (h : Level T G n A) :
    ∃ P, Means T G H A P ∧ ∀ m, n ≤ m → Interp T G (Level T G) (· < m) A P := by
  obtain ⟨P,p⟩ := levelIff.mp h
  exact ⟨P,p.mono (fun _ _ => ⟨trivial,rfl⟩) sub,fun m le => p.mono (fun k (l : k < n) => ⟨Nat.lt_of_lt_of_le l le,rfl⟩) fun _ _ h => h⟩
end

/-! ### Hidden types -/

/-- Relations for the variables that are left in place: `V n` for `X x₁ … xₘ`,
where `X` is variable `n`. -/
abbrev Hidden (ι : Type) := Nat → Option (List (Tup ι) → Rel ι)

def Hidden.reading (V : Hidden ι) : Reading ι := fun A P => ∃ n D xs, V n = some D ∧ (A = fun i => apps (.var n) (row i xs)) ∧ P = D xs

structure Hidden.Good (V : Hidden ι) : Prop where
  closed : ∀ {n D}, V n = some D → ∀ xs, Saturated (D xs)
  stable : ∀ {n D xs ys}, V n = some D → Meets xs ys → D xs = D ys

theorem Hidden.Good.given [Conv.Free] [Inhabited ι] {V : Hidden ι} (h : V.Good) : Given V.reading := by
  refine ⟨?_,?_,?_⟩
  · rintro _ _ _ _ ⟨n,D,xs,v,rfl,rfl⟩ ⟨k,E,ys,w,rfl,rfl⟩ j
    have g := fun i => Conv.Free.ofVar (by simpa only [eraseApps,erase] using j i)
    obtain rfl := (g default).1
    cases v.symm.trans w
    exact h.stable v fun i => (g i).2
  · rintro _ _ ⟨n,D,xs,v,rfl,rfl⟩; exact h.closed v xs
  · rintro _ _ B k ⟨n,D,xs,v,rfl,rfl⟩ j e
    have := j default
    simp only [eraseApps,erase] at this
    exact (Conv.Free.neutral this ((headErase _).trans (e default))).elim

/-- One step of a state machine with a hidden state: being related as a
function `S → O × S` is being a simulation. -/
theorem simulation (S O : Rel ι) (step : Tup ι) :
    Arrow S (fun _ Q => Q = Both O fun _ Q => Q = S) step ↔
      ∀ s, S s → ∃ a o s' : Tup ι, Same (fun i => .app (step i) (s i)) (fun i => .pack (a i) (o i) (s' i)) ∧ O o ∧ S s' :=
  ⟨fun h s m => by obtain ⟨a,o,s',j,p,q⟩ := h s m _ rfl; exact ⟨a,o,s',j,p,q _ rfl⟩,
   fun h s m _ e => by subst e; obtain ⟨a,o,s',j,p,q⟩ := h s m; exact ⟨a,o,s',j,p,fun _ e => e ▸ q⟩⟩

#print axioms Interp.agree
#print axioms Hidden.Good.given
end Yuta.Admission.Many
