import research.OneContext.Copies

/-! Types as relations between `ι`-many terms. With two terms it is the
relation between two implementations of the variables of a context.

A hidden type is a variable `X`, and terms are read with `X` left in its place.
Any relation may be given for `X x₁ … xₙ`. Termination is known already, so
relations are closed under conversion and need no case for terms that wait.
A family type is read through the readings of its fields, as in `Param`. -/
namespace OneContext.Many
open UK2 UK3 Expr
open Param (Table Decl Meet self)

/-! ### What the annotations hide

The type in a pair, on a function and in a motive is never computed with. An
implementation has its own type there and the client the hidden one, so terms
are compared without them. -/

def erase : Expr → Expr
  | .univ l => .univ l
  | .var i => .var i
  | .global k => .global k
  | .pi k b a t => .pi k b (erase a) (erase t)
  | .sigma b c a t => .sigma b c (erase a) (erase t)
  | .lam k b _ t => .lam k b (.univ 0) (erase t)
  | .app f x => .app (erase f) (erase x)
  | .pack _ x y => .pack (.univ 0) (erase x) (erase y)
  | .split x _ t => .split (erase x) (.univ 0) (erase t)
  | .fam k xs => .fam k (xs.map erase)
  | .intro k j xs => .intro k j (xs.map erase)
  | .elim k p _ bs x => .elim k p (.univ 0) (bs.map erase) (erase x)

theorem eraseRun (s : Sub) (t : Expr) : erase (run s t) = run (erase ∘ s) (erase t) := by
  have natural : ∀ (s r : Sub), (∀ n j, erase (lift n (s j)) = lift n (r j)) → ∀ t, erase (run s t) = run r (erase t) := by
    intro s r stable t
    suffices ∀ d, erase (mapVars (atDepth s) d t) = mapVars (atDepth r) d (erase t) from this 0
    induction t using Expr.rec
      (motive_2 := fun xs => ∀ d, (xs.map (mapVars (atDepth s) d)).map erase = (xs.map erase).map (mapVars (atDepth r) d)) with
    | var => intro d; simp only [mapVars,erase]; split <;> simp [erase,atDepth,stable]
    | _ => intros; simp only [mapVars,erase,List.map_nil,List.map_cons, *]
  have shift : ∀ n t, erase (lift n t) = lift n (erase t) := by
    intro n t
    rw [← runShift]
    exact natural _ _ (fun n j => by simp [lift,mapVars,erase]) t
  exact natural _ _ (fun n j => shift n (s j)) t

theorem eraseLift (n t) : erase (lift n t) = lift n (erase t) := by
  rw [← runShift,eraseRun]
  have e : (erase ∘ fun i => .var (i+n)) = fun i => .var (i+n) := by funext i; simp [erase]
  rw [e,runShift]

theorem eraseSub (xs t) : erase (UK2.subst xs t) = UK2.subst (xs.map erase) (erase t) := by
  rw [← runPlug,← runPlug,eraseRun]
  congr 1
  funext i
  simp only [Function.comp_apply,plug,List.getElem?_map,List.length_map]
  cases xs[i]? <;> simp [erase]

theorem eraseApps (t : Expr) (xs : List Expr) : erase (apps t xs) = apps (erase t) (xs.map erase) := by
  induction xs generalizing t <;> simp_all [apps,erase]

theorem eraseInputs (key p m bs xs bits) :
    (inputs key p m bs xs bits).map erase = inputs key p (.univ 0) (bs.map erase) (xs.map erase) bits := by
  induction xs generalizing bits with
  | nil => simp [inputs]
  | cons x xs ih =>
    cases bits with
    | nil => simp [inputs]
    | cons bit bits => unfold inputs at *; cases bit <;> simp [ih,erase]

/-- Computation does not depend on the annotations. -/
theorem erasePar {t u} (p : Par t u) : Par (erase t) (erase u) := by
  induction p using Par.rec (motive_2 := fun xs ys _ => Pars (xs.map erase) (ys.map erase)) with
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | beta _ _ a b => simp only [eraseSub,List.map_cons,List.map_nil,erase]; exact .beta a b
  | pair _ _ _ a b c => simp only [eraseSub,List.map_cons,List.map_nil,erase]; exact .pair a b c
  | iota _ _ _ arm bits len a b c =>
    simp only [erase,eraseApps,eraseInputs]
    exact .iota (.same _) b c (by simp [arm]) bits (by simpa using len)
  | _ => simp only [erase]; constructor <;> first | assumption | exact .same _

theorem eraseJoin {t u} (p : Join t u) : Join (erase t) (erase u) := p.map _ erasePar

/-! ### Tuples -/

variable {ι : Type}
abbrev Tup (ι : Type) := ι → Expr
abbrev Rel (ι : Type) := Tup ι → Prop
/-- Which relation a tuple of types stands for. -/
abbrev Reading (ι : Type) := Tup ι → Rel ι → Prop

/-- Conversion on every side, up to the annotations. -/
def Same (t u : Tup ι) := ∀ i, Join (erase (t i)) (erase (u i))
theorem Same.refl (t : Tup ι) : Same t t := fun _ => .refl _
theorem Same.symm {t u : Tup ι} (h : Same t u) : Same u t := fun i => (h i).symm
theorem Same.trans {t u v : Tup ι} (h : Same t u) (k : Same u v) : Same t v := fun i => (h i).trans (k i)
theorem Same.of {t u : Tup ι} (h : ∀ i, Join (t i) (u i)) : Same t u := fun i => eraseJoin (h i)
theorem Same.eq {t u : Tup ι} (h : ∀ i, t i = u i) : Same t u := fun i => h i ▸ .refl _

def Saturated (P : Rel ι) := ∀ {t u}, Same t u → P t → P u

/-- One side of a list of tuples. -/
abbrev row (i : ι) (xs : List (Tup ι)) := xs.map (· i)
def Meets (xs ys : List (Tup ι)) := ∀ i, Meet ((row i xs).map erase) ((row i ys).map erase)

/-- `xs` in front of `s`, the first for variable 0. -/
def over (s : Sub) : List Expr → Sub
  | [] => s
  | x::xs => snoc (over s xs) x

/-- What the variables stand for on every side. -/
abbrev Env (ι : Type) := ι → Sub
abbrev image (s : Env ι) (t : Expr) : Tup ι := fun i => run (s i) t
def bind (s : Env ι) (x : Tup ι) : Env ι := fun i => snoc (s i) (x i)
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

theorem overRaise (s : Sub) (xs : List Expr) (t : Expr) : UK2.subst xs (run (raises s xs.length) t) = run (over s xs) t := by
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
    rw [e,snocUp]; rfl

theorem runOver (s : Sub) (xs : List Expr) (t : Expr) : run s (UK2.subst xs t) = run (over s (xs.map (run s))) t := by
  rw [runSub,← overRaise,List.length_map]

/-- The same environment, up to conversion of the values in front. -/
def Near (s r : Env ι) := ∃ (b : Env ι) (xs ys : List (Tup ι)), s = after b xs ∧ r = after b ys ∧ Meets xs ys

section
variable {xs ys zs us vs : List (Tup ι)} {x y : Tup ι}
theorem Meets.nil : Meets ([] : List (Tup ι)) [] := fun _ => .nil
theorem Meets.refl (xs : List (Tup ι)) : Meets xs xs := fun _ => .refl _
theorem Meets.symm (h : Meets xs ys) : Meets ys xs := fun i => (h i).symm
theorem Meets.trans (h : Meets xs ys) (k : Meets ys zs) : Meets xs zs := fun i => (h i).trans (k i)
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
  have l : (row i ys).length = (row i xs).length := by
    have : ∀ {us vs : List Expr}, Meet us vs → vs.length = us.length := by intro us vs h; induction h <;> simp_all
    simpa using this (m i)
  simp only [image,after]
  rw [← overRaise,← overRaise,l,eraseSub,eraseSub]
  exact (m i).inst _
theorem Near.insts {s r : Env ι} (h : Near s r) (ts : List Expr) : Meets (ts.map (image s)) (ts.map (image r)) := by
  induction ts with
  | nil => exact .nil
  | cons t _ ih => exact .cons (h.inst t) ih
theorem Meets.fam (h : Meets xs ys) (key) : Same (fun i => .fam key (row i xs)) (fun i => .fam key (row i ys)) := fun i => by
  simp only [erase]; exact (h i).fam key
theorem Meets.intro (h : Meets xs ys) (key j) : Same (fun i => .intro key j (row i xs)) (fun i => .intro key j (row i ys)) := fun i => by
  simp only [erase]
  exact (h i).map _ fun p => .intro p
theorem Meets.apps (h : Meets xs ys) (t : Tup ι) : Same (fun i => UK2.apps (t i) (row i xs)) (fun i => UK2.apps (t i) (row i ys)) := fun i => by
  simp only [eraseApps]; exact (h i).apps _
theorem Meets.of [Inhabited ι] {k l} (h : Same (fun i => .fam k (row i xs)) (fun i => .fam l (row i ys))) : k = l ∧ Meets xs ys := by
  have g := fun i => Meet.of (show Join (.fam k ((row i xs).map erase)) (.fam l ((row i ys).map erase)) by simpa only [erase] using h i)
  exact ⟨(g default).1,fun i => (g i).2⟩
theorem Meets.size [Inhabited ι] (h : Meets xs ys) : xs.length = ys.length := by
  have : ∀ {us vs : List Expr}, Meet us vs → us.length = vs.length := by intro us vs h; induction h <;> simp_all
  simpa using this (h default)
end

theorem Same.app {f g x y : Tup ι} (h : Same f g) (k : Same x y) :
    Same (fun i => .app (f i) (x i)) (fun i => .app (g i) (y i)) := fun i => by simpa only [erase] using Join.app (h i) (k i)
theorem Same.pi {k b k' b'} {a a' e e' : Tup ι} (h : Same (fun i => .pi k b (a i) (e i)) fun i => .pi k' b' (a' i) (e' i)) : Same a a' ∧ Same e e' := by
  have j := fun i => (show Join (Expr.pi _ _ _ _) (.pi _ _ _ _) by simpa only [erase] using h i).pi
  exact ⟨fun i => (j i).2.2.1,fun i => (j i).2.2.2⟩
theorem Same.sigma {k b k' b'} {a a' e e' : Tup ι} (h : Same (fun i => .sigma k b (a i) (e i)) fun i => .sigma k' b' (a' i) (e' i)) : Same a a' ∧ Same e e' := by
  have j := fun i => (show Join (Expr.sigma _ _ _ _) (.sigma _ _ _ _) by simpa only [erase] using h i).sigma
  exact ⟨fun i => (j i).2.2.1,fun i => (j i).2.2.2⟩
theorem Same.open {x y a b : Tup ι} (h : Same a b) (p : Same x y) :
    Same (fun i => UK2.subst [x i] (a i)) (fun i => UK2.subst [y i] (b i)) := fun i => by
  simp only [eraseSub,List.map_cons,List.map_nil]
  exact ((h i).map (fun t => UK2.subst [erase (x i)] t) (fun q => q.inst (.same _))).trans
    ((p i).map (fun x => UK2.subst [x] (erase (b i))) (fun q => (Par.same _).inst (.cons q .nil)))

theorem headErase (t : Expr) : Canonical.head (erase t) = Canonical.head t := by cases t <;> simp only [erase,Canonical.head]
theorem Same.head [Inhabited ι] {t u : Tup ι} {h k} (p : Same t u) (e : Canonical.head (t default) = some h)
    (f : Canonical.head (u default) = some k) : h = k :=
  Canonical.Join.head (p default) ((headErase _).trans e) ((headErase _).trans f)

/-! ### Relations for the type formers -/

/-- Functions that keep the relation. -/
def Arrow (P : Rel ι) (R : Reading ι) : Rel ι := fun f => ∀ x, P x → ∀ Q, R x Q → Q fun i => .app (f i) (x i)
/-- Pairs whose parts are related. The annotations may differ. -/
def Both (P : Rel ι) (R : Reading ι) : Rel ι := fun t => ∃ s x y : Tup ι,
  Same t (fun i => .pack (s i) (x i) (y i)) ∧ P x ∧ ∀ Q, R x Q → Q y

inductive Args (I : Reading ι) : Env ι → Ctx → List (Tup ι) → Prop where
  | nil : Args I s [] []
  | cons {s : Env ι} {b : Binder} {Q : Rel ι} {x : Tup ι} {bs : Ctx} {xs : List (Tup ι)} :
      I (image s b.ty) Q → Q x → Args I (bind s x) bs xs → Args I s (b::bs) (x::xs)

/-- Constructor fields. `D` stands for the family being defined. -/
inductive Fields (I : Reading ι) (D : List (Tup ι) → Rel ι) : Env ι → List Field → List (Tup ι) → Prop where
  | nil : Fields I D s [] []
  | stored {s : Env ι} {b : Binder} {Q : Rel ι} {x : Tup ι} {fs : List Field} {xs : List (Tup ι)} :
      I (image s b.ty) Q → Q x → Fields I D (bind s x) fs xs → Fields I D s (.stored b::fs) (x::xs)
  | child {s : Env ι} {m : YutaUsage.Mode} {ix : List Expr} {x : Tup ι} {fs : List Field} {xs : List (Tup ι)} :
      D (ix.map (image s)) x → Fields I D (bind s x) fs xs → Fields I D s (.child m ix::fs) (x::xs)

def TelOK (I : Reading ι) : Env ι → Ctx → Prop
  | _,[] => True
  | s,b::bs => (∃ Q, I (image s b.ty) Q) ∧ ∀ Q x, I (image s b.ty) Q → Q x → TelOK I (bind s x) bs

def RowOK (I : Reading ι) (D : List (Tup ι) → Rel ι) (ok : List (Tup ι) → Prop) (result : List Expr) : Env ι → List Field → Prop
  | s,[] => ok (result.map (image s))
  | s,.stored b::fs => (∃ Q, I (image s b.ty) Q) ∧ ∀ Q x, I (image s b.ty) Q → Q x → RowOK I D ok result (bind s x) fs
  | s,.child _ ix::fs => ok (ix.map (image s)) ∧ ∀ x, D (ix.map (image s)) x → RowOK I D ok result (bind s x) fs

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

/-- The least relation closed under `Step`. -/
def Data (n : Nat) (I : Reading ι) (key : String) (f : Family) (xs : List (Tup ι)) : Rel ι :=
  fun t => ∀ D : List (Tup ι) → Rel ι, (∀ xs t, Step n I D key f xs t → D xs t) → D xs t

section
variable {n : Nat} {I J : Reading ι} {key : String} {f : Family}

theorem Fields.mono {D E : List (Tup ι) → Rel ι} {s fs xs} (h : Fields I D s fs xs) (w : ∀ ix t, D ix t → E ix t) :
    Fields I E s fs xs := by
  induction h with
  | nil => exact .nil
  | stored a b _ ih => exact .stored a b ih
  | child a _ ih => exact .child (w _ _ a) ih

theorem Step.mono {D E : List (Tup ι) → Rel ι} {xs t} (h : Step n I D key f xs t) (w : ∀ ix t, D ix t → E ix t) : Step n I E key f xs t := by
  obtain ⟨j,r,ys,a,b,c,d,e⟩ := h; exact ⟨j,r,ys,a,b,c,d,e.mono w⟩

theorem Data.fold {xs t} (h : Step n I (Data n I key f) key f xs t) : Data n I key f xs t := fun D w => w _ _ (h.mono fun _ _ d => d D w)
theorem Data.unfold {xs t} (h : Data n I key f xs t) : Step n I (Data n I key f) key f xs t :=
  h (Step n I (Data n I key f) key f) fun _ _ s => s.mono fun _ _ => Data.fold
/-- Induction where each child also remembers its own membership. -/
theorem Data.induct {H : List (Tup ι) → Rel ι} (w : ∀ xs t, Step n I (fun ix y => Data n I key f ix y ∧ H ix y) key f xs t → H xs t)
    {xs t} (h : Data n I key f xs t) : H xs t :=
  (h (fun ix y => Data n I key f ix y ∧ H ix y) fun _ _ s => ⟨.fold (s.mono fun _ _ h => h.1),w _ _ s⟩).2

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

theorem Args.map {s bs xs} (h : Args I s bs xs) (w : ∀ A P, I A P → J A P) : Args J s bs xs := by
  induction h with
  | nil => exact .nil
  | cons a b _ ih => exact .cons (w _ _ a) b ih

theorem Args.length {s bs xs} (h : Args I s bs xs) : xs.length = bs.length := by induction h <;> simp_all
theorem Fields.length {D} {s fs xs} (h : Fields I D s fs xs) : xs.length = fs.length := by induction h <;> simp_all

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
  refine Data.induct (H := fun xs t => Meets (xs.take n) ps → Data n J key f xs t) ?_ d e
  rintro xs t ⟨j,r,ys,tag,st,a,l,fs⟩ e
  have a' := a.trans e
  have mem := List.mem_of_getElem? tag
  have fs' := Fields.move T (fun p h => ⟨by rw [← dataStable p]; exact h.1,fun z => by
    rw [← dataStable p]; exact h.2 ((p.take n).trans z)⟩) fs (a'.reverse.near _)
  have out := Fields.agree U same fs' (m.reverse.near _) (h.2.2 r mem) (k.2.2 r mem)
  exact .fold ⟨j,r,ys,tag,st,a,l,Fields.move U (fun p h => by rw [← dataStable p]; exact h) out ((a'.trans m).symm.reverse.near _)⟩
end

/-! ### The meaning of types -/

/-- What is given from outside: the hidden types, and the family whose fields
are being checked. -/
structure Given (G : Reading ι) : Prop where
  agree : ∀ {A B P Q}, G A P → G B Q → Same A B → P = Q
  closed : ∀ {A P}, G A P → Saturated P
  odd : ∀ {A P B h}, G A P → Same A B → (∀ i, Canonical.head (B i) = some h) → h = (3,self)

inductive Interp (T : Table) (G : Reading ι) (S : Nat → Rel ι) (ok : Nat → Prop) : Tup ι → Rel ι → Prop where
  | given : G A P → Interp T G S ok A P
  | univ : ok k → Interp T G S ok (fun _ => .univ k) (S k)
  | pi {a e : Tup ι} (R : Reading ι) : Interp T G S ok a P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → Interp T G S ok (fun i => UK2.subst [x i] (e i)) Q) → Interp T G S ok (fun i => .pi k b (a i) (e i)) (Arrow P R)
  | sigma {a e : Tup ι} (R : Reading ι) : Interp T G S ok a P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → Interp T G S ok (fun i => UK2.subst [x i] (e i)) Q) → Interp T G S ok (fun i => .sigma b c (a i) (e i)) (Both P R)
  | fam (I : Reading ι) : T.find key = some f → key ≠ self → Tame I → (∀ A P, I A P → Interp T G S ok A P) →
      Shape f.params I key f.shape xs → Interp T G S ok (fun i => .fam key (row i xs)) (Data f.params I key f.shape xs)
  | step : Same A B → Interp T G S ok B P → Interp T G S ok A P

section
variable {T : Table} {G K : Reading ι} {S S' : Nat → Rel ι} {ok ok' : Nat → Prop} {A B : Tup ι} {P Q : Rel ι}

theorem Interp.mono (h : Interp T G S ok A P) (w : ∀ k, ok k → ok' k ∧ S k = S' k) (z : ∀ A P, G A P → K A P) : Interp T K S' ok' A P := by
  induction h with
  | given g => exact .given (z _ _ g)
  | univ h => rw [(w _ h).2]; exact .univ (w _ h).1
  | pi R _ t _ i j => exact .pi R i t j
  | sigma R _ t _ i j => exact .sigma R i t j
  | fam I a b c _ s ih => exact .fam I a b c ih s
  | step r _ ih => exact .step r ih

variable [Inhabited ι] (good : Given G)
include good

theorem Interp.ofUniv {k} (h : Interp T G S ok A P) (j : Same A fun _ => .univ k) : P = S k ∧ ok k := by
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | univ o => have e := j default; simp only [erase] at e; cases e.levels; exact ⟨rfl,o⟩
  | given g => cases good.odd g j fun _ => rfl
  | _ => cases Same.head j rfl rfl

theorem Interp.ofPi {k b} {a e : Tup ι} (h : Interp T G S ok A P) (j : Same A fun i => .pi k b (a i) (e i)) :
    ∃ P' R, Interp T G S ok a P' ∧ (∀ x, P' x → ∃ Q, R x Q) ∧
      (∀ x Q, R x Q → Interp T G S ok (fun i => UK2.subst [x i] (e i)) Q) ∧ P = Arrow P' R := by
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | pi R p t q => exact ⟨_,R,.step j.pi.1.symm p,t,fun x Q r => .step (j.pi.2.open (.refl x)).symm (q x Q r),rfl⟩
  | given g => cases good.odd g j fun _ => rfl
  | _ => cases Same.head j rfl rfl

theorem Interp.ofSigma {k b} {a e : Tup ι} (h : Interp T G S ok A P) (j : Same A fun i => .sigma k b (a i) (e i)) :
    ∃ P' R, Interp T G S ok a P' ∧ (∀ x, P' x → ∃ Q, R x Q) ∧
      (∀ x Q, R x Q → Interp T G S ok (fun i => UK2.subst [x i] (e i)) Q) ∧ P = Both P' R := by
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | sigma R p t q => exact ⟨_,R,.step j.sigma.1.symm p,t,fun x Q r => .step (j.sigma.2.open (.refl x)).symm (q x Q r),rfl⟩
  | given g => cases good.odd g j fun _ => rfl
  | _ => cases Same.head j rfl rfl

theorem Interp.ofFam {key} {xs : List (Tup ι)} (ne : key ≠ self) (h : Interp T G S ok A P) (j : Same A fun i => .fam key (row i xs)) :
    ∃ f I ys, T.find key = some f ∧ Tame I ∧ (∀ A P, I A P → Interp T G S ok A P) ∧ Meets xs ys ∧
      Shape f.params I key f.shape ys ∧ P = Data f.params I key f.shape xs := by
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | fam I a _ c d s => obtain ⟨rfl,m⟩ := Meets.of j; exact ⟨_,I,_,a,c,d,m.symm,s,dataStable m⟩
  | given g => cases good.odd g j fun _ => rfl; exact absurd rfl ne
  | _ => cases Same.head j rfl rfl

omit good [Inhabited ι] in
theorem Interp.ofGiven (good : Given G) (h : Interp T G S ok A P) (g : G B Q) (j : Same A B) : P = Q := by
  have no : ∀ {C : Tup ι} {h}, Same C B → (∀ i, Canonical.head (C i) = some h) → h = (3,self) := fun j e => good.odd g j.symm e
  induction h with
  | step r _ ih => exact ih (r.symm.trans j)
  | given g' => exact good.agree g' g j
  | fam _ _ ne => cases no j fun _ => rfl; exact absurd rfl ne
  | _ => cases no j fun _ => rfl

omit good [Inhabited ι] in
theorem Arrow.agree {P : Rel ι} {R R' : Reading ι} (t : ∀ x, P x → ∃ Q, R x Q) (t' : ∀ x, P x → ∃ Q, R' x Q)
    (same : ∀ x Q Q', R x Q → R' x Q' → Q = Q') : Arrow P R = Arrow P R' := by
  funext f
  refine propext ⟨fun h x m Q r => ?_,fun h x m Q r => ?_⟩
  · obtain ⟨Q',r'⟩ := t x m; cases same x _ _ r' r; exact h x m _ r'
  · obtain ⟨Q',r'⟩ := t' x m; cases same x _ _ r r'; exact h x m _ r'

omit good [Inhabited ι] in
theorem Both.agree {P : Rel ι} {R R' : Reading ι} (t : ∀ x, P x → ∃ Q, R x Q) (t' : ∀ x, P x → ∃ Q, R' x Q)
    (same : ∀ x Q Q', R x Q → R' x Q' → Q = Q') : Both P R = Both P R' := by
  funext f
  refine propext ⟨?_,?_⟩
  · rintro ⟨s,x,y,r,m,n⟩
    refine ⟨s,x,y,r,m,fun Q q => ?_⟩
    obtain ⟨Q',r'⟩ := t x m; cases same x _ _ r' q; exact n _ r'
  · rintro ⟨s,x,y,r,m,n⟩
    refine ⟨s,x,y,r,m,fun Q q => ?_⟩
    obtain ⟨Q',r'⟩ := t' x m; cases same x _ _ q r'; exact n _ r'

/-- Equal types have the same relation. If `X` were replaced by the type `B`
that it stands for, `B` would have both its own relation and the one given for
`X`. So types are read with `X` in its place. -/
theorem Interp.agree (h : Interp T G S ok A P) (k : Interp T G S ok B Q) (j : Same A B) : P = Q := by
  induction h generalizing B Q with
  | step r _ ih => exact ih k (r.symm.trans j)
  | given g => exact (k.ofGiven good g j.symm).symm
  | univ => exact (k.ofUniv good j.symm).1.symm
  | pi R _ t _ ih body =>
    obtain ⟨P',R',p',t',q',rfl⟩ := k.ofPi good j.symm
    cases ih p' (.refl _)
    exact Arrow.agree t t' fun x _ _ r r' => body x _ r (q' x _ r') (.refl _)
  | sigma R _ t _ ih body =>
    obtain ⟨P',R',p',t',q',rfl⟩ := k.ofSigma good j.symm
    cases ih p' (.refl _)
    exact Both.agree t t' fun x _ _ r r' => body x _ r (q' x _ r') (.refl _)
  | @fam _ f xs I a ne c d s ih =>
    obtain ⟨f',J,ys,a',c',d',m,s',rfl⟩ := k.ofFam good ne j.symm
    cases a.symm.trans a'
    obtain ⟨ps,F,g⟩ := s
    obtain ⟨qs,G,g'⟩ := s'
    have e := (m.symm.take _).trans g.1
    funext t
    exact propext ⟨Data.agree c c' (fun p q => ih _ _ p (d' _ _ q) (.refl _)) F G (e.symm.trans g'.1) g.1,
      Data.agree c' c (fun p q => (ih _ _ q (d' _ _ p) (.refl _)).symm) G F (g'.1.symm.trans e) ((m.take _).trans g'.1)⟩

theorem Interp.unique (h : Interp T G S ok A P) (k : Interp T G S ok A Q) : P = Q := h.agree good k (.refl _)

omit [Inhabited ι] in
/-- Every type means a relation that conversion does not leave. -/
theorem Interp.closed (low : ∀ k, ok k → Saturated (S k)) (h : Interp T G S ok A P) : Saturated P := by
  induction h with
  | step _ _ ih => exact ih
  | given g => exact good.closed g
  | univ h => exact low _ h
  | fam => exact dataClosed _
  | pi R _ _ _ _ body => exact fun j h x m Q r => body x Q r (j.app (.refl x)) (h x m Q r)
  | sigma => exact fun j ⟨s,x,y,r,m,n⟩ => ⟨s,x,y,j.symm.trans r,m,n⟩
end

/-! ### Universes -/

/-- Related types are types with a relation, whichever it is. -/
def Level (T : Table) (G : Reading ι) (n : Nat) : Rel ι := fun A =>
  ∃ Q, Interp T G (fun k X => ∃ _ : k < n, Level T G k X) (· < n) A Q
termination_by n

theorem levelIff {T : Table} {G : Reading ι} {n A} : Level T G n A ↔ ∃ Q, Interp T G (Level T G) (· < n) A Q := by
  have e : ∀ k, k < n → (fun X => ∃ _ : k < n, Level T G k X) = Level T G k :=
    fun k h => funext fun X => propext ⟨fun ⟨_,x⟩ => x,fun x => ⟨h,x⟩⟩
  rw [Level]
  exact ⟨fun ⟨Q,h⟩ => ⟨Q,h.mono (fun k l => ⟨l,e k l⟩) fun _ _ h => h⟩,fun ⟨Q,h⟩ => ⟨Q,h.mono (fun k l => ⟨l,(e k l).symm⟩) fun _ _ h => h⟩⟩

theorem levelClosed {T : Table} {G : Reading ι} (n) : Saturated (Level T G n) := by
  intro t u j h
  rw [levelIff] at h ⊢
  exact h.imp fun _ q => .step j.symm q

/-- `H` is what is given now and `G` what is given at every level: a level does
not know the family whose fields are being checked. -/
abbrev Means (T : Table) (G H : Reading ι) := Interp T H (Level T G) (fun _ => True)
/-- Types of fields and indices. -/
abbrev Small (T : Table) (G : Reading ι) := Interp T G (Level T G) (· < 0)

section
variable {T : Table} {G H : Reading ι} {A : Tup ι} {P : Rel ι}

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

@[elab_as_elim]
theorem fromEnd {α} {p : List α → Prop} (nil : p []) (snoc : ∀ xs x, p xs → p (xs ++ [x])) (xs : List α) : p xs := by
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact nil
  | cons x _ ih => rw [List.reverse_cons]; exact snoc _ x ih

theorem starVars {n : Nat} {xs : List Expr} {t} (p : Star (apps (.var n) xs) t) : ∃ ys, t = apps (.var n) ys ∧ Meet xs ys := by
  induction xs using fromEnd generalizing t with
  | nil => exact ⟨[],Param.starVar p,.nil⟩
  | snoc xs x ih =>
    have e : apps (.var n) (xs ++ [x]) = .app (apps (.var n) xs) x := by simp [apps]
    rw [e] at p
    obtain ⟨_,x',rfl,q,r⟩ := starHead p (by
      intro f' q
      obtain ⟨ys,rfl,_⟩ := ih q
      rintro ⟨_,_,_,_,e⟩
      induction ys using fromEnd with
      | nil => cases e
      | snoc => simp [apps] at e)
    obtain ⟨ys,rfl,m⟩ := ih q
    exact ⟨ys ++ [x'],by simp [apps],m.append (.cons r.join .nil)⟩

theorem appsVar {n k : Nat} {xs ys : List Expr} (h : apps (.var n) xs = apps (.var k) ys) : n = k ∧ xs = ys := by
  induction xs using fromEnd generalizing ys with
  | nil =>
    induction ys using fromEnd with
    | nil => cases h; exact ⟨rfl,rfl⟩
    | snoc => simp [apps] at h
  | snoc xs x ih =>
    induction ys using fromEnd with
    | nil => simp [apps] at h
    | snoc ys y =>
      simp only [apps,List.foldl_append,List.foldl_cons,List.foldl_nil,Expr.app.injEq] at h
      obtain ⟨rfl,rfl⟩ := ih h.1
      exact ⟨rfl,by rw [h.2]⟩

theorem Hidden.Good.given [Inhabited ι] {V : Hidden ι} (h : V.Good) : Given V.reading := by
  refine ⟨?_,?_,?_⟩
  · rintro _ _ _ _ ⟨n,D,xs,v,rfl,rfl⟩ ⟨k,E,ys,w,rfl,rfl⟩ j
    have g : ∀ i, n = k ∧ Meet ((row i xs).map erase) ((row i ys).map erase) := by
      intro i
      have := j i
      simp only [eraseApps,erase] at this
      obtain ⟨_,a,b⟩ := this
      obtain ⟨us,rfl,p⟩ := starVars a
      obtain ⟨vs,e,q⟩ := starVars b
      obtain ⟨rfl,rfl⟩ := appsVar e
      exact ⟨rfl,p.trans q.symm⟩
    obtain rfl := (g default).1
    cases v.symm.trans w
    exact h.stable v fun i => (g i).2
  · rintro _ _ ⟨n,D,xs,v,rfl,rfl⟩; exact h.closed v xs
  · rintro _ _ B k ⟨n,D,xs,v,rfl,rfl⟩ j e
    have := j default
    simp only [eraseApps,erase] at this
    obtain ⟨_,a,b⟩ := this
    obtain ⟨ys,rfl,_⟩ := starVars a
    have := Canonical.Star.head b ((headErase _).trans (e default))
    induction ys using fromEnd with
    | nil => cases this
    | snoc => simp [apps,Canonical.head] at this

/-- One step of a state machine with a hidden state: being related as a
function `S → O × S` is being a simulation. -/
theorem simulation (S O : Rel ι) (step : Tup ι) :
    Arrow S (fun _ Q => Q = Both O fun _ Q => Q = S) step ↔
      ∀ s, S s → ∃ a o s' : Tup ι, Same (fun i => .app (step i) (s i)) (fun i => .pack (a i) (o i) (s' i)) ∧ O o ∧ S s' :=
  ⟨fun h s m => by obtain ⟨a,o,s',j,p,q⟩ := h s m _ rfl; exact ⟨a,o,s',j,p,q _ rfl⟩,
   fun h s m _ e => by subst e; obtain ⟨a,o,s',j,p,q⟩ := h s m; exact ⟨a,o,s',j,p,fun _ e => e ▸ q⟩⟩

#print axioms Interp.agree
#print axioms Hidden.Good.given
end OneContext.Many
