import research.UK3.Fundamental
import research.UK3.Canonical

/-! The meaning of types as relations between `ι`-many closed terms, with any
relation given for a hidden type. With two terms it is the relation between
two implementations; with one it is the predicate of canonical forms. A hidden
type may be a family without constructors or a constant `X : Type`.

Only closed terms are related and termination is known already, so relations
need no case for variables. They are closed under conversion instead. -/
namespace UK3.Many
open UK2 Expr

/-- The code behind the operations, on each side. A hidden constant is its own
code. -/
class Sides (ι : Type) where
  code : ι → String → Expr
  closed : ∀ i key s, run s (code i key) = code i key

variable {ι : Type} [Sides ι]
abbrev Tup (ι : Type) := ι → Expr
abbrev Rel (ι : Type) := Tup ι → Prop

/-! ### What the annotations hide

The type in a pair, on a function, and in a motive is never computed with. An
implementation has its own type there, and the client the hidden one, so terms
are compared without them, and with the code of the operations in place. -/

def bare (i : ι) : Expr → Expr
  | .univ l => .univ l
  | .var i => .var i
  | .global k => Sides.code i k
  | .pi k b a t => .pi k b (bare i a) (bare i t)
  | .sigma b c a t => .sigma b c (bare i a) (bare i t)
  | .lam k b _ t => .lam k b (.univ 0) (bare i t)
  | .app f x => .app (bare i f) (bare i x)
  | .pack _ x y => .pack (.univ 0) (bare i x) (bare i y)
  | .split x _ t => .split (bare i x) (.univ 0) (bare i t)
  | .fam k xs => .fam k (xs.map (bare i))
  | .intro k j xs => .intro k j (xs.map (bare i))
  | .elim k p _ bs x => .elim k p (.univ 0) (bs.map (bare i)) (bare i x)

section
variable {i : ι}

theorem bareNatural (s r : Sub) (stable : ∀ n j, bare i (lift n (s j)) = lift n (r j)) (t : Expr) :
    bare i (run s t) = run r (bare i t) := by
  suffices ∀ d, bare i (mapVars (atDepth s) d t) = mapVars (atDepth r) d (bare i t) from this 0
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ d, (xs.map (mapVars (atDepth s) d)).map (bare i) =
      (xs.map (bare i)).map (mapVars (atDepth r) d)) with
  | var => intro d; simp only [mapVars,bare]; split <;> simp [bare,atDepth,stable]
  | global k =>
    intro d
    simp only [mapVars,bare]
    exact ((congrFun (runUnder r d) _).symm.trans (Sides.closed i k _)).symm
  | _ => intros; simp only [mapVars,bare,List.map_nil,List.map_cons, *]

theorem bareLift (n t) : bare i (lift n t) = lift n (bare i t) := by
  rw [← runShift]
  apply bareNatural
  intros; simp [lift,mapVars,bare]

theorem bareRun (s t) : bare i (run s t) = run (bare i ∘ s) (bare i t) :=
  bareNatural _ _ (fun n j => bareLift n (s j)) _

theorem bareSub (xs t) : bare i (UK2.subst xs t) = UK2.subst (xs.map (bare i)) (bare i t) := by
  rw [← runPlug,← runPlug,bareRun]
  congr 1
  funext i
  simp only [Function.comp_apply,plug,List.getElem?_map,List.length_map]
  cases xs[i]? <;> simp [bare]

theorem bareApps (t : Expr) (xs : List Expr) : bare i (apps t xs) = apps (bare i t) (xs.map (bare i)) := by
  induction xs generalizing t <;> simp_all [apps,bare]

theorem bareInputs (key p m bs xs bits) :
    (inputs key p m bs xs bits).map (bare i) = inputs key p (.univ 0) (bs.map (bare i)) (xs.map (bare i)) bits := by
  induction xs generalizing bits with
  | nil => simp [inputs]
  | cons x xs ih =>
    cases bits with
    | nil => simp [inputs]
    | cons bit bits => unfold inputs at *; cases bit <;> simp [ih,bare]

/-- Computation does not depend on the annotations. -/
theorem barePar {t u} (p : Par t u) : Par (bare i t) (bare i u) := by
  induction p using Par.rec (motive_2 := fun xs ys _ => Pars (xs.map (bare i)) (ys.map (bare i))) with
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | beta _ _ a b => simp only [bareSub,List.map_cons,List.map_nil,bare]; exact .beta a b
  | pair _ _ _ a b c => simp only [bareSub,List.map_cons,List.map_nil,bare]; exact .pair a b c
  | iota _ _ _ arm bits len a b c =>
    simp only [bare,bareApps,bareInputs]
    exact .iota (.same _) b c (by simp [arm]) bits (by simpa using len)
  | global => exact .same _
  | _ => simp only [bare]; constructor <;> first | assumption | exact .same _

theorem bareStar {t u} (p : Star t u) : Star (bare i t) (bare i u) := p.map _ barePar
theorem bareJoin {t u} (p : Join t u) : Join (bare i t) (bare i u) := p.map _ barePar

end

theorem Star.pack {s x y u} (p : Star (.pack s x y) u) :
    ∃ s' x' y', u = .pack s' x' y' ∧ Star s s' ∧ Star x x' ∧ Star y y' := by
  generalize e : Expr.pack s x y = t at p
  induction p generalizing s x y with
  | refl => exact ⟨_,_,_,e.symm,.refl,.refl,.refl⟩
  | cons h _ ih =>
    subst e
    cases h with
    | pack a b c => obtain ⟨_,_,_,e,k,l,m⟩ := ih rfl; exact ⟨_,_,_,e,.cons a k,.cons b l,.cons c m⟩

/-- The annotations have to go: a pair made by the implementation `B` and the
same pair written by the client are not convertible while `S` is hidden. -/
theorem annotated (x y : Expr) :
    ¬ Join (.pack (.sigma m n (.fam "B" []) (.fam "B" [])) x y)
      (.pack (.sigma m n (.fam "S" []) (.fam "S" [])) x y) := by
  rintro ⟨z,p,q⟩
  obtain ⟨_,_,_,rfl,a,_⟩ := Star.pack p
  obtain ⟨_,_,_,e,b,_⟩ := Star.pack q
  cases e
  have h := (Join.sigma ⟨_,a,b⟩).2.2.1
  have := Canonical.Join.head h rfl rfl
  simp at this

/-- Conversion on every side, up to the annotations. -/
def Same (t u : Tup ι) := ∀ i, Join (bare i (t i)) (bare i (u i))
theorem Same.refl (t : Tup ι) : Same t t := fun _ => .refl _
theorem Same.symm {t u : Tup ι} (h : Same t u) : Same u t := fun i => (h i).symm
theorem Same.trans {t u v : Tup ι} (h : Same t u) (k : Same u v) : Same t v := fun i => (h i).trans (k i)
theorem Same.of {t u : Tup ι} (h : ∀ i, Join (t i) (u i)) : Same t u := fun i => bareJoin (h i)
theorem Same.eq {t u : Tup ι} (h : ∀ i, t i = u i) : Same t u := fun i => h i ▸ .refl _

def Saturated (P : Rel ι) := ∀ {t u}, Same t u → P t → P u

/-! ### Relations for the type formers -/

/-- Functions that keep the relation. -/
def Arrow (P : Rel ι) (R : Tup ι → Rel ι → Prop) : Rel ι :=
  fun f => ∀ x, P x → ∀ Q, R x Q → Q fun i => .app (f i) (x i)

/-- Pairs whose parts are related. The annotations may differ. -/
def Both (P : Rel ι) (R : Tup ι → Rel ι → Prop) : Rel ι := fun t => ∃ s x y : Tup ι,
  Same t (fun i => .pack (s i) (x i) (y i)) ∧ P x ∧ ∀ Q, R x Q → Q y

/-- One side of a list of tuples. -/
abbrev row (i : ι) (xs : List (Tup ι)) := xs.map (· i)

/-- The relations of the declared families and of the hidden constants. A
hidden family has any saturated relation as its `data`. -/
structure Model (ι : Type) where
  known : String → Prop
  data : String → List (Tup ι) → Rel ι
  index : String → List (Tup ι) → Prop
  hidden : String → Option (List (Tup ι) → Rel ι)

inductive Interp (M : Model ι) (S : Nat → Rel ι) (ok : Nat → Prop) (kn : String → Prop) :
    Tup ι → Rel ι → Prop where
  | univ : ok k → Interp M S ok kn (fun _ => .univ k) (S k)
  | pi {a e : Tup ι} (R : Tup ι → Rel ι → Prop) : Interp M S ok kn a P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → Interp M S ok kn (fun i => UK2.subst [x i] (e i)) Q) →
      Interp M S ok kn (fun i => .pi k b (a i) (e i)) (Arrow P R)
  | sigma {a e : Tup ι} (R : Tup ι → Rel ι → Prop) : Interp M S ok kn a P → (∀ x, P x → ∃ Q, R x Q) →
      (∀ x Q, R x Q → Interp M S ok kn (fun i => UK2.subst [x i] (e i)) Q) →
      Interp M S ok kn (fun i => .sigma b c (a i) (e i)) (Both P R)
  | fam : kn key → M.index key xs → Interp M S ok kn (fun i => .fam key (row i xs)) (M.data key xs)
  | hidden : M.hidden key = some D → (∀ i : ι, Sides.code i key = .global key) →
      Interp M S ok kn (fun i => apps (.global key) (row i xs)) (D xs)
  | step : Same A B → Interp M S ok kn B P → Interp M S ok kn A P

structure Model.Good (M : Model ι) : Prop where
  data : ∀ key xs, Saturated (M.data key xs)
  stable : ∀ {key xs ys}, Same (fun i => .fam key (row i xs)) (fun i => .fam key (row i ys)) →
    M.data key xs = M.data key ys
  hidden : ∀ {key D}, M.hidden key = some D → ∀ xs, Saturated (D xs)
  same : ∀ {key D xs ys}, M.hidden key = some D →
    Same (fun i => apps (.global key) (row i xs)) (fun i => apps (.global key) (row i ys)) → D xs = D ys

/-! ### One type has one relation -/

/-- The former of a type. A hidden constant keeps its name under arguments. -/
def former : Expr → Option (Nat × String)
  | .univ _ => some (0,"")
  | .pi .. => some (1,"")
  | .sigma .. => some (2,"")
  | .fam key _ => some (3,key)
  | .global key => some (4,key)
  | .app f _ => match former f with
    | some (4,key) => some (4,key)
    | _ => none
  | _ => none

theorem Par.former {t u h} (p : Par t u) (e : former t = some h) : former u = some h := by
  induction p using Par.rec (motive_2 := fun _ _ _ => True) generalizing h with
  | app _ _ ih _ =>
    simp only [Many.former] at e ⊢
    split at e
    · rename_i f; rw [ih f]; exact e
    · contradiction
  | _ => first | trivial | simp_all [Many.former]

theorem Star.former {t u h} (p : Star t u) (e : former t = some h) : former u = some h := by
  induction p with
  | refl => exact e
  | cons l _ ih => exact ih (Par.former l e)

theorem Join.former {t u h k} (p : Join t u) (e : former t = some h) (f : former u = some k) : h = k := by
  obtain ⟨_,l,r⟩ := p
  exact Option.some.inj ((Star.former l e).symm.trans (Star.former r f))

/-- A name that is its own code on this side. -/
abbrev Fixed (i : ι) (h : Nat × String) := h.1 = 4 → Sides.code i h.2 = .global h.2

theorem formerBare {i : ι} {t h} (e : former t = some h) (k : Fixed i h) : former (bare i t) = some h := by
  induction t using Expr.rec (motive_2 := fun _ => True) generalizing h with
  | global key => cases e; simp only [bare]; rw [k rfl]; rfl
  | app f _ ih _ =>
    simp only [former,bare] at e ⊢
    split at e
    · rename_i g; cases e; rw [ih g k]; rfl
    · cases e
  | _ => first | trivial | simp_all [former,bare]

theorem Same.former [Inhabited ι] {t u : Tup ι} {h k} (p : Same t u) (e : former (t default) = some h)
    (f : former (u default) = some k) (a : Fixed (default : ι) h := by nofun) (b : Fixed (default : ι) k := by nofun) :
    h = k := Join.former (p default) (formerBare e a) (formerBare f b)

theorem formerApps (key : String) (xs : List Expr) : former (apps (.global key) xs) = some (4,key) := by
  suffices ∀ t, former t = some (4,key) → former (apps t xs) = some (4,key) from this _ rfl
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih => intro t h; exact ih _ (by simp [former,h])

theorem open_ {x y a b : Tup ι} (h : Same a b) (p : Same x y) :
    Same (fun i => UK2.subst [x i] (a i)) (fun i => UK2.subst [y i] (b i)) := fun i => by
  simp only [bareSub,List.map_cons,List.map_nil]
  exact ((h i).map (fun t => UK2.subst [bare i (x i)] t) (fun q => q.inst (.same _))).trans
    ((p i).map (fun x => UK2.subst [x] (bare i (b i))) (fun q => (Par.same _).inst (.cons q .nil)))

theorem Same.app {f g x y : Tup ι} (h : Same f g) (k : Same x y) :
    Same (fun i => .app (f i) (x i)) (fun i => .app (g i) (y i)) := fun i => by
  simpa only [bare] using Join.app (h i) (k i)

theorem Same.levels [Inhabited ι] {k l : Nat} (h : Same (fun _ : ι => .univ k) fun _ => .univ l) : k = l := by
  have j := h default
  simp only [bare] at j
  exact j.levels

section
variable {M : Model ι} {S : Nat → Rel ι} {ok : Nat → Prop} {kn : String → Prop} {A B : Tup ι} {P Q : Rel ι}

omit [Sides ι] in
theorem Arrow.agree {P : Rel ι} {R R' : Tup ι → Rel ι → Prop} (t : ∀ x, P x → ∃ Q, R x Q)
    (t' : ∀ x, P x → ∃ Q, R' x Q) (same : ∀ x Q Q', R x Q → R' x Q' → Q = Q') : Arrow P R = Arrow P R' := by
  funext f
  refine propext ⟨fun h x m Q r => ?_,fun h x m Q r => ?_⟩
  · obtain ⟨Q',r'⟩ := t x m; cases same x _ _ r' r; exact h x m _ r'
  · obtain ⟨Q',r'⟩ := t' x m; cases same x _ _ r r'; exact h x m _ r'

theorem Both.agree {P : Rel ι} {R R' : Tup ι → Rel ι → Prop} (t : ∀ x, P x → ∃ Q, R x Q)
    (t' : ∀ x, P x → ∃ Q, R' x Q) (same : ∀ x Q Q', R x Q → R' x Q' → Q = Q') : Both P R = Both P R' := by
  funext f
  refine propext ⟨?_,?_⟩
  · rintro ⟨s,x,y,r,m,n⟩
    refine ⟨s,x,y,r,m,fun Q q => ?_⟩
    obtain ⟨Q',r'⟩ := t x m; cases same x _ _ r' q; exact n _ r'
  · rintro ⟨s,x,y,r,m,n⟩
    refine ⟨s,x,y,r,m,fun Q q => ?_⟩
    obtain ⟨Q',r'⟩ := t' x m; cases same x _ _ q r'; exact n _ r'

/-- Convertible types have the same relation. With filled types this fails:
once `S` is replaced by the family `B` it stands for, `B` would have both its
equality and the relation given for `S`. So types are read with `S` hidden. -/
theorem Interp.agree [Inhabited ι] (good : M.Good) (h : Interp M S ok kn A P) (k : Interp M S ok kn B Q)
    (j : Same A B) : P = Q := by
  induction h generalizing B Q with
  | step r _ ih => exact ih k (r.symm.trans j)
  | univ =>
    induction k with
    | step r _ ih => exact ih (j.trans r)
    | univ => cases j.levels; rfl
    | hidden _ c => have := Same.former j rfl (formerApps ..) (b := fun _ => c _); simp at this
    | _ => have := Same.former j rfl rfl; simp at this
  | fam =>
    induction k with
    | step r _ ih => exact ih (j.trans r)
    | fam => have e := Same.former j rfl rfl; simp at e; subst e; exact good.stable j
    | hidden _ c => have := Same.former j rfl (formerApps ..) (b := fun _ => c _); simp at this
    | _ => have := Same.former j rfl rfl; simp at this
  | hidden d c =>
    induction k with
    | step r _ ih => exact ih (j.trans r)
    | hidden e c' =>
      have h := Same.former j (formerApps ..) (formerApps ..) (fun _ => c _) (fun _ => c' _)
      simp at h; subst h; cases d.symm.trans e; exact good.same d j
    | _ => have := Same.former j (formerApps ..) rfl (a := fun _ => c _); simp at this
  | pi R _ t _ ih body =>
    induction k with
    | step r _ ih => exact ih (j.trans r)
    | pi R' p t' q =>
      cases ih p fun i => (show Join (Expr.pi _ _ _ _) (.pi _ _ _ _) by simpa only [bare] using j i).pi.2.2.1
      exact Arrow.agree t t' fun x _ _ r r' =>
        body x _ r (q x _ r') (open_ (fun i => (show Join (Expr.pi _ _ _ _) (.pi _ _ _ _) by simpa only [bare] using j i).pi.2.2.2) (.refl x))
    | hidden _ c => have := Same.former j rfl (formerApps ..) (b := fun _ => c _); simp at this
    | _ => have := Same.former j rfl rfl; simp at this
  | sigma R _ t _ ih body =>
    induction k with
    | step r _ ih => exact ih (j.trans r)
    | sigma R' p t' q =>
      cases ih p fun i => (show Join (Expr.sigma _ _ _ _) (.sigma _ _ _ _) by simpa only [bare] using j i).sigma.2.2.1
      exact Both.agree t t' fun x _ _ r r' =>
        body x _ r (q x _ r') (open_ (fun i => (show Join (Expr.sigma _ _ _ _) (.sigma _ _ _ _) by simpa only [bare] using j i).sigma.2.2.2) (.refl x))
    | hidden _ c => have := Same.former j rfl (formerApps ..) (b := fun _ => c _); simp at this
    | _ => have := Same.former j rfl rfl; simp at this

/-- Every type means a relation that conversion does not leave. -/
theorem Interp.saturated (good : M.Good) (low : ∀ k, ok k → Saturated (S k)) (h : Interp M S ok kn A P) :
    Saturated P := by
  induction h with
  | step _ _ ih => exact ih
  | univ h => exact low _ h
  | fam => exact good.data _ _
  | hidden d _ => exact good.hidden d _
  | pi R _ _ _ _ body => exact fun j h x m Q r => body x Q r (j.app (.refl x)) (h x m Q r)
  | sigma =>
    exact fun j ⟨s,x,y,r,m,n⟩ => ⟨s,x,y,j.symm.trans r,m,n⟩
end

/-! ### Declared families -/

/-- Several values, newest first, in front of a substitution. -/
def over (s : Sub) : List Expr → Sub
  | [] => s
  | x::xs => snoc (over s xs) x

/-- A term on every side. -/
abbrev image (s : ι → Sub) (a : Expr) : Tup ι := fun i => run (s i) a
abbrev bind (s : ι → Sub) (x : Tup ι) : ι → Sub := fun i => snoc (s i) (x i)
abbrev after (s : ι → Sub) (xs : List (Tup ι)) : ι → Sub := fun i => over (s i) (row i xs)

/-- Arguments of a telescope that is read under `s`. -/
inductive Args (I : Tup ι → Rel ι → Prop) : (ι → Sub) → Ctx → List (Tup ι) → Prop where
  | nil : Args I s [] []
  | cons {s : ι → Sub} {b : Binder} {Q : Rel ι} {x : Tup ι} {bs : Ctx} {xs : List (Tup ι)} :
      I (image s b.ty) Q → Q x → Args I (bind s x) bs xs → Args I s (b::bs) (x::xs)

/-- Constructor fields. `D` stands for the family being defined. -/
inductive Fields (I : Tup ι → Rel ι → Prop) (D : List (Tup ι) → Rel ι) :
    (ι → Sub) → List Field → List (Tup ι) → Prop where
  | nil : Fields I D s [] []
  | stored {s : ι → Sub} {b : Binder} {Q : Rel ι} {x : Tup ι} {fs : List Field} {xs : List (Tup ι)} :
      I (image s b.ty) Q → Q x → Fields I D (bind s x) fs xs → Fields I D s (.stored b::fs) (x::xs)
  | child {s : ι → Sub} {m : YutaUsage.Mode} {ix : List Expr} {x : Tup ι} {fs : List Field} {xs : List (Tup ι)} :
      D (ix.map (image s)) x → Fields I D (bind s x) fs xs → Fields I D s (.child m ix::fs) (x::xs)

/-- The same constructor on every side, with related fields. -/
def Step (I : Tup ι → Rel ι → Prop) (D : List (Tup ι) → Rel ι) (key : String) (f : Family)
    (xs : List (Tup ι)) : Rel ι := fun t => ∃ j r ys, f.rows[j]? = some r ∧
  Same t (fun i => .intro key j (row i ys)) ∧
  Same (fun i => .fam key (row i xs)) (fun i => .fam key (row i (r.result.map (image (after (fun _ => .var) ys.reverse))))) ∧
  Fields I D (fun _ => .var) r.fields ys

/-- The least relation closed under `Step`. -/
def Data (I : Tup ι → Rel ι → Prop) (key : String) (f : Family) (xs : List (Tup ι)) : Rel ι :=
  fun t => ∀ D : List (Tup ι) → Rel ι, (∀ xs t, Step I D key f xs t → D xs t) → D xs t

section
variable {I : Tup ι → Rel ι → Prop} {key : String} {f : Family}

omit [Sides ι] in
theorem Fields.mono {D E : List (Tup ι) → Rel ι} {s fs xs} (h : Fields I D s fs xs)
    (w : ∀ ix t, D ix t → E ix t) : Fields I E s fs xs := by
  induction h with
  | nil => exact .nil
  | stored a b _ ih => exact .stored a b ih
  | child a _ ih => exact .child (w _ _ a) ih

theorem Step.mono {D E : List (Tup ι) → Rel ι} {xs t} (h : Step I D key f xs t)
    (w : ∀ ix t, D ix t → E ix t) : Step I E key f xs t := by
  obtain ⟨j,r,ys,a,b,c,d⟩ := h; exact ⟨j,r,ys,a,b,c,d.mono w⟩

theorem Data.fold {xs t} (h : Step I (Data I key f) key f xs t) : Data I key f xs t :=
  fun D w => w _ _ (h.mono fun _ _ d => d D w)

theorem Data.unfold {xs t} (h : Data I key f xs t) : Step I (Data I key f) key f xs t :=
  h (Step I (Data I key f) key f) fun _ _ s => s.mono fun _ _ => Data.fold

/-- Induction where each child also remembers its own membership. -/
theorem Data.induct {H : List (Tup ι) → Rel ι}
    (w : ∀ xs t, Step I (fun ix y => Data I key f ix y ∧ H ix y) key f xs t → H xs t)
    {xs t} (h : Data I key f xs t) : H xs t :=
  (h (fun ix y => Data I key f ix y ∧ H ix y) fun _ _ s =>
    ⟨.fold (s.mono fun _ _ h => h.1),w _ _ s⟩).2

theorem Data.saturated (xs) : Saturated (Data I key f xs) := by
  intro t u j h
  obtain ⟨k,r,ys,a,b,c,d⟩ := h.unfold
  exact .fold ⟨k,r,ys,a,j.symm.trans b,c,d⟩

theorem Data.stable {xs ys} (j : Same (fun i => .fam key (row i xs)) (fun i => .fam key (row i ys))) :
    Data I key f xs = Data I key f ys := by
  have : ∀ {xs ys}, Same (fun i => .fam key (row i xs)) (fun i => .fam key (row i ys)) →
      ∀ t, Data I key f xs t → Data I key f ys t := by
    intro xs ys j t h
    obtain ⟨k,r,zs,a,b,c,d⟩ := h.unfold
    exact .fold ⟨k,r,zs,a,b,j.symm.trans c,d⟩
  funext t; exact propext ⟨this j t,this j.symm t⟩

/-- First-order data: constructors only, of the families that `ok` allows. -/
inductive Datum (ok : String → Bool) : Expr → Prop where
  | intro {key : String} {j : Nat} {xs : List Expr} : ok key = true → (∀ x ∈ xs, Datum ok x) → Datum ok (.intro key j xs)

/-- All sides have one common value. -/
def Settled (ok : String → Bool) (t : Tup ι) := ∃ v, Datum ok v ∧ ∀ i, Join (bare i (t i)) v

/-- Data without functions or hidden parts: related means equal. -/
theorem Data.settled {ok} (open_ : ok key = true) (first : ∀ r ∈ f.rows, ∀ b, Field.stored b ∈ r.fields →
      ∀ s Q x, I (image s b.ty) Q → Q x → Settled ok x) {xs t} (h : Data I key f xs t) : Settled ok t := by
  refine Data.induct (H := fun _ t => Settled ok t) (fun xs t s => ?_) h
  obtain ⟨j,r,ys,a,b,c,d⟩ := s
  have mem := List.mem_of_getElem? a
  have fields : ∀ {s fs ys}, Fields I (fun ix y => Data I key f ix y ∧ Settled ok y) s fs ys →
      (∀ x ∈ fs, x ∈ r.fields) → ∀ y ∈ ys, Settled ok y := by
    intro s fs ys d
    induction d with
    | nil => simp
    | stored a b _ ih =>
      exact fun sub => List.forall_mem_cons.mpr ⟨first r mem _ (sub _ (List.mem_cons_self ..)) _ _ _ a b,
        ih fun x h => sub x (List.mem_cons_of_mem _ h)⟩
    | child a _ ih =>
      exact fun sub => List.forall_mem_cons.mpr ⟨a.2,ih fun x h => sub x (List.mem_cons_of_mem _ h)⟩
  have all : ∀ {ys : List (Tup ι)}, (∀ y ∈ ys, Settled ok y) → ∃ vs : List Expr, (∀ v ∈ vs, Datum ok v) ∧
      ∀ i, ∀ F : List Expr → Expr, (∀ {u v}, Pars u v → Par (F u) (F v)) →
        Join (F ((row i ys).map (bare i))) (F vs) := by
    intro ys h
    induction ys with
    | nil => exact ⟨[],by simp,fun _ _ _ => .refl _⟩
    | cons y ys ih =>
      obtain ⟨⟨v,g,h⟩,rest⟩ := List.forall_mem_cons.mp h
      obtain ⟨vs,gs,k⟩ := ih rest
      exact ⟨v::vs,List.forall_mem_cons.mpr ⟨g,gs⟩,fun i F m =>
        ((h i).map (fun w => F (w::(row i ys).map (bare i))) fun p => m (.cons p (.same _))).trans
          (k i (fun ws => F (v::ws)) fun p => m (.cons (.same _) p))⟩
  obtain ⟨vs,g,h⟩ := all (fields d fun _ h => h)
  exact ⟨.intro key j vs,.intro open_ g,fun i => (b i).trans (by simpa only [bare] using h i (.intro key j) .intro)⟩
end

/-! ### All declarations -/

/-- The types of stored fields and indices, over the older families. -/
abbrev Small (M : Model ι) := Interp M (fun _ _ => True) (fun _ => False) M.known

/-- What is given for the hidden types: `family` for a family without
constructors, `constant` for `X : Type`. -/
structure Given (ι : Type) where
  family : String → Option (List (Tup ι) → Rel ι) := fun _ => none
  constant : String → Option (List (Tup ι) → Rel ι) := fun _ => none

structure Given.Good (g : Given ι) : Prop where
  family : ∀ {key D}, g.family key = some D → (∀ xs, Saturated (D xs)) ∧ ∀ {xs ys},
    Same (fun i => .fam key (row i xs)) (fun i => .fam key (row i ys)) → D xs = D ys
  constant : ∀ {key D}, g.constant key = some D → (∀ xs, Saturated (D xs)) ∧ ∀ {xs ys},
    Same (fun i => apps (.global key) (row i xs)) (fun i => apps (.global key) (row i ys)) → D xs = D ys

def model (g : Given ι) : List (String × Bool × Family) → Model ι
  | [] => ⟨fun _ => False,fun _ _ _ => False,fun _ _ => False,g.constant⟩
  | (key,_,f)::fs => {
      known := fun k => k = key ∨ (model g fs).known k
      data := fun k => if k = key then (g.family key).getD (Data (Small (model g fs)) key f) else (model g fs).data k
      index := fun k => if k = key then Args (Small (model g fs)) (fun _ => .var) (f.indices.map Binder.index)
        else (model g fs).index k
      hidden := g.constant }

theorem modelGood {g : Given ι} (h : g.Good) (fs) : (model g fs).Good := by
  induction fs with
  | nil => exact ⟨fun _ _ _ _ _ h => h.elim,fun _ => rfl,fun e => (h.constant e).1,fun e => (h.constant e).2⟩
  | cons z fs ih =>
    obtain ⟨key,_,f⟩ := z
    refine ⟨?_,?_,fun e => (h.constant e).1,fun e => (h.constant e).2⟩
    · intro k xs
      simp only [model]
      split
      · cases e : g.family key with
        | some D => exact (h.family e).1 xs
        | none => exact Data.saturated xs
      · exact ih.data _ _
    · intro k xs ys j
      simp only [model]
      split
      · subst k
        cases e : g.family key with
        | some D => exact (h.family e).2 j
        | none => exact Data.stable j
      · exact ih.stable j

/-! ### Universes -/

/-- Related types are types with a relation, whichever it is. -/
def Level (M : Model ι) (n : Nat) : Rel ι := fun T =>
  ∃ Q, Interp M (fun k X => ∃ _ : k < n, Level M k X) (· < n) M.known T Q
termination_by n

abbrev Means (M : Model ι) := Interp M (Level M) (fun _ => True) (fun _ => True)

theorem levelSaturated (M : Model ι) (n) : Saturated (Level M n) := by
  intro t u j h
  rw [Level] at h ⊢
  exact h.imp fun _ q => .step j.symm q

theorem Means.saturated {M : Model ι} (good : M.Good) {A P} (h : Means M A P) : Saturated P :=
  Interp.saturated good (fun k _ => fun {_ _} => levelSaturated M k) h

/-- Related values for every variable. -/
def Valid (M : Model ι) (s : ι → Sub) (g : Ctx) := ∀ (j : Nat) (b : Binder), g[j]? = some b →
  ∃ P, Means M (fun i => run (s i) (lift (j+1) b.ty)) P ∧ P (fun i => s i j)

/-- One step of a state machine with a hidden state: being related as a
function `S → O × S` is being a simulation. -/
theorem simulation (S O : Rel ι) (step : Tup ι) :
    Arrow S (fun _ Q => Q = Both O fun _ Q => Q = S) step ↔
      ∀ s, S s → ∃ a o s' : Tup ι, Same (fun i => .app (step i) (s i)) (fun i => .pack (a i) (o i) (s' i)) ∧ O o ∧ S s' :=
  ⟨fun h s m => by obtain ⟨a,o,s',j,p,q⟩ := h s m _ rfl; exact ⟨a,o,s',j,p,q _ rfl⟩,
   fun h s m _ e => by subst e; obtain ⟨a,o,s',j,p,q⟩ := h s m; exact ⟨a,o,s',j,p,fun _ e => e ▸ q⟩⟩

#print axioms Interp.agree
#print axioms Interp.saturated
end UK3.Many
