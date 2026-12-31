import Yuta.Kernel.Declarations
import Yuta.Kernel.FundamentalLemma

/-! The meaning of types when families have parameters. In `UK3` the meaning
of a family is built from the families declared before it. `List A` cannot be
read that way, since `A` may be newer than `List`. Here a family type has a
meaning when the types of its fields have one, found by the same relation, so
the order of declaration plays no part. -/
namespace Yuta.Admission.Many
open Yuta.Term

/-- Two lists that are `E` in every place. -/
inductive Each (E : Expr → Expr → Prop) : List Expr → List Expr → Prop where
  | nil : Each E [] []
  | cons : E x y → Each E xs ys → Each E (x::xs) (y::ys)

section
variable {E : Expr → Expr → Prop} {xs ys us vs : List Expr}
theorem Each.append (h : Each E xs ys) (k : Each E us vs) : Each E (xs ++ us) (ys ++ vs) := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih
theorem Each.reverse (h : Each E xs ys) : Each E xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => rw [List.reverse_cons,List.reverse_cons]; exact ih.append (.cons a .nil)
theorem Each.take (h : Each E xs ys) (n) : Each E (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp only [List.take_nil]; exact .nil
  | cons a _ ih => cases n with | zero => exact .nil | succ n => exact .cons a (ih n)
theorem Each.drop (h : Each E xs ys) (n) : Each E (xs.drop n) (ys.drop n) := by
  induction h generalizing n with
  | nil => simp only [List.drop_nil]; exact .nil
  | cons a h ih => cases n with | zero => exact .cons a h | succ n => exact ih n
theorem Each.size (h : Each E xs ys) : xs.length = ys.length := by induction h <;> simp_all
theorem Each.get (h : Each E xs ys) : ∀ {i : Nat} {x y : Expr}, xs[i]? = some x → ys[i]? = some y → E x y := by
  induction h with
  | nil => intro i _ _ e; simp at e
  | cons p _ ih =>
    intro i x y e f
    cases i with
    | zero => cases e; cases f; exact p
    | succ i => exact ih e f
theorem Each.mono {F : Expr → Expr → Prop} (h : Each E xs ys) (w : ∀ {x y}, E x y → F x y) : Each F xs ys := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons (w a) ih
theorem Each.refl (r : ∀ x, E x x) : ∀ xs, Each E xs xs
  | [] => .nil
  | _::xs => .cons (r _) (Each.refl r xs)
theorem Each.symm (r : ∀ {x y}, E x y → E y x) (h : Each E xs ys) : Each E ys xs := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons (r a) ih
theorem Each.trans {zs} (r : ∀ {x y z}, E x y → E y z → E x z) (h : Each E xs ys) (k : Each E ys zs) : Each E xs zs := by
  induction h generalizing zs with
  | nil => exact k
  | cons a _ ih => cases k with | cons b k => exact .cons (r a b) (ih k)
/-- A list is changed in one place after the other. -/
theorem Each.along (r : ∀ x, E x x) (t : ∀ {x y z}, E x y → E y z → E x z) (h : Each E xs ys) (F : List Expr → Expr)
    (w : ∀ us {x y} vs, E x y → E (F (us ++ x::vs)) (F (us ++ y::vs))) : E (F xs) (F ys) := by
  suffices ∀ l, E (F (l ++ xs)) (F (l ++ ys)) by simpa using this []
  induction h with
  | nil => exact fun _ => r _
  | @cons x y xs ys a _ ih => exact fun l => t (w l xs a) (by simpa using ih (l ++ [y]))
end

end Yuta.Admission.Many

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

/-! ## Lists that join -/

open Yuta.Admission.Many (Each)

/-- Two argument lists with a common reduct. -/
abbrev Meet := Each Join

theorem Meet.append {xs ys us vs} (h : Meet xs ys) (k : Meet us vs) : Meet (xs ++ us) (ys ++ vs) :=
  Each.append h k
theorem Meet.reverse {xs ys} (h : Meet xs ys) : Meet xs.reverse ys.reverse := Each.reverse h
theorem Meet.take {xs ys} (h : Meet xs ys) (n) : Meet (xs.take n) (ys.take n) := Each.take h n
theorem Meet.drop {xs ys} (h : Meet xs ys) (n) : Meet (xs.drop n) (ys.drop n) := Each.drop h n

theorem Meet.refl (xs) : Meet xs xs := Each.refl Join.refl xs
theorem Meet.symm {xs ys} (h : Meet xs ys) : Meet ys xs := Each.symm Join.symm h
theorem Meet.trans {xs ys zs} (h : Meet xs ys) (k : Meet ys zs) : Meet xs zs :=
  Each.trans Join.trans h k

theorem Meet.ofStars {xs ys} (h : Compute.Stars xs ys) : Meet xs ys := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a.join ih

theorem Pars.meet {xs ys} (h : Pars xs ys) : Meet xs ys :=
  .ofStars ((Compute.Stars.refl ys).prepend h)

theorem starFam {xs t key} (h : Star (.fam key xs) t) : ∃ ys, t = .fam key ys ∧ Meet xs ys := by
  obtain ⟨ys,e,p⟩ := h.famIndices
  exact ⟨ys,e,.ofStars p⟩

theorem Meet.of {k l xs ys} (h : Join (.fam k xs) (.fam l ys)) : k = l ∧ Meet xs ys := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨zs,rfl,p⟩ := starFam a
  obtain ⟨ws,e,q⟩ := starFam b
  cases e
  exact ⟨rfl,p.trans q.symm⟩

/-- Replace arguments one after the other, under any former. -/
theorem Meet.map {xs ys} (h : Meet xs ys) (F : List Expr → Expr)
    (w : ∀ {us vs}, Pars us vs → Par (F us) (F vs)) : Join (F xs) (F ys) := by
  exact h.along Join.refl Join.trans F fun l {_ _} r p =>
    p.map (fun z => F (l ++ z::r)) fun q => w (Pars.at q l r)

theorem Meet.fam {xs ys} (h : Meet xs ys) (key) : Join (.fam key xs) (.fam key ys) := h.map _ fun p => .fam p
theorem Meet.inst {xs ys} (h : Meet xs ys) (t : Expr) : Join (Yuta.Term.subst xs t) (Yuta.Term.subst ys t) :=
  h.map (fun l => Yuta.Term.subst l t) fun p => (Par.same t).inst p
theorem Meet.insts {xs ys} (h : Meet xs ys) (ts : List Expr) :
    Meet (ts.map (Yuta.Term.subst xs)) (ts.map (Yuta.Term.subst ys)) := by
  induction ts with
  | nil => exact .nil
  | cons t _ ih => exact .cons (h.inst t) ih
theorem Meet.apps {xs ys} (h : Meet xs ys) (t : Expr) : Join (apps t xs) (apps t ys) :=
  h.map (Yuta.Term.apps t) fun p => (Par.same t).spine p

/-! ## Members of a family -/

abbrev Rel := Expr → Pred → Prop

/-- What the reading of the field types must satisfy by itself. -/
structure Tame (I : Rel) : Prop where
  join : ∀ {A B P}, I A P → Join A B → I B P
  same : ∀ {A P Q}, I A P → I A Q → P = Q
  candidate : ∀ {A P}, I A P → Candidate P

def Step (n : Nat) (I : Rel) (D : List Expr → Pred) (key : String) (f : Family) (xs : List Expr) : Pred := fun t =>
  SN t ∧ ∀ j ys, Reds t (.intro key j ys) → ∃ row, f.rows[j]? = some row ∧ Meet (ys.take n) (xs.take n) ∧
    Lands key row xs ys ∧ Fields I D (ys.take n).reverse (row.fields.drop n) (ys.drop n)

section
variable {n : Nat} {I : Rel} {key : String} {f : Family}

theorem Step.mono {D E : List Expr → Pred} {xs t} (h : Step n I D key f xs t)
    (w : ∀ ix t, D ix t → E ix t) : Step n I E key f xs t :=
  ⟨h.1,fun j ys r => by obtain ⟨row,a,m,b,c⟩ := h.2 j ys r; exact ⟨row,a,m,b,c.mono w⟩⟩

abbrev Data (n : Nat) (I : Rel) (key : String) (f : Family) :=
  Least (fun D => Step n I D key f) Step.mono

/-- The parameter-free interpretation agrees for every reading of field types. -/
theorem Data.zero : Data 0 I key f = Yuta.Metatheory.Data I key f := by
  have eq : (fun D => Step 0 I D key f) = (fun D => Yuta.Metatheory.Step I D key f) := by
    funext D xs t
    simp [Step, Yuta.Metatheory.Step, show Meet [] [] from .nil]
  funext xs t
  simp only [Data, Yuta.Metatheory.Data, Least, eq]

theorem dataCandidate (xs) : Candidate (Data n I key f xs) :=
  Candidate.data (key := key) ⟨Least.unfold,fun h => .fold h⟩

theorem dataStable {xs ys} (m : Meet xs ys) : Data n I key f xs = Data n I key f ys := by
  have : ∀ {xs ys}, Meet xs ys → ∀ t, Data n I key f xs t → Data n I key f ys t := by
    intro xs ys m t h
    refine .fold ⟨h.unfold.1,fun i zs r => ?_⟩
    obtain ⟨row,a,p,b,c⟩ := h.unfold.2 i zs r
    exact ⟨row,a,p.trans (m.take n),(m.fam key).symm.trans b,c⟩
  funext t; exact propext ⟨this m t,this m.symm t⟩

theorem Args.join (T : Tame I) {seen past bs xs ys} (h : Args I seen bs xs)
    (p : Meet seen past) (q : Pars xs ys) : Args I past bs ys := by
  induction h generalizing past ys with
  | nil => cases q; exact .nil
  | cons a b _ ih =>
    cases q with
    | cons r q => exact .cons (T.join a (p.inst _)) ((T.candidate a).many b r.reds) (ih (.cons r.join p) q)

theorem Args.move (T : Tame I) {seen past bs xs} (h : Args I seen bs xs) (p : Meet seen past) :
    Args I past bs xs := Args.join T h p (.same _)

theorem Fields.join (T : Tame I) {seen past fs xs ys} (h : Fields I (Data n I key f) seen fs xs)
    (p : Meet seen past) (q : Pars xs ys) : Fields I (Data n I key f) past fs ys := by
  induction h generalizing past ys with
  | nil => cases q; exact .nil
  | stored a b _ ih =>
    cases q with
    | cons r q => exact .stored (T.join a (p.inst _)) ((T.candidate a).many b r.reds) (ih (.cons r.join p) q)
  | child a _ ih =>
    cases q with
    | cons r q =>
      refine .child ?_ (ih (.cons r.join p) q)
      rw [← dataStable (p.insts _)]
      exact (dataCandidate _).many a r.reds

theorem Pars.takes {xs ys} (h : Pars xs ys) (n) : Pars (xs.take n) (ys.take n) ∧ Pars (xs.drop n) (ys.drop n) := by
  induction xs generalizing ys n with
  | nil => cases h; simp only [List.take_nil,List.drop_nil]; exact ⟨.nil,.nil⟩
  | cons _ _ ih => cases h with | cons a h => cases n with
    | zero => exact ⟨.nil,.cons a h⟩
    | succ n => exact ⟨.cons a (ih h n).1,(ih h n).2⟩

/-- A constructor whose fields are good belongs to its result type. -/
theorem Data.intro (T : Tame I) {j row xs} (tag : f.rows[j]? = some row)
    (keep : ∀ ys, Meet xs ys → Meet (ys.take n) ((row.result.map (Yuta.Term.subst ys.reverse)).take n))
    (h : Fields I (Data n I key f) (xs.take n).reverse (row.fields.drop n) (xs.drop n)) (s : SN (.intro key j xs)) :
    Data n I key f (row.result.map (Yuta.Term.subst xs.reverse)) (.intro key j xs) := by
  refine .fold ⟨s,fun i ys r => ?_⟩
  have walk : ∀ {t u}, Reds t u → ∀ xs, t = .intro key j xs → ∀ i ys, u = .intro key i ys →
      Fields I (Data n I key f) (xs.take n).reverse (row.fields.drop n) (xs.drop n) → i = j ∧ Meet xs ys ∧
        Fields I (Data n I key f) (ys.take n).reverse (row.fields.drop n) (ys.drop n) := by
    intro t u r
    induction r with
    | refl => intro xs e i ys e' h; subst e; cases e'; exact ⟨rfl,.refl _,h⟩
    | cons r _ ih =>
      intro xs e i ys e' h
      subst e
      have p := r.par
      cases p with
      | intro p =>
        have t := Pars.takes p n
        obtain ⟨a,b,c⟩ := ih _ rfl i ys e' (Fields.join T h (Pars.meet t.1).reverse t.2)
        exact ⟨a,(Pars.meet p).trans b,c⟩
  obtain ⟨rfl,a,b⟩ := walk r _ rfl _ _ rfl h
  have m := a.reverse.insts row.result
  exact ⟨row,tag,(keep ys a).trans (m.symm.take n),m.fam key,b⟩
end

/-! ## When a family type has a meaning -/

def Fine (n : Nat) (I : Rel) (f : Family) (ps xs : List Expr) : Prop :=
  Meet (xs.take n) ps ∧ Args I ps.reverse ((f.indices.drop n).map Binder.index) (xs.drop n)

/-- The index and field types, once the parameters are `ps`. -/
def Frame (n : Nat) (I : Rel) (key : String) (f : Family) (ps : List Expr) : Prop :=
  ps.length = n ∧ TelOK I ps.reverse ((f.indices.drop n).map Binder.index) ∧
  ∀ row ∈ f.rows, RowOK I (Data n I key f) (Fine n I f ps) row.result ps.reverse (row.fields.drop n)

/-- `ps` need not be the parameters that are written: they join with them. -/
def Shape (n : Nat) (I : Rel) (key : String) (f : Family) (xs : List Expr) : Prop :=
  ∃ ps, Frame n I key f ps ∧ Fine n I f ps xs

section
variable {n : Nat} {I J : Rel} {key : String} {f : Family}

theorem Fine.move (T : Tame I) {ps qs xs ys} (h : Fine n I f ps xs) (p : Meet ps qs) (q : Pars xs ys) : Fine n I f qs ys :=
  ⟨((Pars.meet q).symm.take n).trans (h.1.trans p),Args.join T h.2 p.reverse (Pars.takes q n).2⟩

theorem Shape.par (T : Tame I) {xs ys} (h : Shape n I key f xs) (p : Pars xs ys) : Shape n I key f ys :=
  let ⟨ps,F,g⟩ := h
  ⟨ps,F,g.move T (.refl _) p⟩

/-- Seen from joining values, fields have the same members. -/
theorem Fields.moveBy {D : List Expr → Pred} (T : Tame I) (st : ∀ {ix iy x}, Meet ix iy → D ix x → D iy x)
    {seen past fs xs} (h : Fields I D seen fs xs) (p : Meet seen past) : Fields I D past fs xs := by
  induction h generalizing past with
  | nil => exact .nil
  | stored q hx _ ih => exact .stored (T.join q (p.inst _)) hx (ih (.cons (.refl _) p))
  | child hx _ ih => exact .child (st (p.insts _) hx) (ih (.cons (.refl _) p))

/-- Two readings that agree on types give a family the same members. -/
theorem Fields.agree {D E : List Expr → Pred} (U : Tame J)
    (same : ∀ {A P Q}, I A P → J A Q → P = Q) {ps qs res fs seen past xs}
    (h : Fields I D seen fs xs) (m : Meet seen past)
    (r : RowOK I (Data n I key f) (Fine n I f ps) res seen fs)
    (t : RowOK J (Data n J key f) (Fine n J f qs) res past fs)
    (w : ∀ ix x, Meet (ix.take n) ps → D ix x → Data n I key f ix x ∧ Data n J key f ix x ∧ E ix x) :
    Fields J (Data n J key f) past fs xs := by
  induction h generalizing past with
  | nil => exact .nil
  | @stored seen b Q x fs xs q hx _ ih =>
    obtain ⟨⟨Q',q'⟩,t⟩ := t
    have e : Q = Q' := same q (U.join q' (m.inst _).symm)
    subst e
    exact .stored q' hx (ih (.cons (.refl _) m) (r.2 _ _ q hx) (t _ _ q' hx))
  | @child seen c ix x fs xs hx _ ih =>
    obtain ⟨a,b,_⟩ := w _ _ r.1.1 hx
    have b' := b
    rw [dataStable (m.insts ix)] at b'
    exact .child b' (ih (.cons (.refl _) m) (r.2 _ a) (t.2 _ b'))

theorem Data.agree (T : Tame I) (U : Tame J) (same : ∀ {A P Q}, I A P → J A Q → P = Q) {ps qs}
    (h : Frame n I key f ps) (k : Frame n J key f qs) (m : Meet ps qs) {xs t}
    (e : Meet (xs.take n) ps) (d : Data n I key f xs t) : Data n J key f xs t := by
  refine Least.induct (H := fun xs t => Meet (xs.take n) ps → Data n J key f xs t) ?_ d e
  intro xs t s e
  refine .fold ⟨s.1,fun j ys r => ?_⟩
  obtain ⟨row,tag,a,l,fs⟩ := s.2 j ys r
  refine ⟨row,tag,a,l,?_⟩
  have mem := List.mem_of_getElem? tag
  have a := a.trans e
  have fs' : Fields I (fun ix y => Data n I key f ix y ∧ (Meet (ix.take n) ps → Data n J key f ix y)) ps.reverse
      (row.fields.drop n) (ys.drop n) := by
    refine Fields.moveBy T (fun p h => ⟨by rw [← dataStable p]; exact h.1,fun z => ?_⟩) fs a.reverse
    rw [← dataStable p]
    exact h.2 ((p.take n).trans z)
  have out := Fields.agree (E := fun _ _ => True) U same fs' m.reverse (h.2.2 row mem) (k.2.2 row mem)
    fun ix x z d => ⟨d.1,d.2 z,trivial⟩
  exact Fields.join U out (a.trans m).symm.reverse (.same _)
end
end Yuta.Typing
