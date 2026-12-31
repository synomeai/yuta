import Yuta.Kernel.Declarations
import Yuta.Kernel.FundamentalLemma

/-! The meaning of types when families have parameters. In `UK3` the meaning
of a family is built from the families declared before it. `List A` cannot be
read that way, since `A` may be newer than `List`. Here a family type has a
meaning when the types of its fields have one, found by the same relation, so
the order of declaration plays no part. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

theorem Meet.fam {xs ys} (h : Meet xs ys) (key) : Join (.fam key xs) (.fam key ys) := Join.ofArgs h _ fun p => .fam p
theorem Meet.inst {xs ys} (h : Meet xs ys) (t : Expr) : Join (Yuta.Term.subst xs t) (Yuta.Term.subst ys t) :=
  Join.ofArgs h (fun l => Yuta.Term.subst l t) fun p => (Par.same t).inst p
theorem Meet.insts {xs ys} (h : Meet xs ys) (ts : List Expr) :
    Meet (ts.map (Yuta.Term.subst xs)) (ts.map (Yuta.Term.subst ys)) := by
  induction ts with
  | nil => exact .nil
  | cons t _ ih => exact .cons (h.inst t) ih
/-! ## Members of a family -/

def Step (n : Nat) (I : ReadingOf Expr) (D : List Expr → Pred) (key : String) (f : Family) (xs : List Expr) : Pred := fun t =>
  SN t ∧ ∀ j ys, Reds t (.intro key j ys) → ∃ row, f.rows[j]? = some row ∧ Meet (ys.take n) (xs.take n) ∧
    Lands key row xs ys ∧ Fields I D (ys.take n).reverse (row.fields.drop n) (ys.drop n)

section
variable {n : Nat} {I : ReadingOf Expr} {key : String} {f : Family}

theorem Step.mono {D E : List Expr → Pred} {xs t} (h : Step n I D key f xs t)
    (w : ∀ ix t, D ix t → E ix t) : Step n I E key f xs t :=
  ⟨h.1,fun j ys r => by obtain ⟨row,a,m,b,c⟩ := h.2 j ys r; exact ⟨row,a,m,b,c.mono w⟩⟩

abbrev Data (n : Nat) (I : ReadingOf Expr) (key : String) (f : Family) :=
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
        obtain ⟨a,b,c⟩ := ih _ rfl i ys e' (Fields.join T h (Pars.meet (p.take n)).reverse (p.drop n))
        exact ⟨a,(Pars.meet p).trans b,c⟩
  obtain ⟨rfl,a,b⟩ := walk r _ rfl _ _ rfl h
  have m := a.reverse.insts row.result
  exact ⟨row,tag,(keep ys a).trans (m.symm.take n),m.fam key,b⟩
end

/-! ## When a family type has a meaning -/

def Fine (n : Nat) (I : ReadingOf Expr) (f : Family) (ps xs : List Expr) : Prop :=
  Meet (xs.take n) ps ∧ Args I ps.reverse ((f.indices.drop n).map Binder.index) (xs.drop n)

/-- The index and field types, once the parameters are `ps`. -/
def Frame (n : Nat) (I : ReadingOf Expr) (key : String) (f : Family) (ps : List Expr) : Prop :=
  ps.length = n ∧ TelOK I ps.reverse ((f.indices.drop n).map Binder.index) ∧
  ∀ row ∈ f.rows, RowOK I (Data n I key f) (Fine n I f ps) row.result ps.reverse (row.fields.drop n)

/-- `ps` need not be the parameters that are written: they join with them. -/
def Shape (n : Nat) (I : ReadingOf Expr) (key : String) (f : Family) (xs : List Expr) : Prop :=
  ∃ ps, Frame n I key f ps ∧ Fine n I f ps xs

section
variable {n : Nat} {I J : ReadingOf Expr} {key : String} {f : Family}

theorem Fine.move (T : Tame I) {ps qs xs ys} (h : Fine n I f ps xs) (p : Meet ps qs) (q : Pars xs ys) : Fine n I f qs ys :=
  ⟨((Pars.meet q).symm.take n).trans (h.1.trans p),Args.join T h.2 p.reverse (q.drop n)⟩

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
