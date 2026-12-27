import Yuta.Kernel.UK3.Reducible
import Yuta.Kernel.UK3.Inversion

-- The meaning of inductive families, built along the order of declaration.
namespace UK3
open UK2 Expr

-- Argument lists of a telescope whose types are interpreted by I.
inductive Args (I : Expr → Pred → Prop) : List Expr → Ctx → List Expr → Prop where
  | nil : Args I seen [] []
  | cons {seen : List Expr} {b : Binder} {Q : Pred} {x : Expr} {bs : Ctx} {xs : List Expr} :
      I (UK2.subst seen b.ty) Q → Q x → Args I (x::seen) bs xs → Args I seen (b::bs) (x::xs)

-- Constructor fields. D stands for the family being defined.
inductive Fields (I : Expr → Pred → Prop) (D : List Expr → Pred) :
    List Expr → List Field → List Expr → Prop where
  | nil : Fields I D seen [] []
  | stored {seen : List Expr} {b : Binder} {Q : Pred} {x : Expr} {fs : List Field} {xs : List Expr} :
      I (UK2.subst seen b.ty) Q → Q x → Fields I D (x::seen) fs xs →
      Fields I D seen (.stored b::fs) (x::xs)
  | child {seen : List Expr} {m : YutaUsage.Mode} {ix : List Expr} {x : Expr} {fs : List Field}
      {xs : List Expr} : D (ix.map (UK2.subst seen)) x → Fields I D (x::seen) fs xs →
      Fields I D seen (.child m ix::fs) (x::xs)

theorem Fields.mono {I D E seen fs xs} (h : Fields I D seen fs xs) (w : ∀ ix t, D ix t → E ix t) :
    Fields I E seen fs xs := by
  induction h with
  | nil => exact .nil
  | stored a b _ ih => exact .stored a b ih
  | child a _ ih => exact .child (w _ _ a) ih

theorem Fields.length {I D seen fs xs} (h : Fields I D seen fs xs) : xs.length = fs.length := by
  induction h <;> simp_all

def Lands (key : String) (row : Row) (xs ys : List Expr) :=
  Join (.fam key xs) (.fam key (row.result.map (UK2.subst ys.reverse)))

def Step (I : Expr → Pred → Prop) (D : List Expr → Pred) (key : String) (f : Family)
    (xs : List Expr) : Pred := fun t =>
  SN t ∧ ∀ j ys, Reds t (.intro key j ys) → ∃ row, f.rows[j]? = some row ∧
    Lands key row xs ys ∧ Fields I D [] row.fields ys

-- The least family closed under Step.
def Data (I : Expr → Pred → Prop) (key : String) (f : Family) (xs : List Expr) : Pred :=
  fun t => ∀ D : List Expr → Pred, (∀ xs t, Step I D key f xs t → D xs t) → D xs t

section
variable {I : Expr → Pred → Prop} {key : String} {f : Family}

theorem Step.mono {D E : List Expr → Pred} {xs t} (h : Step I D key f xs t)
    (w : ∀ ix t, D ix t → E ix t) : Step I E key f xs t :=
  ⟨h.1,fun j ys r => by obtain ⟨row,a,b,c⟩ := h.2 j ys r; exact ⟨row,a,b,c.mono w⟩⟩

theorem Data.fold {xs t} (h : Step I (Data I key f) key f xs t) : Data I key f xs t :=
  fun D w => w _ _ (h.mono fun _ _ d => d D w)

theorem Data.unfold {xs t} (h : Data I key f xs t) : Step I (Data I key f) key f xs t :=
  h (Step I (Data I key f) key f) fun _ _ s => s.mono fun _ _ => Data.fold

-- Induction where each child also remembers its own membership.
theorem Data.induct {H : List Expr → Pred}
    (w : ∀ xs t, Step I (fun ix y => Data I key f ix y ∧ H ix y) key f xs t → H xs t)
    {xs t} (h : Data I key f xs t) : H xs t :=
  (h (fun ix y => Data I key f ix y ∧ H ix y) fun _ _ s =>
    ⟨.fold (s.mono fun _ _ h => h.1),w _ _ s⟩).2

theorem dataCandidate (I key f xs) : Candidate (Data I key f xs) := by
  refine ⟨fun h => h.unfold.1,fun h r => .fold ⟨h.unfold.1.red r,fun j ys w => h.unfold.2 j ys (.cons r w)⟩,?_⟩
  intro t i h
  refine .fold ⟨.intro _ fun u r => (h u r).unfold.1,fun j ys r => ?_⟩
  cases r with
  | refl => simp [inert] at i
  | cons r w => exact (h _ r).unfold.2 j ys w

theorem dataStable {xs ys} (j : Join (.fam key xs) (.fam key ys)) :
    Data I key f xs = Data I key f ys := by
  have : ∀ {xs ys}, Join (.fam key xs) (.fam key ys) → ∀ t, Data I key f xs t → Data I key f ys t := by
    intro xs ys j t h
    refine .fold ⟨h.unfold.1,fun i zs r => ?_⟩
    obtain ⟨row,a,b,c⟩ := h.unfold.2 i zs r
    exact ⟨row,a,j.symm.trans b,c⟩
  funext t; exact propext ⟨this j t,this j.symm t⟩

structure Tame (I : Expr → Pred → Prop) : Prop where
  par : ∀ {A B P}, I A P → Par A B → I B P
  candidate : ∀ {A P}, I A P → Candidate P

theorem Args.pars (T : Tame I) {seen past bs xs ys} (h : Args I seen bs xs)
    (p : Pars seen past) (q : Pars xs ys) : Args I past bs ys := by
  induction h generalizing past ys with
  | nil => cases q; exact .nil
  | cons a b _ ih =>
    cases q with
    | cons r q => exact .cons (T.par a ((Par.same _).inst p)) ((T.candidate a).many b r.reds) (ih (.cons r p) q)

theorem Pars.mapSubst {seen past} (p : Pars seen past) (ix : List Expr) :
    Pars (ix.map (UK2.subst seen)) (ix.map (UK2.subst past)) := by
  induction ix with
  | nil => exact .nil
  | cons a _ ih => exact .cons ((Par.same a).inst p) ih

theorem Fields.pars (T : Tame I) {seen past fs xs ys} (h : Fields I (Data I key f) seen fs xs)
    (p : Pars seen past) (q : Pars xs ys) : Fields I (Data I key f) past fs ys := by
  induction h generalizing past ys with
  | nil => cases q; exact .nil
  | stored a b _ ih =>
    cases q with
    | cons r q => exact .stored (T.par a ((Par.same _).inst p)) ((T.candidate a).many b r.reds) (ih (.cons r p) q)
  | child a _ ih =>
    cases q with
    | cons r q =>
      refine .child ?_ (ih (.cons r p) q)
      rw [← dataStable (Par.fam (p.mapSubst _)).join]
      exact (dataCandidate _ _ _ _).many a r.reds

-- A constructor whose fields are good belongs to its result type.
theorem Data.intro (T : Tame I) {j row xs} (tag : f.rows[j]? = some row)
    (h : Fields I (Data I key f) [] row.fields xs) (s : SN (.intro key j xs)) :
    Data I key f (row.result.map (UK2.subst xs.reverse)) (.intro key j xs) := by
  refine .fold ⟨s,fun i ys r => ?_⟩
  have walk : ∀ {t u}, Reds t u → ∀ xs, t = .intro key j xs → ∀ i ys, u = .intro key i ys →
      Fields I (Data I key f) [] row.fields xs → i = j ∧ Lands key row (row.result.map (UK2.subst xs.reverse)) ys ∧
        Fields I (Data I key f) [] row.fields ys := by
    intro t u r
    induction r with
    | refl => intro xs e i ys e' h; subst e; cases e'; exact ⟨rfl,.refl _,h⟩
    | cons r _ ih =>
      intro xs e i ys e' h
      subst e
      have p := r.par
      cases p with
      | intro p =>
        obtain ⟨a,b,c⟩ := ih _ rfl i ys e' (h.pars T .nil p)
        exact ⟨a,(Par.fam (p.reverse.mapSubst _)).join.trans b,c⟩
  obtain ⟨rfl,a,b⟩ := walk r _ rfl _ _ rfl h
  exact ⟨row,tag,a,b⟩
end

-- Stored fields and indices live in Type 0 over the older families.
abbrev Small (M : Model) := Interp M (fun _ => SN) (fun _ => False) M.known

def model : List (String × Bool × Family) → Model
  | [] => ⟨fun _ => False,fun _ _ => SN,fun _ _ => False⟩
  | (key,_,f)::fs => {
      known := fun k => k = key ∨ (model fs).known k
      data := fun k xs => if k = key then Data (Small (model fs)) key f xs else (model fs).data k xs
      index := fun k xs => if k = key then Args (Small (model fs)) [] (f.indices.map Binder.index) xs
        else (model fs).index k xs }

theorem smallTame {M : Model} (g : M.Good) : Tame (Small M) :=
  ⟨fun h => h.par g,fun h => h.candidate g fun _ e => e.elim⟩

theorem modelGood (fs) : (model fs).Good := by
  induction fs with
  | nil => exact ⟨fun _ _ => strongCandidate,fun _ => rfl,fun h => h.elim⟩
  | cons z fs ih =>
    obtain ⟨key,b,f⟩ := z
    refine ⟨?_,?_,?_⟩
    · intro k xs
      simp only [model]
      split
      · exact dataCandidate _ _ _ _
      · exact ih.candidate _ _
    · intro k xs ys j
      simp only [model]
      split
      · subst k; exact dataStable j
      · exact ih.stable j
    · intro k xs ys h p
      simp only [model] at h ⊢
      split at h
      · rename_i e; rw [ite_eq_left e]; exact h.pars (smallTame ih) .nil p
      · rename_i e; rw [ite_eq_right e]; exact ih.index h p

-- What the soundness proof needs to know about a declared family.
def TelOK (I : Expr → Pred → Prop) : List Expr → Ctx → Prop
  | _,[] => True
  | seen,b::bs => (∃ Q, I (UK2.subst seen b.ty) Q) ∧
      ∀ Q x, I (UK2.subst seen b.ty) Q → Q x → TelOK I (x::seen) bs

def RowOK (I : Expr → Pred → Prop) (D : List Expr → Pred) (ok : List Expr → Prop)
    (result : List Expr) : List Expr → List Field → Prop
  | seen,[] => ok (result.map (UK2.subst seen))
  | seen,.stored b::fs => (∃ Q, I (UK2.subst seen b.ty) Q) ∧
      ∀ Q x, I (UK2.subst seen b.ty) Q → Q x → RowOK I D ok result (x::seen) fs
  | seen,.child _ ix::fs => ok (ix.map (UK2.subst seen)) ∧
      ∀ x, D (ix.map (UK2.subst seen)) x → RowOK I D ok result (x::seen) fs

structure FamilyOK (M : Model) (key : String) (f : Family) (N : Model) : Prop where
  good : N.Good
  older : ∀ k, N.known k → M.known k ∧ N.data k = M.data k ∧ N.index k = M.index k
  known : M.known key
  data : M.data key = Data (Small N) key f
  index : M.index key = Args (Small N) [] (f.indices.map Binder.index)
  tel : TelOK (Small N) [] (f.indices.map Binder.index)
  rows : ∀ row ∈ f.rows, RowOK (Small N) (M.data key) (M.index key) row.result [] row.fields

def Adequate (d : Env) (M : Model) :=
  ∀ key f, family d key = .ok f → ∃ N, FamilyOK M key f N

section
variable {M N : Model} {key : String} {f : Family}

theorem FamilyOK.lift (h : FamilyOK M key f N) {A P} (s : Small N A P) (n : Nat) :
    Interp M (Level M) (· < n) M.known A P := s.mono (fun _ e => e.elim) h.older

theorem FamilyOK.means (h : FamilyOK M key f N) {A P} (s : Small N A P) : Means M A P :=
  s.mono (fun _ e => e.elim) fun k n => ⟨trivial,(h.older k n).2⟩

theorem Args.lower {I : Expr → Pred → Prop} (good : M.Good) (h : ∀ {A P}, I A P → Means M A P)
    {seen bs xs} (a : Args (Means M) seen bs xs) (t : TelOK I seen bs) : Args I seen bs xs := by
  induction a with
  | nil => exact .nil
  | cons a b _ ih =>
    obtain ⟨⟨Q,q⟩,t⟩ := t
    cases a.unique good (h q)
    exact .cons q b (ih (t _ _ q b))

theorem FamilyOK.args (good : M.Good) (h : FamilyOK M key f N) {seen bs xs}
    (a : Args (Means M) seen bs xs) (t : TelOK (Small N) seen bs) : Args (Small N) seen bs xs :=
  a.lower good h.means t

theorem FamilyOK.fields (good : M.Good) (h : FamilyOK M key f N) {seen fs xs r}
    (a : Args (Means M) seen (fs.map (Field.binding key)) xs)
    (t : RowOK (Small N) (M.data key) (M.index key) r seen fs) :
    Fields (Small N) (M.data key) seen fs xs ∧ M.index key (r.map (UK2.subst (xs.reverse ++ seen))) := by
  induction fs generalizing seen xs with
  | nil => cases a; exact ⟨.nil,t⟩
  | cons x fs ih =>
    cases a with
    | cons a b c =>
      cases x with
      | stored v =>
        obtain ⟨⟨Q,q⟩,t⟩ := t
        cases a.unique good (h.means q)
        obtain ⟨l,m⟩ := ih c (t _ _ q b)
        exact ⟨.stored q b l,by simpa using m⟩
      | child m ix =>
        rename_i Q _ _
        have a' : Means M (.fam key (ix.map (UK2.subst seen))) Q := by
          simpa only [Field.binding,UK2.subst,mapVars] using a
        cases (a'.ofFam good).1
        obtain ⟨l,m⟩ := ih c (t.2 _ b)
        exact ⟨.child b l,by simpa using m⟩
end
end UK3
