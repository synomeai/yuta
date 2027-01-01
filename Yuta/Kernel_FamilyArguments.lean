import Yuta.Kernel_LeastClosure
import Yuta.Kernel_Reducible
import Yuta.Kernel_Inversion

-- The meaning of inductive families, built along the order of declaration.
namespace Yuta.Metatheory
open Yuta.Term Expr

/- A telescope only needs substitution into a type and extension by one value. -/
namespace Telescope
variable {X E : Type} (image : E → Expr → X) (bind : E → X → E)

-- Argument lists of a telescope whose types are interpreted by I.
inductive Args (I : ReadingOf X) : E → Ctx → List X → Prop where
  | nil : Args I seen [] []
  | cons {seen : E} {b : Binder} {Q : X → Prop} {x : X} {bs : Ctx} {xs : List X} :
      I (image seen b.ty) Q → Q x → Args I (bind seen x) bs xs → Args I seen (b::bs) (x::xs)

-- Constructor fields. D stands for the family being defined.
inductive Fields (I : ReadingOf X) (D : List X → X → Prop) :
    E → List Field → List X → Prop where
  | nil : Fields I D seen [] []
  | stored {seen : E} {b : Binder} {Q : X → Prop} {x : X} {fs : List Field} {xs : List X} :
      I (image seen b.ty) Q → Q x → Fields I D (bind seen x) fs xs →
      Fields I D seen (.stored b::fs) (x::xs)
  | child {seen : E} {m : YutaUsage.Grant} {ix : List Expr} {x : X} {fs : List Field}
      {xs : List X} : D (ix.map (image seen)) x → Fields I D (bind seen x) fs xs →
      Fields I D seen (.child m ix::fs) (x::xs)

variable {image bind}

theorem Fields.mono {I D D' seen fs xs} (h : Fields image bind I D seen fs xs) (w : ∀ ix t, D ix t → D' ix t) :
    Fields image bind I D' seen fs xs := by
  induction h with
  | nil => exact .nil
  | stored a b _ ih => exact .stored a b ih
  | child a _ ih => exact .child (w _ _ a) ih

theorem Fields.length {I D seen fs xs} (h : Fields image bind I D seen fs xs) : xs.length = fs.length := by
  induction h <;> simp_all

theorem Args.length {I seen bs xs} (h : Args image bind I seen bs xs) : xs.length = bs.length := by
  induction h <;> simp_all

theorem Args.map {I J : ReadingOf X} {seen bs xs} (h : Args image bind I seen bs xs)
    (w : ∀ A P, I A P → J A P) : Args image bind J seen bs xs := by
  induction h with
  | nil => exact .nil
  | cons a b _ ih => exact .cons (w _ _ a) b ih

variable (image bind)

-- What the soundness proof needs to know about a declared family.
def TelOK (I : ReadingOf X) : E → Ctx → Prop
  | _,[] => True
  | seen,b::bs => (∃ Q, I (image seen b.ty) Q) ∧
      ∀ Q x, I (image seen b.ty) Q → Q x → TelOK I (bind seen x) bs

def RowOK (I : ReadingOf X) (D : List X → X → Prop) (ok : List X → Prop)
    (result : List Expr) : E → List Field → Prop
  | seen,[] => ok (result.map (image seen))
  | seen,.stored b::fs => (∃ Q, I (image seen b.ty) Q) ∧
      ∀ Q x, I (image seen b.ty) Q → Q x → RowOK I D ok result (bind seen x) fs
  | seen,.child _ ix::fs => ok (ix.map (image seen)) ∧
      ∀ x, D (ix.map (image seen)) x → RowOK I D ok result (bind seen x) fs

variable {image bind}

theorem Args.lower {I J : ReadingOf X}
    {seen bs xs} (a : Args image bind I seen bs xs) (t : TelOK image bind J seen bs) (same : ∀ {A P Q}, I A P → J A Q → P = Q) :
    Args image bind J seen bs xs := by
  induction a with
  | nil => exact .nil
  | cons a b _ ih =>
    obtain ⟨⟨Q,q⟩,t⟩ := t
    cases same a q
    exact .cons q b (ih (t _ _ q b))

end Telescope

abbrev Args := Telescope.Args Yuta.Term.subst (fun seen x => x :: seen)
abbrev Fields := Telescope.Fields Yuta.Term.subst (fun seen x => x :: seen)
abbrev TelOK := Telescope.TelOK Yuta.Term.subst (fun seen x => x :: seen)
abbrev RowOK := Telescope.RowOK Yuta.Term.subst (fun seen x => x :: seen)

section
variable {X T : Type} (F : (X → T → Prop) → X → T → Prop)
abbrev MonotoneRule := ∀ {D E : X → T → Prop} {xs t}, F D xs t →
  (∀ ix y, D ix y → E ix y) → F E xs t

/-- Regard the index and its term as a single fact. -/
private def onPairs (p : X × T → Prop) (z : X × T) := F (fun x t => p (x,t)) z.1 z.2

private theorem onPairs_mono (m : MonotoneRule F) : Yuta.Closure.Mono (onPairs F) :=
  fun {_ _} inc _ h => m h (fun x t => inc (x,t))

/-- Intersection of all closed relations, even for a nonmonotone rule. -/
def Least (xs : X) (t : T) : Prop :=
  Yuta.Closure.Least (onPairs F) (xs,t)

variable {F} {xs : X} {t : T}

/-- A closed predicate on pairs is equivalently a closed binary relation. -/
theorem Least.iff_closed : Least F xs t ↔
    ∀ D : X → T → Prop, (∀ ix y, F D ix y → D ix y) → D xs t := by
  constructor
  · intro h D c
    exact h (fun z => D z.1 z.2) (fun {z} => c z.1 z.2)
  · intro h p c
    exact h (fun x y => p (x,y)) (fun x y hy => c (x := (x,y)) hy)

theorem Least.fold (m : MonotoneRule F) (h : F (Least F) xs t) : Least F xs t :=
  Yuta.Closure.close _ (onPairs_mono F m) (x := (xs,t)) h

theorem Least.unfold (h : Least F xs t) (m : MonotoneRule F) : F (Least F) xs t :=
  Yuta.Closure.expand _ (onPairs_mono F m) (x := (xs,t)) h

/-- Each recursive child retains its membership alongside the induction hypothesis. -/
theorem Least.induct (h : Least F xs t) (m : MonotoneRule F) {H : X → T → Prop}
    (w : ∀ ix y, F (fun i x => Least F i x ∧ H i x) ix y → H ix y) : H xs t :=
  Yuta.Closure.induction _ (onPairs_mono F m) (fun z => H z.1 z.2)
    (fun z => w z.1 z.2) (xs,t) h
end

end Yuta.Metatheory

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

end Yuta.Typing

namespace Yuta.Metatheory
open Yuta.Term Expr

/-- Any invariant of parallel field steps survives an entire constructor
reduction. The tag is fixed and the original and final fields join. -/
theorem Reds.introInvariant {key : String} {j i : Nat} {xs ys : List Expr}
    (r : Reds (.intro key j xs) (.intro key i ys)) (P : List Expr → Prop)
    (base : P xs) (step : ∀ {as bs}, P as → Pars as bs → P bs) :
    i = j ∧ Yuta.Typing.Meet xs ys ∧ P ys := by
  generalize e : Expr.intro key j xs = x at r
  generalize f : Expr.intro key i ys = y at r
  induction r generalizing xs with
  | refl => cases e.trans f.symm; exact ⟨rfl,.refl _,base⟩
  | cons r _ ih =>
    subst e
    cases r.par with
    | intro p =>
      obtain ⟨eq,m,h⟩ := ih (step base p) rfl f
      exact ⟨eq,(Yuta.Typing.Pars.meet p).trans m,h⟩

def Lands (key : String) (row : Row) (xs ys : List Expr) :=
  Join (.fam key xs) (.fam key (row.result.map (Yuta.Term.subst ys.reverse)))

def Step (I : Expr → Pred → Prop) (D : List Expr → Pred) (key : String) (f : Family)
    (xs : List Expr) : Pred := fun t =>
  SN t ∧ ∀ j ys, Reds t (.intro key j ys) → ∃ row, f.rows[j]? = some row ∧
    Lands key row xs ys ∧ Fields I D [] row.fields ys

section
variable {I : Expr → Pred → Prop} {key : String} {f : Family}

theorem Step.mono {D E : List Expr → Pred} {xs t} (h : Step I D key f xs t)
    (w : ∀ ix t, D ix t → E ix t) : Step I E key f xs t :=
  ⟨h.1,fun j ys r => by obtain ⟨row,a,b,c⟩ := h.2 j ys r; exact ⟨row,a,b,c.mono w⟩⟩

abbrev Data (I : Expr → Pred → Prop) (key : String) (f : Family) :=
  Least (fun D => Step I D key f)

theorem dataCandidate (I key f xs) : Candidate (Data I key f xs) :=
  Candidate.data (key := key) ⟨fun h => h.unfold Step.mono,fun h => .fold Step.mono h⟩

theorem dataStable {xs ys} (j : Join (.fam key xs) (.fam key ys)) :
    Data I key f xs = Data I key f ys := by
  have : ∀ {xs ys}, Join (.fam key xs) (.fam key ys) → ∀ t, Data I key f xs t → Data I key f ys t := by
    intro xs ys j t h
    refine .fold Step.mono ⟨(h.unfold Step.mono).1,fun i zs r => ?_⟩
    obtain ⟨row,a,b,c⟩ := (h.unfold Step.mono).2 i zs r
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
    Pars (ix.map (Yuta.Term.subst seen)) (ix.map (Yuta.Term.subst past)) := by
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
    Data I key f (row.result.map (Yuta.Term.subst xs.reverse)) (.intro key j xs) := by
  refine .fold Step.mono ⟨s,fun i ys r => ?_⟩
  obtain ⟨rfl,a,b⟩ := r.introInvariant (Fields I (Data I key f) [] row.fields) h
    (fun u p => u.pars T .nil p)
  exact ⟨row,tag,(a.reverse.insts row.result).fam key,b⟩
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
    {seen bs xs} (a : Args (Means M) seen bs xs) (t : TelOK I seen bs) : Args I seen bs xs :=
  Telescope.Args.lower a t (fun p q => Interp.unique good p (h q))

theorem FamilyOK.args (good : M.Good) (h : FamilyOK M key f N) {seen bs xs}
    (a : Args (Means M) seen bs xs) (t : TelOK (Small N) seen bs) : Args (Small N) seen bs xs :=
  a.lower good h.means t

theorem FamilyOK.fields (good : M.Good) (h : FamilyOK M key f N) {seen fs xs r}
    (a : Args (Means M) seen (fs.map (Field.binding key)) xs)
    (t : RowOK (Small N) (M.data key) (M.index key) r seen fs) :
    Fields (Small N) (M.data key) seen fs xs ∧ M.index key (r.map (Yuta.Term.subst (xs.reverse ++ seen))) := by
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
        have a' : Means M (.fam key (ix.map (Yuta.Term.subst seen))) Q := by
          simpa only [Field.binding,Yuta.Term.subst,mapVars] using a
        cases (a'.ofFam good).1
        obtain ⟨l,m⟩ := ih c (t.2 _ b)
        exact ⟨.child b l,by simpa using m⟩
end
end Yuta.Metatheory
