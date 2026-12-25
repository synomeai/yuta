import research.M1.Header

namespace M1.Total
open UK2 UK3

-- Only evaluate the continuation after proving its prerequisites.
def both {P Q : Prop} (p : Decidable P) (q : P → Decidable Q) : Decidable (P ∧ Q) := by
  cases p with
  | isFalse bad => exact .isFalse fun h => bad h.1
  | isTrue h =>
    cases q h with
    | isFalse bad => exact .isFalse fun a => bad a.2
    | isTrue b => exact .isTrue ⟨h,b⟩

variable {d : Env} {k : String} {f : Family} {g : Ctx}

def SmallType (d : Env) (g : Ctx) (a : Expr) :=
  Judges d g a (.univ 0) ∧ ∃ u, Allow d g false a u

def smallR (v : Ready d) (w : Formed d g) (a : Expr) : Decidable (SmallType d g a) :=
  both (against v.toBasis w ⟨1,.univ⟩ (infer v.toBasis v.schema w a))
    fun _ => Real.existsR (allowR v g false a)

def IndexOK (d : Env) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::xs => SmallType d g a ∧ IndexOK d (.index a::g) xs

def indexR (v : Ready d) {g : Ctx} (w : Formed d g) : (xs : List Expr) → Decidable (IndexOK d g xs)
  | [] => .isTrue trivial
  | a::xs => both (smallR v w a) fun h => indexR v (.cons w h.1) xs

theorem indexTyped {xs} (h : IndexOK d g xs) : IndexTyped d g xs := by
  induction xs generalizing g with
  | nil => trivial
  | cons _ _ ih => exact ⟨h.1.1,ih h.2⟩

-- Stored fields must justify sharing in the old data registry. Only a
-- direct child of a transparent family gets the recursive permission.
-- State permissions separately so the equivalence with UK3.RowTyped
-- does not assume the temporary signature or the syntactic freshness test
-- for any of the typing premises.
def Permission (d : Env) (k : String) (b : Bool) (g : Ctx) : Field → Prop
  | .stored a => MayShare d g a ∧
      (b = true → a.mode ≠ .index → ∃ n, Normal d g a.ty n ∧ Shareable d.data n)
  | .child m ix => b = true ∨ MayShare d g ⟨m,.fam k ix⟩

def FieldOK (d : Env) (k : String) (b : Bool) (g : Ctx) (a : Field) :=
  (match a with
   | .stored x => avoids k x.ty = true
   | .child _ ix => earlier k ix = true) ∧ Permission d k b g a

def fieldR (v : Ready d) (k : String) (b : Bool) (g : Ctx) :
    (a : Field) → Decidable (FieldOK d k b g a)
  | .stored a => by
    simp only [FieldOK,Permission]
    letI := shareR v g a
    letI : Decidable (∃ n, Normal d g a.ty n ∧ Shareable d.data n) := by
      simpa [MayShare] using shareR v g ⟨.pass .reuse,a.ty⟩
    infer_instance
  | .child m ix => by
    simp only [FieldOK,Permission]
    letI := shareR v g ⟨m,.fam k ix⟩
    infer_instance

def RowOK (d : Env) (k : String) (b : Bool) (result : List Expr) : Ctx → List Field → Prop
  | g,[] => earlier k result = true ∧ SmallType d g (.fam k result)
  | g,a::fs => FieldOK d k b g a ∧ SmallType d g (a.binding k).ty ∧
      RowOK d k b result (a.binding k::g) fs

def rowR (v : Ready d) (k : String) (b : Bool) (result : List Expr) {g : Ctx} (w : Formed d g) :
    (fs : List Field) → Decidable (RowOK d k b result g fs)
  | [] => both inferInstance fun _ => smallR v w (.fam k result)
  | a::fs => both (fieldR v k b g a) fun _ =>
    both (smallR v w (a.binding k).ty) fun h => rowR v k b result (.cons w h.1) fs

theorem indicesBack {xs} (a : SmallType (header d k f) g (.fam k xs)) (h : earlier k xs = true) :
    Inst d g [] (f.indices.map Binder.index) xs := by
  obtain ⟨_,u,args⟩ := declNeeds ⟨_,a.1⟩
  cases (headerLookup d k f).symm.trans u
  exact forgetArgs args h

theorem rowBack {b xs fs} (h : RowOK (header d k f) k b xs g fs) :
    RowTyped d k f xs g fs := by
  induction fs generalizing g with
  | nil => exact indicesBack h.2 h.1
  | cons a fs ih =>
    cases a with
    | stored x => exact ⟨forgetHeader h.2.1.1 h.1.1,ih h.2.2⟩
    | child m ix => exact ⟨indicesBack h.2.1 h.1.1,ih h.2.2⟩

def FamilyOK (d : Env) (k : String) (b : Bool) (f : Family) :=
  d.globals = [] ∧ d.families.lookup k = none ∧ familyScoped k f = true ∧
  IndexOK d [] f.indices ∧ ∀ r ∈ f.rows, RowOK (header d k f) k b r.result [] r.fields

theorem FamilyOK.extend {b} (h : FamilyOK d k b f) (v : Foundation d) :
    Foundation (pushFamily d k b f) :=
  familyStep v h.1 h.2.1 b h.2.2.1 (indexTyped h.2.2.2.1) fun r m => rowBack (h.2.2.2.2 r m)

def allR {α : Type} {P : α → Prop} (test : ∀ a, Decidable (P a)) :
    (xs : List α) → Decidable (∀ a ∈ xs, P a)
  | [] => .isTrue (by simp)
  | a::xs => by
    rw [List.forall_mem_cons]
    exact both (test a) fun _ => allR test xs

def familyR (v : Foundation d) (k : String) (b : Bool) (f : Family) :
    Decidable (FamilyOK d k b f) := by
  unfold FamilyOK
  refine both (by cases d.globals <;> first | exact isTrue rfl | exact isFalse (by simp)) fun no => ?_
  refine both (by cases d.families.lookup k <;> first | exact isTrue rfl | exact isFalse (by simp)) fun fresh => ?_
  refine both inferInstance fun sc => both (indexR v.ready .nil f.indices) fun i => ?_
  have u := headerSafe (f := f) v no fresh sc (indexTyped i)
  exact allR (fun r => rowR u.ready k b r.result .nil r.fields) f.rows

#print axioms FamilyOK.extend
#print axioms familyR
end M1.Total

namespace M1.Total
open UK2 UK3
variable {d : Env} {k : String} {f : Family} {g : Ctx}

def RowPolicy (d : Env) (k : String) (b : Bool) (xs : List Expr) : Ctx → List Field → Prop
  | g,[] => ∃ u, Allow d g false (.fam k xs) u
  | g,a::fs => Permission d k b g a ∧ (∃ u, Allow d g false (a.binding k).ty u) ∧
      RowPolicy d k b xs (a.binding k::g) fs

theorem row_iff (fresh : d.families.lookup k = none) {b xs fs} :
    RowOK (header d k f) k b xs g fs ↔
    RowTyped d k f xs g fs ∧ RowPolicy (header d k f) k b xs g fs := by
  have w : Includes d (header d k f) := headerIncludes fresh
  constructor
  · intro h
    refine ⟨rowBack h,?_⟩
    induction fs generalizing g with
    | nil => exact h.2.2
    | cons a fs ih =>
      exact ⟨h.1.2,h.2.1.2,ih h.2.2⟩
  · rintro ⟨j,p⟩
    induction fs generalizing g with
    | nil => exact ⟨freshArgs fresh j,.fam (headerLookup d k f) (w.args j),p⟩
    | cons a fs ih =>
      cases a with
      | stored a =>
        exact ⟨⟨noForward fresh j.1,p.1⟩,⟨w.judge j.1,p.2.1⟩,ih j.2 p.2.2⟩
      | child m ix =>
        exact ⟨⟨freshArgs fresh j.1,p.1⟩,⟨.fam (headerLookup d k f) (w.args j.1),p.2.1⟩,ih j.2 p.2.2⟩

#print axioms row_iff
end M1.Total
