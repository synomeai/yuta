import Yuta.Kernel_Header
import Yuta.Kernel_FamilyHeader

open Yuta.Typing (TypesWith Listed Normal TeleFor)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open Real

variable {d : Env} {k : String} {f : Family} {g : Ctx}

def smallR (v : Ready d) (w : Formed d g) (a : Expr) : Decidable (TypeOK d g a (some 0)) := by
  simp only [TypeOK,Option.elim]
  rw [v.toBasis.judgments]
  exact @decidable_of_iff _ _ exists_and_left (existsR (claimR v w ⟨1,.univ⟩ false a))

def indexR (v : Ready d) {g : Ctx} (w : Formed d g) : (xs : List Expr) →
    Decidable (TeleFor (fun g a => TypeOK d g a (some 0)) g (xs.map Binder.index))
  | [] => .isTrue trivial
  | a::xs => both (smallR v w a) fun h => indexR v (.cons (b := .index a) w h.1) xs

def fieldR (v : Ready d) (k : String) (b : Bool) (w : Formed d g) :
    (a : Field) → TypeOf d g (a.binding k).ty → Decidable (FieldOK d k b g a)
  | .stored a,ty => by
    simp only [FieldOK,Permission]
    letI := shareR v w a ty
    letI : Decidable (∃ n, Normal (TypesWith Listed (asSig d)) g a.ty n ∧ Shareable d.data n) := by
      simpa [Yuta.Typing.MayShare,YutaUsage.Grant.reuse] using shareR v w ⟨.reuse,a.ty⟩ ty
    infer_instance
  | .child m ix,ty => by
    simp only [FieldOK,Permission]
    letI := shareR v w ⟨m,.fam k ix⟩ ty
    infer_instance

def RowOK (d : Env) (k : String) (b : Bool) (result : List Expr) : Ctx → List Field → Prop
  | g,[] => earlier k result = true ∧ TypeOK d g (.fam k result) (some 0)
  | g,a::fs => FieldOK d k b g a ∧ TypeOK d g (a.binding k).ty (some 0) ∧
      RowOK d k b result (a.binding k::g) fs

def rowR (v : Ready d) (k : String) (b : Bool) (result : List Expr) {g : Ctx} (w : Formed d g) :
    (fs : List Field) → Decidable (RowOK d k b result g fs)
  | [] => both inferInstance fun _ => smallR v w (.fam k result)
  | a::fs => @decidable_of_iff _ _ and_left_comm <|
    both (smallR v w (a.binding k).ty) fun h => both (fieldR v k b w a ⟨0,h.1⟩) fun _ =>
      rowR v k b result (.cons w h.1) fs

theorem indicesBack {xs A} (a : TypesWith Listed (asSig (header d k f)) g (.fam k xs) A)
    (h : earlier k xs = true) :
    Inst d g [] (f.indices.map Binder.index) xs := by
  obtain ⟨_,u,args,_⟩ := a.shape
  cases (headerLookup d k f).symm.trans u
  exact forgetArgs args h

theorem rowBack {b xs fs} (h : RowOK (header d k f) k b xs g fs) :
    RowTyped d k f xs g fs := by
  induction fs generalizing g with
  | nil => exact indicesBack h.2.1 h.1
  | cons a fs ih =>
    cases a with
    | stored x => exact ⟨forgetHeader h.2.1.1 h.1.1,ih h.2.2⟩
    | child m ix => exact ⟨indicesBack h.2.1.1 h.1.1,ih h.2.2⟩

def FamilyOK (d : Env) (k : String) (b : Bool) (f : Family) :=
  d.globals = [] ∧ d.families.lookup k = none ∧ familyScoped k f = true ∧
  TeleFor (fun g a => TypeOK d g a (some 0)) [] (f.indices.map Binder.index) ∧
  ∀ r ∈ f.rows, RowOK (header d k f) k b r.result [] r.fields

theorem FamilyOK.extend {b} (h : FamilyOK d k b f) (v : Foundation d) :
    Foundation (pushFamily d k b f) :=
  familyStep v h.1 h.2.1 b h.2.2.1 (h.2.2.2.1.mono fun t => t.1) fun r m => rowBack (h.2.2.2.2 r m)

def familyR (v : Foundation d) (k : String) (b : Bool) (f : Family) :
    Decidable (FamilyOK d k b f) := by
  unfold FamilyOK
  refine both (by cases d.globals <;> first | exact isTrue rfl | exact isFalse (by simp)) fun no => ?_
  refine both (by cases d.families.lookup k <;> first | exact isTrue rfl | exact isFalse (by simp)) fun fresh => ?_
  refine both inferInstance fun sc => both (indexR v.ready .nil f.indices) fun i => ?_
  have u := headerSafe (f := f) v no fresh sc (i.mono fun t => t.1)
  exact allR (fun r => rowR u.ready k b r.result .nil r.fields) f.rows

#print axioms FamilyOK.extend
#print axioms familyR
end Yuta.Decision.Total

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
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
    | nil => exact ⟨freshArgs fresh j,.fam (Yuta.Typing.Ordered.found (headerLookup d k f)) (w.args j),p⟩
    | cons a fs ih =>
      cases a with
      | stored a =>
        exact ⟨⟨noForward fresh j.1,p.1⟩,⟨w.judge j.1,p.2.1⟩,ih j.2 p.2.2⟩
      | child m ix =>
        exact ⟨⟨freshArgs fresh j.1,p.1⟩,⟨.fam (Yuta.Typing.Ordered.found (headerLookup d k f)) (w.args j.1),p.2.1⟩,ih j.2 p.2.2⟩

#print axioms row_iff
end Yuta.Decision.Total
