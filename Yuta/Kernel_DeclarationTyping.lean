import Yuta.Kernel_Typing
import Yuta.Kernel_Interpretation
import Yuta.Kernel_Signature

/-! Columns of declarations over the typing rules in `Typing.lean`. A
visible body unfolds before these rules are used. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

/-- Index types, after the parameters. -/
abbrev IndexTypes (d : Sig) := IndexTypesFor (Types d)

/-- Each binder is a type in the context extended by the preceding binders. -/
abbrev TeleWith (R : Resolution) (d : Sig) := TeleFor (fun g => HasSort (TypesWith R d g))
abbrev Tele := TeleWith Selected

theorem SmallTele.sorts {R d g bs} (i : SmallTele (TypesWith R d) g bs) : TeleWith R d g bs :=
  i.mono fun h => ⟨0,h⟩

abbrev ParamTypes (d : Sig) (g : Ctx) (as : List Expr) := Tele d g (as.map Binder.index)

/-- In the types of later fields a child is an element of an unknown type. -/
abbrev RowTypes (d : Sig) := RowTypesWith Selected d self

/-- A column: each declaration may mention every older one. -/
inductive Declared : Sig → Prop where
  | nil : Declared {}
  | data : Declared d → Fresh d f.name → uniform f.params f.shape = true →
      familyScoped f.name f.shape = true → ParamTypes d [] (f.shape.indices.take f.params) →
      IndexTypes d (context f.params f.shape) (f.shape.indices.drop f.params) →
      (∀ row ∈ f.shape.rows, RowTypes d f.shape.indices row.result (context f.params f.shape) (row.fields.drop f.params)) →
      Declared (d.data f)
  | const : Declared d → Fresh d c.name → fixedAt 0 c.binding.ty = true → Types d [] c.binding.ty (.univ l) →
      Declared (d.const c)

/-! ## Substitution does not disturb declarations -/

theorem scopedDrop {bs : Ctx} (n k : Nat) (h : scopedTel k bs = true) (le : n ≤ bs.length) :
    scopedTel (k+n) (bs.drop n) = true := by
  induction n generalizing bs k with
  | zero => exact h
  | succ n ih => cases bs with
    | nil => simp at le
    | cons b bs =>
      simp only [scopedTel,Bool.and_eq_true] at h
      have := ih (k+1) h.2 (by simpa using le)
      rwa [show k+1+n = k+(n+1) by omega] at this

theorem scopeRun {n key ps row bits m sc} (fields : scopedTel 0 (row.fields.map (Field.binding key)) = true)
    (closed : rowClosed row = true) (len : ps.length = n) (le : n ≤ row.fields.length)
    (h : branchScope n key ps row bits m = .ok sc) (s : Sub) (j : Nat) :
    ∃ sc', branchScope n key (ps.map (run s)) row bits (run s m) = .ok sc' ∧
      run s (sc.expected key j row m) = sc'.expected key j row (run s m) := by
  obtain ⟨x,y,z⟩ := scopeOK h
  have start : Related s {originals := ps.reverse} {originals := (ps.map (run s)).reverse} :=
    ⟨by simp [raises,List.map_reverse],rfl⟩
  have sd := scopedDrop n 0 fields (by simpa using le)
  have l := (growSizes z).2.2
  obtain ⟨b,grow,rel⟩ := start.grow z (by
    rw [← List.map_drop] at sd
    simpa [len] using sd)
  refine ⟨b,scopeOf x y grow,rel.expected closed ?_ key j m⟩
  simp at l; omega

def types (s : Sub) : List Expr → List Expr
  | [] => []
  | a::as => run s a :: types (up s) as

theorem telIndex (s : Sub) (as : List Expr) : tel s (as.map Binder.index) = (types s as).map Binder.index := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,tel,types,ih]; rfl

theorem indexInj {as bs : List Expr} (h : as.map Binder.index = bs.map Binder.index) : as = bs := by
  have := congrArg (List.map Binder.ty) h
  simpa [Function.comp_def,Binder.index] using this

theorem typesTake (s : Sub) (n : Nat) (as : List Expr) : types s (as.take n) = (types s as).take n := by
  induction as generalizing s n with
  | nil => simp [types]
  | cons a as ih => cases n <;> simp [types,ih]

theorem typesLength (s : Sub) (as : List Expr) : (types s as).length = as.length := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => simp [types,ih]

theorem runGiven (s : Sub) (k) (seen Ps ps : List Expr) (t : Expr) :
    run s (given k seen Ps ps t) = given k (seen.map (run s)) (types (raises s seen.length) Ps) (ps.map (run s)) (run s t) := by
  induction Ps generalizing seen ps with
  | nil => simp [given,types]
  | cons P Ps ih =>
    cases ps with
    | nil => simp [given,types]
    | cons p ps =>
      simp only [given,types,List.map_cons,runPi,runSub,show ∀ t, run (up s) (lift 1 t) = lift 1 (run s t) from runLift s 1,ih]
      rfl

theorem Idle.run {n t} (h : Idle n t) (s : Sub) : Idle n (run s t) := by
  induction h with
  | zero => exact .zero
  | succ _ ih => rw [runLam,show ∀ t, Yuta.Metatheory.run (up s) (lift 1 t) = lift 1 (Yuta.Metatheory.run s t) from runLift s 1]; exact .succ ih

/-! ## What scoping gives -/

theorem peel {as : List Expr} {t : Expr} (k : Nat)
    (h : ∀ s, run (raises s k) (as.foldr (Expr.pi .many .index) t) = as.foldr (Expr.pi .many .index) t) :
    ∀ s, run (raises s (as.length+k)) t = t := by
  induction as generalizing k with
  | nil => simpa using h
  | cons a as ih =>
    intro s
    have := ih (k+1) (fun s => by
      have := h s
      rw [List.foldr_cons,runPi] at this
      exact (Expr.pi.inj this).2.2.2) s
    rwa [show as.length+(k+1) = (a::as).length+k by simp; omega] at this

theorem motiveFixed {key : String} {f : Decl} (h : familyScoped key f.shape = true) (le : f.params ≤ f.shape.indices.length)
    (s : Sub) (l : Nat) : run (raises s f.params) (motiveTy key f l) = motiveTy key f l := by
  simp only [familyScoped,Bool.and_eq_true] at h
  have all := Yuta.Metatheory.motiveFixed (f := f.shape) h.1 key
  have := peel (as := f.shape.indices.take f.params) (t := motiveTy key f l) 0 (fun s => by
    have e : (f.shape.indices.take f.params).foldr (Expr.pi .many .index) (motiveTy key f l) = Yuta.Term.motiveTy key f.shape l := by
      unfold motiveTy Yuta.Term.motiveTy
      rw [← List.foldr_append,List.take_append_drop]
    rw [e]; exact all _ _) s
  simpa [Nat.min_eq_left le] using this

theorem uniformLength {n : Nat} {f : Family} (h : uniform n f = true) : n ≤ f.indices.length := by
  simp only [uniform,Bool.and_eq_true,decide_eq_true_eq] at h; exact h.1

structure Kept (n : Nat) (f : Family) (row : Row) : Prop where
  fields : row.fields.take n = (f.indices.take n).map fun a => .stored (.index a)
  children : uniformFields n 0 (row.fields.drop n) = true
  result : row.result.take n = paramVars n (row.fields.length-n)

theorem isParamsOK : ∀ {as fs}, isParams as fs = true → fs = as.map fun a => .stored (.index a)
  | [],[],_ => rfl
  | a::as,.stored b::fs,h => by
    simp only [isParams,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨m,t⟩ := b
    obtain ⟨⟨rfl,rfl⟩,h⟩ := h
    rw [isParamsOK h]; rfl
  | [],_::_,h | _::_,[],h | _::_,.child _ _::_,h => by simp [isParams] at h

theorem uniformRow {n : Nat} {f : Family} (h : uniform n f = true) {row} (m : row ∈ f.rows) : Kept n f row := by
  simp only [uniform,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  have := h.2 row m
  exact ⟨isParamsOK this.1.1,this.1.2,this.2⟩

theorem Kept.length {n f row} (h : Kept n f row) (le : n ≤ (Family.indices f).length) : n ≤ row.fields.length := by
  have := congrArg List.length h.fields
  simp at this; omega

/-- Reading the parameters back from the values of all fields. -/
theorem paramValues {n : Nat} {xs : List Expr} (le : n ≤ xs.length) :
    (paramVars n (xs.length-n)).map (Yuta.Term.subst xs.reverse) = xs.take n := by
  apply List.ext_getElem?
  intro i
  by_cases l : i < n
  · simp only [paramVars,List.map_map,List.getElem?_map]
    rw [List.getElem?_reverse (by simpa using l),List.length_range,List.getElem?_range (by omega)]
    simp only [Option.map_some,Function.comp_apply,← runPlug,runVar,plug]
    rw [List.getElem?_reverse (by omega),show xs.length - 1 - (n - 1 - i + (xs.length - n)) = i by omega,
      List.getElem?_eq_getElem (by omega),List.getElem?_take_of_lt l,List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by simp [paramVars]; omega),List.getElem?_eq_none (by simp; omega)]
end Yuta.Typing
