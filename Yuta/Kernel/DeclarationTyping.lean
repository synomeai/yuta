import Yuta.Kernel.Typing
import Yuta.Kernel.Interpretation
import Yuta.Kernel.Signature

/-! Columns of declarations over the typing rules in `Typing.lean`. A
visible body unfolds before these rules are used. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

theorem dropOne (x t : Expr) : Yuta.Term.subst [x] (lift 1 t) = t := by
  have := dropPrefix [x] [] t
  simpa using this

theorem idle_iff {n t} : idle n t = true ↔ Idle n t := by
  induction n generalizing t with
  | zero => simp [idle]; exact .zero
  | succ n ih =>
    constructor
    · intro h
      cases t <;> simp only [idle,Bool.and_eq_true,beq_iff_eq] at h <;> try contradiction
      rw [← h.1]; exact .succ (ih.mp h.2)
    · intro h
      cases h with
      | succ h => simp only [idle,dropOne,beq_self_eq_true,Bool.true_and]; exact ih.mpr h

/-- Index types, after the parameters. -/
def IndexTypes (d : Sig) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => Types d g a (.univ 0) ∧ IndexTypes d (.index a::g) as
def ParamTypes (d : Sig) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => (∃ l, Types d g a (.univ l)) ∧ ParamTypes d (.index a::g) as
/-- In the types of later fields a child is an element of an unknown type. -/
def RowTypes (d : Sig) (all : List Expr) (result : List Expr) : Ctx → List Field → Prop
  | g,[] => Insts d g [] (all.map Binder.index) result
  | g,.stored b::fs => Types d g b.ty (.univ 0) ∧ RowTypes d all result (b::g) fs
  | g,.child m ix::fs => Insts d g [] (all.map Binder.index) ix ∧ RowTypes d all result (⟨m,.fam self ix⟩::g) fs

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

theorem scopeOK {n key ps row bits m s} (h : branchScope n key ps row bits m = .ok s) :
    bits.take n = List.replicate n false ∧ bits.length = row.fields.length ∧
      Yuta.Term.grow key m {originals := ps.reverse} (row.fields.drop n) (bits.drop n) = .ok s := by
  unfold branchScope at h
  by_cases g : (bits.take n == List.replicate n false && bits.length == row.fields.length) = true
  · simp only [Bool.and_eq_true,beq_iff_eq] at g
    simp [g.1,g.2,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
    exact ⟨g.1,g.2,h⟩
  · simp only [Bool.not_eq_true] at g
    simp [g,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h

theorem scopeOf {n key ps row bits m s} (a : bits.take n = List.replicate n false) (b : bits.length = row.fields.length)
    (c : Yuta.Term.grow key m {originals := ps.reverse} (row.fields.drop n) (bits.drop n) = .ok s) :
    branchScope n key ps row bits m = .ok s := by
  unfold branchScope
  simp [a,b,Bind.bind,Except.bind,Pure.pure,Except.pure,c]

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
  have start : Related False s {originals := ps.reverse} {originals := (ps.map (run s)).reverse} :=
    ⟨rfl,by simp [raises,List.map_reverse],False.elim,rfl⟩
  have sd := scopedDrop n 0 fields (by simpa using le)
  obtain ⟨b,grow,rel,l⟩ := start.grow z (by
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
  have all := Yuta.Metatheory.motiveFixed (fixedRun h.1.1)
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
