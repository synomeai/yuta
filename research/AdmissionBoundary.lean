import research.RequirementReceiver
import research.ResourceConservation

namespace Yuta.Decision
open Yuta.Term Yuta.Metatheory

theorem coverage (as ts : List Expr) (ps : List Part) :
    bindInputs as ts = .ok ps ↔ ps.map Part.expected = as ∧ ps.map Part.term = ts := by
  induction as generalizing ts ps with
  | nil => cases ts <;> cases ps <;> simp [bindInputs]
  | cons a as ih =>
    cases ts with
    | nil => cases ps <;> simp [bindInputs]
    | cons t ts =>
      cases ps with
      | nil => simp only [bindInputs,bindOK,pureOK]; simp
      | cons p ps =>
        cases p
        simp only [bindInputs,bindOK,pureOK,List.cons.injEq,Part.mk.injEq,List.map_cons]
        constructor
        · rintro ⟨l,h,⟨rfl,rfl⟩,rfl⟩
          exact ⟨⟨rfl,((ih _ _).mp h).1⟩,rfl,((ih _ _).mp h).2⟩
        · rintro ⟨⟨rfl,h⟩,rfl,k⟩
          exact ⟨ps,(ih _ _).mpr ⟨h,k⟩,⟨rfl,rfl⟩,rfl⟩

variable {n : Nat} {d : Env} {g : Ctx} {p : Part} {ps : List Part} {u v : Uses}

-- The accumulator is the actual demand, not the number of supplied terms.
def Gates (n : Nat) (d : Env) (g : Ctx) : List Part → Uses → Uses → Prop
  | [], a, b => a = b
  | p::ps, a, b =>
    (Request.mk g p.expected).form d true = .ok () ∧
    ∃ info, infer d n true g p.term = .ok info ∧ same info.ty p.expected = .ok () ∧
      Gates n d g ps (plus a info.use) b

theorem measured :
    measureParts n d g true u ps = .ok v ↔ Gates n d g ps u v := by
  induction ps generalizing u with
  | nil => simp [measureParts,Gates]
  | cons p ps ih =>
    simp only [measureParts,Request.measureAt,bindOK,pureOK,Gates]
    constructor
    · rintro ⟨_,⟨⟨⟩,form,i,h,⟨⟩,eq,rfl⟩,rest⟩
      exact ⟨form,i,h,eq,ih.mp rest⟩
    · rintro ⟨form,i,h,eq,rest⟩
      exact ⟨_,⟨(),form,i,h,(),eq,rfl⟩,ih.mpr rest⟩

theorem exactBatch :
    (∃ receipt, batchAt n d g ps true = .ok receipt) ↔
    ps ≠ [] ∧ ∃ total, Gates n d g ps zero total ∧ InBudget (resources d g) total := by
  cases ps with
  | nil => simp [batchAt]; intro _ _ h; contradiction
  | cons p ps =>
    simp only [batchAt,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,bindOK,
      ne_eq,List.cons_ne_nil,not_false_eq_true,true_and]
    constructor
    · rintro ⟨_,w,h,k⟩
      refine ⟨w,measured.mp h,?_⟩
      split at k
      · assumption
      · contradiction
    · rintro ⟨w,h,b⟩
      refine ⟨⟨w,b⟩,w,measured.mpr h,?_⟩
      split
      · rfl
      · rename_i hbad; exact False.elim (hbad b)

-- Per-item declarative facts in the same order, accounting for the exact total.
def Derived (d : Env) (g : Ctx) : List Part → Uses → Uses → Prop
  | [], a, b => a = b
  | p::ps, a, b =>
      Judges d g p.term p.expected ∧ ∃ cost, Spends d g p.term cost ∧
        Derived d g ps (plus a cost) b

theorem derive (h : Gates n d g ps u v) : Derived d g ps u v := by
  induction ps generalizing u with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨_,i,hi,eq,rest⟩ := h
    exact ⟨convert (Yuta.Metatheory.sound d n hi) eq,i.use,counts d n hi,ih rest⟩

theorem boundary {as ts : List Expr} :
    (∃ receipt, verify n d g as ts = .ok receipt) ↔
    ∃ ps, (ps.map Part.expected = as ∧ ps.map Part.term = ts) ∧ ps ≠ [] ∧
      ∃ total, Gates n d g ps zero total ∧ InBudget (resources d g) total := by
  simp only [verify,bindOK,coverage]
  constructor
  · rintro ⟨r,ps,e,h⟩
    exact ⟨ps,e,exactBatch.mp ⟨r,h⟩⟩
  · rintro ⟨ps,e,h⟩
    obtain ⟨r,hr⟩ := exactBatch.mpr h
    exact ⟨r,ps,e,hr⟩

-- Bind the declarative cost to the actual receipt, not just some fitting cost.
theorem accepted {as ts : List Expr} {r : Budgeted (resources d g)}
    (h : verify n d g as ts = .ok r) :
    d.audit true = .ok () ∧
    ∃ ps, ps.map Part.expected = as ∧ ps.map Part.term = ts ∧ ps ≠ [] ∧
      Derived d g ps zero r.val ∧ InBudget (resources d g) r.val := by
  rw [verify,bindOK] at h
  obtain ⟨ps,placed,batch⟩ := h
  obtain ⟨e,t⟩ := (coverage _ _ _).mp placed
  cases ps with
  | nil => contradiction
  | cons p ps =>
    simp only [batchAt,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,bindOK] at batch
    obtain ⟨w,meas,ret⟩ := batch
    split at ret
    · rw [pureOK] at ret
      subst r
      have checks := measured.mp meas
      refine ⟨?_,_,e,t,List.cons_ne_nil _ _,derive checks,by assumption⟩
      have form := checks.1
      simp only [Request.form,bindOK] at form
      exact form.choose_spec.1
    · contradiction

#print axioms boundary
#print axioms accepted
end Yuta.Decision
