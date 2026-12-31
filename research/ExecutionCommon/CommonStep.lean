import FusedConserve

namespace CommonStep
namespace Machine
open Yuta.Memory Yuta.Memory.Model Arena Arena.Pop
variable {S : Type}

-- The machine names are projections of the storage-parametric evaluator.
abbrev step {S : Type} := @Arena.dispatch S
abbrev advance := Pop.advanceWith
abbrev loop := Pop.loopWith
abbrev run := Pop.evaluateWith

theorem step_eq (st : Storage S) (bs : Blocks) (f : Arena.Frame S) :
    step st bs f = Arena.dispatch st bs f := rfl

abbrev execute := Fused.execute
end Machine

open UK3 Arena
theorem success {d x a n s v} (hit : Machine.execute d x a n = some (s,v)) :
    Conserve.Scoped s v ∧ ∃ o w nf, Fused.compile d x a = some o ∧
      Live.ResultOf d.fams.sig o.program s v w ∧
      Star (Generate.Entry d x) w ∧ Star w nf ∧
      (∃ k, ∀ m ≥ k, Kernel.compute m (Generate.Entry d x) = .ok nf) := by
  simp only [Kernel.compute_eq]
  exact Fused.success hit

theorem terminates (d : Surface.Kernel) (x a : UK2.Expr) :
    (∃ s v n, ∀ m ≥ n, Machine.execute d x a m = some (s,v)) ↔
      OneContext.Whole d.module.items ∧ d.accepts x a = true := by
  exact Fused.terminates d x a
#print axioms Kernel.compute_eq
#print axioms Machine.step_eq
#print axioms success
#print axioms terminates

open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model

-- Projecting even further to the final program cannot restore erased types.
theorem noRecovery (D : Fams) :
    ¬ ∃ f : Program → Expr → Uses → Expr, ∀ t a u r nf,
      Param.Types D.sig [] t a → Shown D [] t →
      Param.Spends (Param.flat D.sig) [] t u → TreeOf D.sig t r →
      Kernel.compute 8 t = .ok nf → f r.lower.program a u = nf := by
  rintro ⟨f,h⟩
  apply Projection.Limits.noRecovery D
  refine ⟨fun r => f r.lower.program, ?_⟩
  simpa only [Kernel.compute_eq] using h

#print axioms noRecovery
end CommonStep

namespace CommonStep.Total
open UK2 M1.Direct

def plan : (q : Query) → Plan (Out q)
  | .eval g t => Kernel.layer ev branch g t
  | .dispatch g k p m bs v => Kernel.branch ev branch g k p m bs v
  | .read d v => Val.readLayer ev rb Val.each Val.each d v
  | .normalize t => do rb 0 (← ev [] t)

theorem plan_eq : plan = body := by
  funext q
  cases q <;> simp only [plan,body,Kernel.layer_eq,Kernel.branch_eq]

-- The existing accessibility proof and solver can be reused for any equal plan.
def solveWith (layer : (q : Query) → Plan (Out q)) (same : layer = body)
    (r : Ready) : Answer r.val :=
  wf.fix (C := fun s => Answer s.val) (fun s recCall =>
    let q := s.val
    let a := walk q (fun child lt => recCall ⟨child,s.property.inv lt⟩ lt)
      (layer q) (by rw [same]; exact fun _ h => h)
    ⟨a.val,by
      intro m hm
      cases m with
      | zero => exact (noZero hm).elim
      | succ m =>
        rw [unfoldOld] at hm ⊢
        exact (congrArg (fun p => test m (p q)) same.symm).trans (a.property m hm)⟩) r

def normalize (t : Expr) (sn : UK3.SN t) : Expr :=
  (solveWith plan plan_eq ⟨.normalize t,ready sn⟩).val

theorem normalize_eq (t : Expr) (sn : UK3.SN t) :
    normalize t sn = M1.Direct.normalize t sn := by
  have eq (p) (h : p = body) (r : Ready) : solveWith p h r = solve r := by
    subst p
    rfl
  unfold normalize
  rw [eq]
  rfl
#print axioms normalize_eq
end CommonStep.Total

namespace CommonStep
open UK2 UK3 Arena

def Total.nf (t : Expr) (sn : SN t) : Expr :=
  if UK2.normal true t = true then t else Total.normalize t sn

theorem Total.nf_eq (t : Expr) (sn : SN t) : Total.nf t sn = M1.Total.nf t sn := by
  simp only [Total.nf,M1.Total.nf,Total.normalize_eq]

-- All three interpretations meet at the same normal form. No bound
-- comparison between stack steps and evaluation depth is required.
theorem meet {d x a n s v} (hit : Machine.execute d x a n = some (s,v)) :
    Conserve.Scoped s v ∧ ∃ o w, ∃ (sn : SN (Generate.Entry d x)),
      Fused.compile d x a = some o ∧ Live.ResultOf d.fams.sig o.program s v w ∧
      Star (Generate.Entry d x) w ∧ Star w (Total.nf (Generate.Entry d x) sn) ∧
      (∀ m y, Kernel.compute m (Generate.Entry d x) = .ok y →
        y = Total.nf (Generate.Entry d x) sn) := by
  obtain ⟨scope,o,w,nf,gen,rep,path,last,k,done⟩ := success hit
  obtain ⟨whole,ok,_⟩ := Fused.certified gen
  obtain ⟨_,typed⟩ := (Generate.atCut ok whole .refl).1.has
  have sn := d.log.tabled.table.2.ready.strong .nil typed
  refine ⟨scope,o,w,sn,gen,rep,path,?_,?_⟩
  · have eq := done k (Nat.le_refl _)
    rw [Kernel.compute_eq] at eq
    rw [Total.nf_eq,M1.Total.agrees sn eq]
    exact last
  · intro m y u
    rw [Kernel.compute_eq] at u
    rw [Total.nf_eq,M1.Total.agrees sn u]

#print axioms meet
end CommonStep
