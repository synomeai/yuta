import Yuta.Kernel_ProjectInterface
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

open Yuta.Typing.Ordered (asSig)

namespace Yuta.ProjectChecking
open Yuta.Term Yuta.Metatheory

-- A relative check records demand, without prematurely discharging the
-- surrounding frame. Parts may be implementations or proof terms.
structure Checked (d : Env) (g : Ctx) (p : Part) where
  demand : Uses
  checked : Request.measure ⟨g,p.expected⟩ d p.term true = .ok demand

variable {d e : Env} {g : Ctx} {p : Part} {ps qs : List Part}

def inspect (d : Env) (g : Ctx) (p : Part) : E (Checked d g p) :=
  match h : Request.measure ⟨g,p.expected⟩ d p.term true with
  | .ok u => .ok ⟨u,h⟩
  | .error msg => .error msg

theorem Checked.sound (x : Checked d g p) :
    d.audit true = .ok () ∧ Yuta.Typing.Types (asSig d) g p.term p.expected ∧ Spends d g p.term x.demand := by
  have h := x.checked
  simp only [Request.measure,Request.measureAt,Request.form,bindOK,pureOK] at h
  obtain ⟨_,⟨_,audit,_⟩,_,i,_,eq,hu⟩ := h
  rw [← hu,← auditTyping audit]
  exact ⟨audit,convert (Yuta.Metatheory.sound d _ i) eq,counts d _ i⟩

def Checked.rebase (x : Checked d g p) (h : SameInterface d e)
    (fresh : e.audit true = .ok ()) : Checked e g p :=
  ⟨x.demand,(h.measure x.sound.1 fresh _ limit _).symm.trans x.checked⟩

-- The continuation law allows arbitrary regrouping and appending of cached
-- segments. No source term is traversed when composing these witnesses.
structure Segment (d : Env) (g : Ctx) (ps : List Part) where
  demand : Uses
  law : ∀ u, measureParts limit d g true u ps = .ok (plus u demand)

def Checked.single (x : Checked d g p) : Segment d g [p] where
  demand := x.demand
  law := by
    intro u
    rw [measureParts,bindOK]
    exact ⟨_,x.checked,rfl⟩

def empty (d : Env) (g : Ctx) : Segment d g [] :=
  ⟨zero,fun u => by rw [plusZero]; rfl⟩

private theorem appendMeasure (d : Env) (g : Ctx) (ps qs : List Part) (u : Uses) :
    measureParts limit d g true u (ps ++ qs) =
      (measureParts limit d g true u ps >>= fun v => measureParts limit d g true v qs) := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append,measureParts,measureParts]
    cases Request.measureAt limit ⟨g,p.expected⟩ d p.term true with
    | error => rfl
    | ok next => exact ih _

def Segment.append (x : Segment d g ps) (y : Segment d g qs) :
    Segment d g (ps ++ qs) where
  demand := plus x.demand y.demand
  law := by
    intro u
    rw [appendMeasure,x.law,← plusAssoc]
    exact y.law _

def Segment.settle (x : Segment d g ps) : E (Budgeted (resources d g)) :=
  finish (resources d g) ps.isEmpty (.ok x.demand)

theorem Segment.exactCheck (x : Segment d g ps) :
    x.settle = checkBatch d g ps true := by
  unfold settle checkBatch
  rw [finishEq,x.law,zeroPlus]

theorem Segment.accepted (x : Segment d g ps) :
    (∃ b, checkBatch d g ps true = .ok b) ↔ ps ≠ [] ∧ InBudget (resources d g) x.demand := by
  simp only [checkBatch,batchAt_iff,x.law,zeroPlus,Except.ok.injEq]
  constructor
  · rintro ⟨b,nonempty,eq⟩
    exact ⟨nonempty,eq.symm ▸ b.property⟩
  · rintro ⟨nonempty,budget⟩
    exact ⟨⟨_,budget⟩,nonempty,rfl⟩

theorem Checked.solo (x : Checked d g p) :
    Request.check ⟨g,p.expected⟩ d p.term = .ok () ↔ InBudget (resources d g) x.demand := by
  unfold Request.check Request.inspect
  rw [discardOK]
  simpa [Checked.single] using x.single.accepted

def Checked.close (x : Checked d g p) (budget : InBudget (resources d g) x.demand) :
    Solution d ⟨g,p.expected⟩ := ⟨p.term,x.solo.mpr budget⟩

-- Producer-independent boundary. Nested operands need only a relative
-- check. The receiver settles simultaneous demands once, alternatives apart.
def measureGroup (env : Env) (ctx : Ctx) :
    (parts : List Part) → E (Segment env ctx parts)
  | [] => pure (empty env ctx)
  | a::rest => do
    let x ← inspect env ctx a
    return x.single.append (← measureGroup env ctx rest)

def discharge (env : Env) (ctx : Ctx) (parts : List Part) :
    E (Budgeted (resources env ctx)) := do
  let group ← measureGroup env ctx parts
  group.settle

/-- Regrouping preserves the full measurement result, including the first
diagnostic, for any demand already accumulated by the receiver. -/
theorem measureGroup_eq (env : Env) (ctx : Ctx) (parts : List Part) (u : Uses) :
    measureParts limit env ctx true u parts =
      (measureGroup env ctx parts >>= fun x => .ok (plus u x.demand)) := by
  induction parts generalizing u with
  | nil => exact congrArg Except.ok (plusZero u).symm
  | cons p ps ih =>
    rw [measureParts,measureGroup]
    unfold inspect
    split
    · rename_i next measured
      unfold Request.measure at measured
      conv => lhs; rw [measured]
      simp only [Bind.bind,Except.bind]
      rw [ih]
      cases measureGroup env ctx ps with
      | error => rfl
      | ok group =>
        change Except.ok (plus (plus u next) group.demand) =
          Except.ok (plus u (plus next group.demand))
        rw [plusAssoc]
    · rename_i msg failed
      unfold Request.measure at failed
      rw [failed]
      rfl

theorem dischargeAll (env : Env) (ctx : Ctx) (parts : List Part) :
    discharge env ctx parts = checkBatch env ctx parts := by
  cases parts with
  | nil => rfl
  | cons p ps =>
    unfold discharge checkBatch
    rw [finishEq,measureGroup_eq]
    cases measureGroup env ctx (p :: ps) with
    | error => rfl
    | ok group => simp only [Bind.bind,Except.bind,zeroPlus,Segment.settle]

def settlePart (env : Env) (q : Request) (t : Expr) :
    E { x : Checked env q.ctx ⟨q.expected,t⟩ // InBudget (resources env q.ctx) x.demand } := do
  let x ← inspect env q.ctx ⟨q.expected,t⟩
  if h : InBudget (resources env q.ctx) x.demand then
    return ⟨x,h⟩
  throw "binder usage"

def solvePart (env : Env) (q : Request) (t : Expr) : E (Solution env q) := do
  let x ← settlePart env q t
  return x.val.close x.property

#print axioms dischargeAll
#print axioms Checked.sound
#print axioms Segment.exactCheck
#print axioms Segment.accepted
#print axioms Checked.close
end Yuta.ProjectChecking
