import research.ProjectInterface
import research.EnvironmentNormalization
import research.ResourceReduction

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
    d.audit true = .ok () ∧ Judges d g p.term p.expected ∧ Spends d g p.term x.demand := by
  have h := x.checked
  simp only [Request.measure,Request.measureAt,Request.form,bindOK,pureOK] at h
  obtain ⟨_,⟨_,audit,_⟩,_,i,_,eq,hu⟩ := h
  rw [← hu]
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
  rw [← x.exactCheck]
  unfold settle finish
  cases ps with
  | nil => simp; intro _ _ h; contradiction
  | cons p ps =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,Bind.bind,Except.bind,ne_eq,List.cons_ne_nil,not_false_eq_true,true_and]
    split
    · rename_i h; exact ⟨fun _ => h,fun _ => ⟨_,rfl⟩⟩
    · rename_i h; exact ⟨by rintro ⟨_,k⟩; contradiction,fun l => False.elim (h l)⟩

theorem Checked.solo (x : Checked d g p) :
    Request.check ⟨g,p.expected⟩ d p.term = .ok () ↔ InBudget (resources d g) x.demand := by
  unfold Request.check Request.inspect
  rw [discardOK]
  have eq := x.single.accepted
  exact eq.trans ⟨And.right,fun h => ⟨by simp,h⟩⟩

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

theorem dischargeExact (env : Env) (ctx : Ctx) (parts : List Part)
    (group : Segment env ctx parts) (h : measureGroup env ctx parts = .ok group) :
    discharge env ctx parts = checkBatch env ctx parts := by
  simp only [discharge,h,Bind.bind,Except.bind]
  exact group.exactCheck


private theorem measureFailure (env : Env) (ctx : Ctx) (parts : List Part)
    (msg : String) (h : measureGroup env ctx parts = .error msg) (u : Uses) :
    measureParts limit env ctx true u parts = .error msg := by
  induction parts generalizing u with
  | nil => simp [measureGroup,pure,Except.pure] at h
  | cons p ps ih =>
    rw [measureGroup] at h
    rw [measureParts]
    cases e : Request.measureAt limit ⟨ctx,p.expected⟩ env p.term true with
    | error m =>
      have f : inspect env ctx p = .error m := by
        unfold inspect
        split <;> simp_all [Request.measure]
      simp [f,Bind.bind,Except.bind] at h
      subst msg
      rfl
    | ok x =>
      have f : inspect env ctx p = .ok ⟨x,e⟩ := by
        unfold inspect
        split <;> simp_all [Request.measure]
        rename_i u hu
        exact Except.ok.inj (hu.symm.trans e)
      cases r : measureGroup env ctx ps with
      | error m =>
        simp [f,r,Bind.bind,Except.bind] at h
        subst msg
        exact ih r _
      | ok s => simp [f,r,Bind.bind,Except.bind,pure,Except.pure] at h

theorem dischargeAll (env : Env) (ctx : Ctx) (parts : List Part) :
    discharge env ctx parts = checkBatch env ctx parts := by
  cases h : measureGroup env ctx parts with
  | ok group => exact dischargeExact env ctx parts group h
  | error msg =>
    cases parts with
    | nil => simp [measureGroup,pure,Except.pure] at h
    | cons p ps =>
      simp [discharge,h,checkBatch,batchAt,measureFailure env ctx _ msg h,Bind.bind,Except.bind]

def settlePart (env : Env) (q : Request) (t : Expr) :
    E { x : Checked env q.ctx ⟨q.expected,t⟩ // InBudget (resources env q.ctx) x.demand } := do
  let x ← inspect env q.ctx ⟨q.expected,t⟩
  if h : ∀ i : Fin (resources env q.ctx).length,
      YutaUsage.Fits ((resources env q.ctx).get i).mode (x.demand i.val) then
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
