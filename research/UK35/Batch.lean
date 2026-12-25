import research.UK35.Interface

namespace UK35
open UK2 UK3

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
  exact ⟨audit,convert (UK3.sound d 512 i) eq,counts d 512 i⟩

def Checked.rebase (x : Checked d g p) (h : SameInterface d e)
    (fresh : e.audit true = .ok ()) : Checked e g p :=
  ⟨x.demand,(h.measure x.sound.1 fresh _ 512 _).symm.trans x.checked⟩

-- The continuation law allows arbitrary regrouping and appending of cached
-- segments. No source term is traversed when composing these witnesses.
structure Segment (d : Env) (g : Ctx) (ps : List Part) where
  demand : Uses
  law : ∀ u, measureParts 512 d g true u ps = .ok (plus u demand)

def Checked.single (x : Checked d g p) : Segment d g [p] where
  demand := x.demand
  law := by
    intro u
    rw [measureParts,bindOK]
    exact ⟨_,x.checked,rfl⟩

def empty (d : Env) (g : Ctx) : Segment d g [] :=
  ⟨zero,fun u => by rw [plusZero]; rfl⟩

private theorem appendMeasure (d : Env) (g : Ctx) (ps qs : List Part) (u : Uses) :
    measureParts 512 d g true u (ps ++ qs) =
      (measureParts 512 d g true u ps >>= fun v => measureParts 512 d g true v qs) := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append,measureParts,measureParts]
    cases Request.measureAt 512 ⟨g,p.expected⟩ d p.term true with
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

#print axioms Checked.sound
#print axioms Segment.exactCheck
#print axioms Segment.accepted
#print axioms Checked.close
end UK35
