import research.ExecutionReuseReuse
import research.CheckerRuleNormalization
import research.CheckerRuleResourceSteps

namespace UK35.Execution
open UK2 UK3

-- Only an explicit unsupported-form diagnostic may select the data backend.
-- In particular a budget failure is never counted as a successful compilation.
inductive Failure where
  | budget (msg : String)
  | internal (msg : String)
  | replay (msg : String)
  | projection (msg : String)
  | stale
  | law
  deriving Repr, BEq

def generationFailure (msg : String) : Failure :=
  if msg == "compilation budget" then .budget msg else .internal msg

def replayFailure (msg : String) : Failure :=
  if msg == checkingExhausted || msg == conversionExhausted then .budget msg else .replay msg

def projectionFailure (msg : String) : Failure :=
  if msg == "projection budget" then .budget msg else .projection msg

variable {d e : Env} {p : Part} {m n : Nat}

inductive Backend (d : Env) (p : Part) (m : Nat) where
  | dynamic (code : Artifact d p.expected p.term m)
  | data (outside : Dynamic.gen d m [] (expanded d p.term) = .error Dynamic.unsupported)

def select (s : Solution d ⟨[],p.expected⟩) (same : s.val = p.term) (m : Nat) :
    Except Failure (Backend d p m) :=
  match h : Dynamic.gen d m [] (expanded d p.term) with
  | .ok b => .ok (.dynamic ⟨same ▸ s.property,b,h⟩)
  | .error msg =>
    if outside : msg = Dynamic.unsupported then .ok (.data (outside ▸ h))
    else .error (generationFailure msg)

theorem selectFailure (s : Solution d ⟨[],p.expected⟩) (same : s.val = p.term)
    {msg : String} (bad : Dynamic.gen d m [] (expanded d p.term) = .error msg)
    (other : msg ≠ Dynamic.unsupported) :
    select s same m = .error (generationFailure msg) := by
  unfold select
  split
  · rename_i h
    rw [bad] at h
    contradiction
  · rename_i h
    rw [bad] at h
    cases h
    simp [other]

-- The projection depth is separate from the mathematical normal form.
structure Report (d : Env) (p : Part) (m n : Nat) where
  input : Request.check ⟨[],p.expected⟩ d p.term = .ok ()
  backend : Backend d p m
  replayed : Replay d p.expected p.term
  value : UK25.View
  projected : UK25.payload d n replayed.term = .ok value

def run (x : Checked d [] p) (budget : InBudget (resources d []) x.demand) (m n : Nat) :
    Except Failure (Report d p m n) := do
  let s := x.close budget
  let b ← select (p := p) s rfl m
  match replay d p.expected p.term n with
  | .error msg => throw (replayFailure msg)
  | .ok r =>
    match v : UK25.payload d n r.term with
    | .error msg => throw (projectionFailure msg)
    | .ok w => return ⟨s.property,b,r,w,v⟩

def Report.dynamic (r : Report d p m n) : Bool :=
  match r.backend with
  | .dynamic _ => true
  | .data _ => false

def Report.execute (r : Report d p m n) : E UK25.View :=
  match r.backend with
  | .dynamic a => Dynamic.execute a.block n
  | .data _ => do
    let b ← Machine.residual d n r.replayed.term
    Machine.run b n b.depth

theorem Report.correct (r : Report d p m n) : r.execute = .ok r.value := by
  unfold execute
  split
  · rename_i a _
    obtain ⟨_,e,h⟩ := UK3.Execution.dynamicResult a.generated (checkedStrong r.input).2
      r.replayed.reached r.replayed.stable r.projected (Nat.le_refl _)
    exact bindOK.mpr ⟨_,e,by rw [h n (Nat.le_refl _)]; rfl⟩
  · obtain ⟨b,l,h⟩ := Machine.residualSim d n r.projected
    exact bindOK.mpr ⟨b,l,bindOK.mpr ⟨_,b.execute [] (Nat.le_refl _),by rw [h]; rfl⟩⟩

-- A ground computation law records the full normal form, including erased
-- indices, rather than a potentially ambiguous projection.
structure Law (d : Env) (p : Part) (rhs : Expr) where
  input : Request.check ⟨[],p.expected⟩ d p.term = .ok ()
  evidence : Replay d p.expected p.term
  conclusion : evidence.term = rhs

def Report.prove (r : Report d p m n) (rhs : Expr) : Except Failure (Law d p rhs) :=
  if h : r.replayed.term == rhs then .ok ⟨r.input,r.replayed,Expr.eqb_iff _ _ |>.mp h⟩
  else .error .law

variable {rhs : Expr}

theorem Law.holds (l : Law d p rhs) :
    Star (expanded d p.term) rhs ∧ normal false rhs = true := by
  rw [← l.conclusion]
  exact ⟨l.evidence.reached,l.evidence.stable⟩

theorem Law.vm (l : Law d p rhs) (r : Report d p m n) :
    r.execute = UK25.payload d n rhs := by
  have same := (confluence r.replayed.reached l.holds.1).unique r.replayed.stable l.holds.2
  exact r.correct.trans (r.projected.symm.trans (congrArg (UK25.payload d n) same))

-- Transport requires a freshly audited interface and matching dependencies of
-- both the closed program and its type. No trust in a serialized law name.
def Law.reuse (l : Law d p rhs) (e : Env) : Except Failure (Law e p rhs) := do
  let some i := compareTables d e | throw .stale
  match h : e.audit true with
  | .error _ => throw .stale
  | .ok _ =>
    if deps : current d e p.term then
      if goal : current d e p.expected then
        have old : d.audit true = .ok () := by
          have form := (accepted l.input).1
          unfold Request.form at form
          rw [bindOK] at form
          obtain ⟨_,audit,_⟩ := form
          exact audit
        let src := replayOpaque i.down old h (q := ⟨[],p.expected⟩) ⟨p.term,l.input⟩
        return ⟨src.property,reuseReplay l.evidence i.down deps goal,l.conclusion⟩
    throw .stale

#print axioms selectFailure
#print axioms Report.correct
#print axioms Law.holds
#print axioms Law.vm
#print axioms Law.reuse
end UK35.Execution
