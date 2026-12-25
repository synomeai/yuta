import YutaCore.Integration
import research.HoleSearch

/-! B4.0a–e. Local admissibility, permission to commit, and use-site
accounting are different judgments. A checkpoint contains no kernel holes. -/
namespace ContextGoals
open YutaCore YutaUsage YutaCheck HoleSearch
variable {n m : Nat} {g : Ctx n} {h : Ctx m}

inductive Origin where | explicit | implicit | obligation
  deriving DecidableEq
inductive Writer where | source | inference | prover
  deriving DecidableEq

def permits : Origin → Writer → Bool
  | _, .source | .implicit, .inference | .obligation, .prover => true
  | _, _ => false

-- The expected type alone need not encode the evidence binding.
-- A proof can be a replayable certificate rather than a core term.
structure Goal (Γ : Ctx n) (α : Type) where
  origin : Origin
  fits : α → Prop

def termGoal (Γ : Ctx n) (o : Origin) (a : Term n) : Goal Γ (Term n) :=
  ⟨o, fun t => HasType Γ t a ∧ ValidCtx Γ ∧ Valid a ∧ Valid t⟩

def evidenceGoal (Γ : Ctx n) (t a : Term n) : Goal Γ (Plan n) :=
  ⟨.obligation, fun p => Accepted Γ t a p⟩

def Commit (q : Goal g α) (w : Writer) (x : α) :=
  permits q.origin w = true ∧ q.fits x

theorem policyOnly (q : Goal g α) (o : Origin) (x : α) :
    ({q with origin := o} : Goal g α).fits x ↔ q.fits x := Iff.rfl

-- A dependent request in a binder context follows the chosen substitution.
theorem transport {t a : Term n} {s : Sub n m} {o : Origin}
    (ok : (termGoal g o a).fits t) (w : TypedSub g h s)
    (vc : ValidCtx h) (v : ∀ i, Valid (s i)) :
    (termGoal h o (sub s a)).fits (sub s t) :=
  ⟨ok.1.substitute w,vc,validSub ok.2.2.1 v,validSub ok.2.2.2 v⟩

-- Partial images fix *whole* columns, not individual resource intervals.
abbrev Partial (n m : Nat) := Fin n → Option (Plan m)
def Extends (d : Partial n m) (r : Plan.Images n m) :=
  ∀ j v, d j = some v → r j = v
def known (d : Partial n m) (p : Plan n) : Demand m :=
  act (Plan.columns (fun j => (d j).getD .missing)) p.demand

-- The residual is an additive constraint, not subtraction on saturated
-- grades. Every use of a repeated hole belongs to the same column.
def remaining (d : Partial n m) (r : Plan.Images n m) : Plan.Images n m :=
  fun j => if (d j).isSome then .missing else r j

theorem decomposition {d : Partial n m} {r : Plan.Images n m}
    (e : Extends d r) (p : Plan n) :
    (p.replace r).demand = fun i =>
      known d p i + act (Plan.columns (remaining d r)) p.demand i := by
  rw [Plan.replaceDemand]
  funext i
  unfold known act
  rw [← totalPlus]
  apply congrArg total
  funext j
  simp only [Plan.columns,remaining]
  cases eq : d j with
  | none =>
    change _ = (0 : D) * _ + (r j).demand i * p.demand j
    rw [Rig.zm,Rig.za]
  | some v =>
    rw [e j v eq]
    change _ = v.demand i * p.demand j + (0 : D) * _
    rw [Rig.zm,Rig.ac,Rig.za]

theorem lowerBound {d : Partial n m} {r : Plan.Images n m}
    (e : Extends d r) (p : Plan n) :
    Below (known d p) (p.replace r).demand := by
  rw [Plan.replaceDemand]
  intro i c
  unfold known act
  rw [total_get,total_get]
  apply sumMono
  intro j
  simp only [Plan.columns]
  cases eq : d j with
  | none => exact Nat.zero_le _
  | some v => rw [e j v eq]; exact Nat.le_refl _

theorem prune {d : Partial n m} {r : Plan.Images n m} (p : Plan n)
    (e : Extends d r) (bad : ¬ Below (known d p) (Mode.weight ∘ modes h)) :
    ¬ Budget h (p.replace r).demand := by
  intro accepted
  exact bad ((lowerBound e p).trans (fun i c => (accepted i c).2))

-- A weaker requirement than Admissible: leave the actual budget open.
structure ReadyForBudget (g : Ctx n) (h : Ctx m) (s : Sub n m)
    (r : Plan.Images n m) (p : Plan n) : Prop where
  typed : TypedSub g h s
  context : ValidCtx h
  valid : ∀ i, Valid (s i)
  upper : Upper g h (Plan.columns r)
  images : Supplied h s r p.demand

theorem residual {s : Sub n m} {r : Plan.Images n m} {p : Plan n} {t a : Term n}
    (ok : Accepted g t a p) (w : ReadyForBudget g h s r p) :
    (∃ q, Accepted h (sub s t) (sub s a) q) ↔
      Budget h (act (Plan.columns r) p.demand) := by
  constructor
  · rintro ⟨q,v⟩
    have u := ok.usage.substitute w.typed.images w.upper w.images
    have eq := u.agree (Maps.identity _) v.usage
    rw [← Plan.replaceDemand,eq]
    exact v.budget
  · intro b
    exact ⟨_,ok.substitute ⟨w.typed,w.context,w.valid,w.upper,w.images,b⟩⟩

theorem replayEvidence {s : Sub n m} {r : Plan.Images n m} {p : Plan n}
    {t a : Term n} (ok : (evidenceGoal g t a).fits p)
    (w : Admissible g h s r p) :
    (evidenceGoal h (sub s t) (sub s a)).fits (p.replace r) ∧
    (p.replace r).demand = act (Plan.columns r) p.demand ∧
    ∀ i, (modes h i).live = false → (p.replace r).reads i = false :=
  ⟨Accepted.substitute ok w,Plan.replaceDemand _ _,(Accepted.substitute ok w).silent⟩

end ContextGoals
