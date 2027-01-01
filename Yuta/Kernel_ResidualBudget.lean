import Yuta.Kernel_BatchAdmission
import Yuta.Kernel_FiniteContract
import Yuta.Kernel_ResourceOrigin_Projection
import Yuta.Kernel_RequirementComposition

/-! `remaining_iff` characterizes one variable by the demands it can still pay.
`probes_exact` identifies agreement on these demands with four Boolean answers.
Only after an advance does agreement imply literal equality (`advance_exact`).
`covers_iff` lifts this to the frame. For a prepared prefix, `remainder_iff`
then gives both the executable check (`finish_eq`) and the weakest condition
on the suffix (`exactPart`). -/

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory YutaUsage

-- A residual is a budget on usage, never a replacement typing context.
def remaining (m : Grant) (x : D) : Option Grant :=
  -- A mixed grant can still pay its one runtime use after erased uses.
  if m.marked then if x.get 0 == 0 then some .index else none
  else if x.get 0 == 0 || (m.logical == .many && x.get 1 == 0) then some m
  else if Fits m x then some (if m.logical != .many then .index
    else if m.runtime == 1 then .ghostReuse else m)
  else none

def FitsRest (m : Option Grant) (x : D) :=
  match m with
  | none => False
  | some b => Fits b x

instance (m : Option Grant) (x : D) : Decidable (FitsRest m x) := by
  cases m <;> unfold FitsRest <;> infer_instance

theorem remaining_iff (m : Grant) (x y : D) :
    FitsRest (remaining m x) y ↔ Fits m (x + y) := by
  rcases Yuta.Origin.casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases Yuta.Origin.casesD y with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def advance (b : Option Grant) (y : D) := b.bind (fun m => remaining m y)

theorem advance_iff (b : Option Grant) (y z : D) :
    FitsRest (advance b y) z ↔ FitsRest b (y + z) := by
  cases b with
  | none => exact Iff.rfl
  | some m => exact remaining_iff m y z

/-- Advancing by zero forgets the copy marker. No other grant changes. -/
theorem advance_zero_iff (b : Option Grant) : advance b 0 = b ↔ b ≠ some .copied := by
  cases b with
  | none => decide
  | some m => rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- Two indices are counted alike, and what remains is the plain one. -/
theorem remainingPlain (m : Grant) (x : D) : remaining m x ≠ some .copied := by
  unfold remaining
  rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> repeat' first | contradiction | decide | split

-- The four probes are demands, not modes.
def probes (m : Option Grant) :=
  (decide (FitsRest m 0), decide (FitsRest m 1), decide (FitsRest m Grant.mixed.weight), decide (FitsRest m Grant.erased.weight))

/-- The four answers recover the normalized budget even when the input
is marked. They cannot recover a marker invisible to all future demands. -/
private theorem recover_budget {b c : Option Grant} (h : probes b = probes c) :
    advance b 0 = advance c 0 := by
  let read : Bool × Bool × Bool × Bool → Option Grant
    | (true, true, _, _) => some .reuse
    | (true, false, _, hidden) => some (if hidden then .ghostReuse else .index)
    | (false, true, mixed, _) => some (if mixed then .mixed else .linear)
    | (false, false, _, hidden) => if hidden then some .erased else none
  have recover (p : Option Grant) : read (probes p) = advance p 0 := by
    cases p with
    | none => rfl
    | some m => rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [← recover, ← recover, h]

theorem probes_exact (b c : Option Grant) :
    probes b = probes c ↔ FitsRest b = FitsRest c := by
  constructor
  · intro h
    have eq := recover_budget h
    funext z
    apply propext
    have e := (advance_iff b 0 z).symm
    rw [eq, advance_iff, Rig.za] at e
    exact e
  · intro h
    simp only [probes,h]

open Yuta.Decision.Dependence (Enough needed_iff)
open Yuta.Decision.Requirements (FiniteProfiles finite_iff)

def probeSet : List D := [0,1,Grant.mixed.weight,Grant.erased.weight]

/-- These questions are necessary even for arbitrary (possibly infinite)
test families, and together suffice on all optional grants. -/
theorem probes_iff (test : D → Prop) :
    Enough FitsRest FitsRest test ↔ ∀ z ∈ probeSet, test z := by
  simp [probeSet]
  constructor
  · intro sep
    have force (z : D) (m n : Option Grant) (diff : ¬ (FitsRest m z ↔ FitsRest n z))
        (same : ∀ x, x = z ∨ (FitsRest m x ↔ FitsRest n x)) : test z :=
      (needed_iff FitsRest FitsRest z).mp
        ⟨m,n,fun i ne => propext ((same i).resolve_left ne),
         fun h => diff (iff_of_eq (congrFun h z))⟩ test sep
    refine ⟨force _ none (some .index) (by decide) ?_,
      force _ none (some .linear) (by decide) ?_,
      force _ (some .linear) (some .mixed) (by decide) ?_,
      force _ none (some .erased) (by decide) ?_⟩
    all_goals
      intro x
      rcases Yuta.Origin.casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact .inl rfl | right; decide
  · rintro ⟨a,b,c,d⟩ m n h
    apply (probes_exact ..).mp
    simp only [probes,h _ a,h _ b,h _ c,h _ d]

theorem leastProbes : Minimality.Least (Enough FitsRest FitsRest) id (· ∈ probeSet) :=
  ⟨(probes_iff _).mpr (fun _ h => h), fun test h => (probes_iff test).mp h⟩

theorem finiteBudgets : FiniteProfiles FitsRest :=
  (finite_iff _).mpr ⟨probeSet,leastProbes.1⟩

/-- After one advance the state is canonical, so agreement on every
continuation now implies literal equality of states. -/
theorem advance_exact (b c : Option Grant) (x y : D) :
    advance b x = advance c y ↔ ∀ z, FitsRest b (x + z) ↔ FitsRest c (y + z) := by
  have plain (p : Option Grant) (u : D) : advance (advance p u) 0 = advance p u := by
    cases p with
    | none => rfl
    | some m => exact (advance_zero_iff _).mpr (remainingPlain m u)
  calc
    _ ↔ probes (advance b x) = probes (advance c y) :=
      ⟨congrArg probes, fun h => (plain b x).symm.trans ((recover_budget h).trans (plain c y))⟩
    _ ↔ FitsRest (advance b x) = FitsRest (advance c y) := probes_exact ..
    _ ↔ _ := by simp only [funext_iff,eq_iff_iff,advance_iff]

theorem contract_exact (m n : Grant) (x y : D) :
    remaining m x = remaining n y ↔ ∀ z, Fits m (x + z) ↔ Fits n (y + z) :=
  advance_exact (some m) (some n) x y

theorem minimalInfo {S : Type} (q : Grant → D → S)
    (safe : ∀ m n x y, q m x = q n y → ∀ z, Fits m (x + z) ↔ Fits n (y + z))
    (m n x y) (e : q m x = q n y) : remaining m x = remaining n y :=
  (contract_exact ..).mpr (safe m n x y e)

/-- Spending in stages is associative even if an earlier stage failed. -/
theorem advance_add (b : Option Grant) (x y : D) :
    advance (advance b x) y = advance b (x+y) := by
  rw [advance_exact]
  intro z
  rw [advance_iff,Rig.aa]

/-! Lift the one-variable contract to a whole frame. -/

abbrev Balance (frame : Ctx) := Fin frame.length → Option Grant

def balance (frame : Ctx) (x : Uses) : Balance frame :=
  fun i => remaining (frame.get i).mode (x i.val)

def Covers {frame : Ctx} (b : Balance frame) (y : Uses) :=
  ∀ i : Fin frame.length, FitsRest (b i) (y i.val)

theorem covers_iff (frame : Ctx) (x y : Uses) :
    Covers (balance frame x) y ↔ InBudget frame (plus x y) :=
  forall_congr' fun i => remaining_iff _ (x i.val) (y i.val)

variable {d : Env} {g : Ctx} {as ts bs rs : List Expr} {x : Uses}

-- A partially built prefix can leave linear obligations for the suffix.
structure Prepared (d : Env) (g : Ctx) (as ts : List Expr) where
  built : Built d
  used : Uses
  proof : Factors d g as ts used

def prepare (e : Checked) (g : Ctx) (as ts : List Expr) :
    Option (Prepared e.val g as ts) :=
  let r := factorsR e.property.foundation.ready g as ts
  match eq : r.run with
  | none => none
  | some u => some ⟨e.property,u,(r.iff_run u).mp (by rw [eq]; rfl)⟩

theorem prepare_iff (e : Checked) (g : Ctx) (as ts : List Expr) :
    (prepare e g as ts).isSome = true ↔ ∃ u, Factors e.val g as ts u := by
  unfold prepare
  dsimp only
  split
  · rename_i eq
    refine ⟨by simp,?_⟩
    rintro ⟨u,z⟩
    rw [← (factorsR e.property.foundation.ready g as ts).iff_run, eq] at z
    contradiction
  · rename_i eq
    exact ⟨fun _ => ⟨_,((factorsR e.property.foundation.ready g as ts).iff_run _).mp (by rw [eq]; rfl)⟩,fun _ => rfl⟩

def Remainder (p : Prepared d g as ts) (bs rs : List Expr) :=
  as ++ bs ≠ [] ∧ ∃ y, Factors d g bs rs y ∧ Covers (balance (resources d g) p.used) y

theorem remainder_iff (p : Prepared d g as ts) :
    Remainder p bs rs ↔ BatchOK d g (as ++ bs) (ts ++ rs) := by
  constructor
  · rintro ⟨ne,y,q,c⟩
    exact ⟨p.built,ne,_,p.proof.append q,(covers_iff ..).mp c⟩
  · rintro ⟨_,ne,_,f,k⟩
    obtain ⟨z,y,l,q,rfl⟩ := (factors_append p.proof.length).mp f
    have e := l.unique p.built p.proof
    subst z
    exact ⟨ne,y,q,(covers_iff ..).mpr k⟩

def decideRemainder (p : Prepared d g as ts) (bs rs : List Expr) : Decidable (Remainder p bs rs) :=
  (both (by cases as <;> cases bs <;> simp <;> infer_instance)
    fun _ => Real.satisfies (factorsR p.built.foundation.ready g bs rs)
      (fun y => by unfold Covers; infer_instance))

def finishBatch (p : Prepared d g as ts) (bs rs : List Expr) :=
  @decide _ (decideRemainder p bs rs)

theorem finish_eq (p : Prepared d g as ts) (bs rs : List Expr) :
    finishBatch p bs rs = checkBatch d g (as ++ bs) (ts ++ rs) := by
  apply Bool.eq_iff_iff.mpr
  unfold finishBatch
  rw [@decide_eq_true_iff _ (decideRemainder p bs rs),checkBatch_iff,remainder_iff]

open Yuta.Decision.Requirements in
theorem exactPart (p : Prepared d g as ts) (bs : List Expr) (q : List Expr → Prop) :
    Sufficient (graph fun ys => some (ts ++ ys)) (BatchOK d g (as ++ bs)) q ↔
    ∀ ys, q ys → Remainder p bs ys := by
  simp only [weakest,graph_iff,Good,remainder_iff]

/-- Joining prefixes uses the same addition as a single batch. -/
def Prepared.join (p : Prepared d g as ts) (q : Prepared d g bs rs) :
    Prepared d g (as ++ bs) (ts ++ rs) :=
  ⟨p.built,_,p.proof.append q.proof⟩

theorem stagedBatch (p : Prepared d g as ts) (q : Prepared d g bs rs) :
    finishBatch (p.join q) cs ss = finishBatch p (bs ++ cs) (rs ++ ss) := by
  rw [finish_eq,finish_eq,List.append_assoc,List.append_assoc]

#print axioms advance_add
#print axioms advance_exact
#print axioms stagedBatch
#print axioms leastProbes
#print axioms probes_iff
#print axioms minimalInfo
#print axioms remaining_iff
#print axioms prepare_iff
#print axioms finish_eq
#print axioms exactPart
end Yuta.Decision.Total
