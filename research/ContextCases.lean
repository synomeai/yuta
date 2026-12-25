import research.ContextGoals
import research.HoleCases

namespace ContextGoals.Cases
open YutaCore YutaUsage YutaCheck HoleSearch HoleSearch.Cases

-- A type hole, a value depending on that type, and its attached certificate.
def family := termGoal outer .implicit (.univ 1)
def value (a : Term 1) := termGoal outer .explicit a
def proofFor (t a : Term 1) := evidenceGoal outer t a

example : Commit family .inference (.univ 0) := by
  have w : Accepted outer (.var 0) (.univ 0) (.var 0) := sound (fuel := 0) (by rfl)
  exact ⟨rfl,(Typed.univ (i := 0)).inContext w.typed.context,w.context,trivial,trivial⟩

example : Commit (value (.univ 0)) .source (.var 0) := by
  have w : Accepted outer (.var 0) (.univ 0) (.var 0) := sound (fuel := 0) (by rfl)
  exact ⟨rfl,w.typed,w.context,w.expected,w.source⟩
example : ¬ Commit (value (.univ 0)) .inference (.var 0) :=
  fun h => Bool.false_ne_true h.1
example : Commit (proofFor (.var 0) (.univ 0)) .prover (.var 0) :=
  ⟨rfl,sound (fuel := 0) (by rfl)⟩

-- Two abstract positions point to arbitrary variables. Do not choose a
-- resource partition before knowing the term. Positions may alias.
def site (b : Mode) (j : Fin 2) : Plan 2 :=
  if b.consumes then .var j else .missing
def template (b c : Mode) := Plan.pack b c (site b 0) (site c 1)
def partialLeft (x : Fin 2) : Partial 2 2 := fun i =>
  if i = 0 then some (.var x) else none
def complete (x y : Fin 2) : Plan.Images 2 2 := fun i =>
  if i = 0 then .var x else .var y

def within (g : Ctx 2) (d : Demand 2) :=
  decide (∀ i c, rank ((d i).get c) ≤ rank ((modes g i).weight.get c))

def compare (a b x y : Mode) (i j : Fin 2) : Bool :=
  let g := ctx a b
  let p := template x y
  let pre := within g (known (partialLeft i) p)
  let q := p.replace (complete i j)
  let sig := Term.sigma x y (.univ 0) (.univ 0)
  let actual := check 1 g (.pack sig (.var i) (.var j)) sig
  let predicted := if pre && decide (Budget g q.demand) then some q else none
  actual.toOption == predicted

def rows := allModes.flatMap fun a => allModes.flatMap fun b =>
  allModes.flatMap fun x => allModes.flatMap fun y =>
    [0,1].flatMap fun i : Fin 2 => [0,1].map fun j : Fin 2 =>
      (compare a b x y i j, within (ctx a b) (known (partialLeft i) (template x y)))
#guard rows.length == 2500
#guard rows.all Prod.fst

-- A displayed per-slot range is not a Cartesian product of choices.
def feasible (i j : Fin 2) :=
  decide (Budget (ctx lin lin) ((template lin lin).replace (complete i j)).demand)
#guard feasible 0 1 && feasible 1 0 && !feasible 0 0 && !feasible 1 1

-- There is a valid completion even though the partial demand is too small.
#guard !decide (Budget (ctx lin lin) (known (partialLeft 0) (template lin lin)))
#guard within (ctx lin lin) (known (partialLeft 0) (template lin lin))
#guard !within (ctx era lin) (known (partialLeft 1) (template lin lin))

-- Substitution admissibility is sufficient, not necessary for a single use.
-- The same identity matrix is too permissive for an arbitrary reusable
-- context, yet a bare variable still checks after moving to a linear slot.
def many := Ctx.bind .nil (.pass .reuse) (.univ 0)
def idPlan : Plan.Images 1 1 := Plan.var
example : ¬ Upper many outer (Plan.columns idPlan) := by
  intro h
  have k := h 0 0
  revert k
  decide
example : Accepted many (.var 0) (.univ 0) (.var 0) := sound (fuel := 0) (by rfl)
example : Accepted outer (.var 0) (.univ 0) (.var 0) := sound (fuel := 0) (by rfl)

-- The same one-use demand hidden in a reusable closure must be rejected.
def closure : Term 1 := .lam .many .index (.univ 0) (.var 1)
def closureTy : Term 1 := .pi .many .index (.univ 0) (.univ 0)
#guard (check 1 many closure closureTy).toOption.isSome
#guard decide (Budget outer (Plan.lam .index (.var (1 : Fin 2))).demand)
example : check 1 outer closure closureTy = .error (.rejected .capture) := by rfl

end ContextGoals.Cases

#guard (ContextGoals.Cases.rows.filter (fun row => !row.2)).length == 1100

-- Saturation makes subtraction ambiguous. Keep the additive constraint.
example : (YutaUsage.Q.many + 0 = YutaUsage.Q.many + 1) ∧
    (0 : YutaUsage.Q) ≠ 1 := by decide
