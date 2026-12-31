import research.StructuralOrigin.Exact
import research.ResourceOrigin.Equivalence

namespace Yuta.Structural
open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Typing YutaUsage

/-! Count logical and surviving paths separately. Two denotes at least two.
The second count is observable even when the first has saturated. -/
abbrev Counts := Fin 2 → Nat
abbrev CountsAt := Nat → Counts

def limit (b : Grant) : Counts := fun c => if c = 0 then rank b.logical else rank b.runtime

def permit (b : Grant) (x : Counts) :=
  ∀ c, balance (limit b c != 2) (limit b c) (x c)

def combine (f : Nat → Nat → Nat) (x y : Counts) : Counts :=
  fun c => min 2 (f (x c) (y c))

def reusable (g : Ctx) (u : CountsAt) :=
  ∀ i b, g[i]? = some b → combine (· + ·) (limit b.mode) (u i) = limit b.mode

/-- A singleton must survive every branch, including recursive calls. -/
def armCount (ps : List (List Grant × CountsAt)) (i : Nat) (c : Fin 2) :=
  if ps.all (fun p => p.2 i c == 0) then 0
  else if ps.all (fun p => p.2 i c + (p.1.map fun b => limit b c).sum == 1)
    then 1 else 2

def arms (ps : List (List Grant × CountsAt)) : CountsAt := fun i =>
  let x := armCount ps i
  if x 1 ≤ x 0 then x else fun _ => 2

def rules : Origin.Rules Counts :=
  ⟨fun _ _ => 0, fun i j _ => if i == j then 1 else 0,
   fun u v i => combine (· + ·) (u i) (v i),
   fun d g => Hand d (mask g), fun d g => Provide d (mask g),
   fun d g => Supply d (mask g), Carries, permit,
   fun b u i => combine (· * ·) (limit b) (u i), arms, reusable⟩

abbrev Route := Origin.Rules.Route rules
abbrev Valid := Origin.Rules.Valid rules
abbrev Entry := Origin.Rules.Entry rules
abbrev Module := Origin.Rules.Module rules

def counts (x : D) : Counts := fun c => rank (x.get c)
def readCounts (u : Uses) : CountsAt := fun i => counts (u i)

theorem limit_eq (b : Grant) : counts b.weight = limit b := by
  funext c
  match c with
  | 0 => exact congrArg rank b.logical_eq
  | 1 => exact congrArg rank b.runtime_eq

theorem permit_iff (b : Grant) (x : D) : Fits b x ↔ permit b (counts x) := by
  unfold Fits permit balance counts
  rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases Origin.casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem counts_injective : Function.Injective counts :=
  Origin.faithful counts permit permit_iff

theorem readCounts_injective : Function.Injective readCounts :=
  fun _ _ h => funext fun i => counts_injective (congrFun h i)

private theorem cost_eq (ps : Bills) (i : Nat) (c : Fin 2) :
    rank (cost (ps.map fun p => (p.1,⟨.univ 0,p.2⟩)) i c) =
    armCount (ps.map fun p => (p.1,readCounts p.2)) i c := by
  have z (q : Q) : (rank q == 0) = (q == 0) := by cases q <;> rfl
  simp only [cost,armCount,List.all_map,Function.comp_def,readCounts,← limit_eq,
    counts,z,descentCost]
  split <;> first | rfl | split <;> rfl

theorem arms_eq (ps : Bills) :
    readCounts (spent ps) = arms (ps.map fun p => (p.1,readCounts p.2)) := by
  funext i
  change counts (spent ps i) = _
  unfold spent charge arms
  dsimp only
  rw [← cost_eq ps i 1,← cost_eq ps i 0]
  split
  · funext c; rw [← cost_eq]; match c with | 0 | 1 => rfl
  · funext c; match c with | 0 | 1 => rfl

theorem projection : Origin.Rules.Projection rules readCounts := by
  have add (a b : D) : counts (a+b) = combine (· + ·) (counts a) (counts b) :=
    funext fun _ => rank_add _ _
  refine ⟨rfl,?_,?_,?_,fun _ => rfl,arms_eq,?_,fun b u i => permit_iff b (u i),?_,
    fun h => (exactAsk _ _ _).mp h,fun h => (exactGive _ _ _ _).mp h,
    fun h => (exactFill _ _ _ _).mp h⟩
  · intro i; funext j c; simp only [readCounts,counts,delta,rules]; split <;> rfl
  · intro u v; funext i; exact add (u i) (v i)
  · intro b u; funext i c; simp only [rules,← limit_eq]; exact rank_mul _ _
  · intro b; exact (Origin.coeff b).2.trans (carries b).symm
  · intro g u
    refine forall_congr' fun i => forall_congr' fun b => forall_congr' fun _ => ?_
    change b.mode.weight + u i = b.mode.weight ↔ combine _ (limit b.mode) _ = limit b.mode
    rw [← limit_eq,← counts_injective.eq_iff]
    rw [add]; rfl

variable {d : Fams} {s : Scope} {l : Bool} {t a : Expr} {v : CountsAt}

theorem untyped : Origin.Rules.Guards rules d.sig False :=
  ⟨False.elim,fun _ _ => (exactAsk _ _ _).mpr,fun _ _ => (exactGive _ _ _ _).mpr,
   fun _ _ => (exactFill _ _ _ _).mpr⟩

theorem route : Route d s l t v ↔ ∃ u, Admit d s l t u ∧ readCounts u = v :=
  projection.usage untyped False.elim False.elim

/-- A structural derivation determines the exact bill even for mixed grants. -/
theorem route_exact {u : Uses} : Route d s l t (readCounts u) ↔ Admit d s l t u := by
  simp only [route,readCounts_injective.eq_iff,exists_eq_right]

theorem term : Valid d s t a ↔ ∃ u, TermOK d s t a u := by
  simp only [Valid,Origin.Rules.Valid,projection.validAt untyped False.elim]
  rw [exists_comm]
  simp

theorem least : Valid d s t a ↔ ∃ u, Closure.Holds (.ok d s t a u) := by
  simp only [term,Closure.acceptance]

theorem entry {i} : Entry d s i ↔ ItemOK d s i :=
  projection.entry untyped False.elim

theorem moduleOK {is} : Module d is ↔ Built d is :=
  BuiltWith.congr fun _ => entry

end Yuta.Structural
