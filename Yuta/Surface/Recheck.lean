import Yuta.Surface.Choose
import Yuta.Surface.SyntaxEq

/-! Incremental checks of open modules and selected programs. Recompute the
dependency closure on the *new* graph, then compare the actual inputs to
certify. A hit keeps both the checked world and its approval proof. -/
namespace Surface.Recheck

-- Module.same deliberately ignores positions. Reusing diagnostics or
-- Reread witnesses requires actual equality, including file, line and column.
private def via {α : Type} (f : α → α → Bool) (ok : ∀ x y, f x y = true ↔ x = y) :
    DecidableEq α := fun x y => decidable_of_iff _ (ok x y)

local instance : DecidableEq Syn := via SourceEq.syn SourceEq.syn_eq
local instance : DecidableEq (List Param) := via SourceEq.params SourceEq.params_eq
local instance : DecidableEq Pos := via SourceEq.pos SourceEq.pos_eq
local instance : DecidableEq Adoption := by
  intro x y; cases x; cases y; simp only [Adoption.mk.injEq]; infer_instance
local instance : DecidableEq Ctor := by
  intro x y; cases x; cases y; simp only [Ctor.mk.injEq]; infer_instance
local instance : DecidableEq DataDecl := by
  intro x y; cases x; cases y; simp only [DataDecl.mk.injEq]; infer_instance
local instance : DecidableEq FnDecl := by
  intro x y; cases x; cases y; simp only [FnDecl.mk.injEq]; infer_instance
local instance : DecidableEq Item := by
  intro x y; cases x <;> cases y <;> simp <;> infer_instance
local instance : DecidableEq Role := by intro x y; cases x <;> cases y <;> simp <;> infer_instance
local instance : DecidableEq Module := by
  intro x y; cases x; cases y; simp only [Module.mk.injEq]; infer_instance

/-- Open dependencies stop at a Spec, except when an implementation is
explicitly imported. Its peers must then be included, just as in splitting. -/
def edges (all : List Module) (x : String) :=
  importsOf all x ++
    match (all.find? (·.name == x)).bind (·.of) with
    | none => []
    | some s => (all.filter (·.of == some s)).map (·.name)

theorem beside_iff (all roots : List Module) (m : Module) :
    m ∈ beside all roots ↔ m ∈ all ∧
      Names.Reach (edges all) (roots.map Module.name) (all.map Module.name) m.name := by
  rw [← Names.walk_iff]
  unfold beside
  simp only [List.mem_filter,List.contains_iff_mem]
  rfl

/-- A cache entry carries the equation to the complete fresh run,
including diagnostics. -/
structure Judgment {I V : Type} (run : I → Err Built) (inject : V → Err Built) where
  input : I
  result : V
  valid : run input = inject result

/-- Keep the original evidence along with the exact match.
No evidence is recomputed or cast across an unequal input. -/
def Judgment.reuse {I V} {run : I → Err Built} {inject : V → Err Built}
    [DecidableEq I] (j : Judgment run inject) (input : I) :
    Option {d : Judgment run inject // d.input = input} :=
  if h : j.input = input then some ⟨j,h⟩ else none

theorem Judgment.agree {I V} {run : I → Err Built} {inject : V → Err Built}
    (a b : Judgment run inject) (same : a.input = b.input) :
    inject a.result = inject b.result := by
  rw [← a.valid, ← b.valid, same]

abbrev Check := Judgment accept id

abbrev History := List Check

/-- Exact equality, including diagnostic positions, for cached judgments. -/
def sameInput (a b : List Module) : Decidable (a = b) := inferInstance

def find (ms : List Module) : History → Option {s : Check // s.input = ms}
  | [] => none
  | s :: ss => s.reuse ms <|> find ms ss

theorem find_iff (ms : List Module) (old : History) :
    (find ms old).isSome = true ↔ ms ∈ old.map Judgment.input := by
  induction old with
  | nil => simp [find]
  | cons s ss ih =>
    by_cases h : s.input = ms
    · simp [find,Judgment.reuse,h]
    · simp [find,Judgment.reuse,h,ih,Ne.symm h]

structure Job where
  name : String
  input : List Module

structure Report where
  name : String
  judgment : Check
  reused : Bool


def check (old : History) (j : Job) : Report :=
  match find j.input old with
  | some hit => ⟨j.name,hit.val,true⟩
  | none => ⟨j.name,⟨j.input,accept j.input,rfl⟩,false⟩

theorem check_eq (old : History) (j : Job) :
    (check old j).judgment.result = accept j.input := by
  unfold check
  split
  · rename_i hit _; exact hit.val.valid.symm.trans (congrArg accept hit.property)
  · rfl

theorem reused_iff (old : History) (j : Job) :
    (check old j).reused = true ↔ j.input ∈ old.map Judgment.input := by
  rw [← find_iff]
  unfold check
  cases find j.input old <;> rfl

/-- This also reuses equal inputs within the same batch, e.g. mutually
importing modules. The returned cache needs no entries for deleted jobs. -/
def update (old : History) : List Job → List Report
  | [] => []
  | j::js =>
    let r := check old j
    r :: update (r.judgment::old) js

theorem update_eq (old : History) (jobs : List Job) :
    (update old jobs).map (fun r => (r.name,r.judgment.result)) =
      jobs.map (fun j => (j.name,accept j.input)) := by
  induction jobs generalizing old with
  | nil => rfl
  | cons j js ih =>
    simp only [update,List.map_cons,ih,check_eq]
    unfold check; split <;> rfl

/-- A change to a reached module cannot hit its former entry if the
old declaration has disappeared from the new dependency closure. -/
theorem invalidate {before after roots : List Module} {m : Module} (name : String)
    (old : Check) (key : old.input = beside before roots)
    (present : m ∈ before)
    (used : Names.Reach (edges before) (roots.map Module.name) (before.map Module.name) m.name)
    (gone : m ∉ after) (next : List Module) :
    (check [old] ⟨name,beside after next⟩).reused = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have eq := (reused_iff ..).mp hit
  change beside after next ∈ [old.input] at eq
  simp only [List.mem_singleton,key] at eq
  have mem := (beside_iff before roots m).mpr ⟨present,used⟩
  rw [← eq] at mem
  exact gone ((beside_iff after next m).mp mem).1

inductive Target where
  | modules
  | program

abbrev Sources := List (String × String)

def plan (target : Target) (files : Sources) : Err (List Job) := do
  let all := (← files.mapM fun (path,text) => parse path text).flatten
  match target with
  | .modules =>
    let c ← Choose.choose all
    let selected := c.program.map fun m => Job.mk m.name (beside c.program [m])
    -- Unselected alternatives have their own scopes. Never combine two
    -- implementations of one Spec into a single input.
    let _ : DecidableEq (List Module) := sameInput
    let others := (c.others.filter fun ms => !selected.any fun j => decide (j.input = ms)).map fun ms =>
      Job.mk (", ".intercalate ((ms.filter (·.of.isSome)).map Module.name)) ms
    return selected ++ others
  | .program => return [⟨"program",← Choose.decided all⟩]

def recheck (old : History) (files : Sources) (target := Target.modules) : Err (List Report) :=
  (plan target files).map (update old)

/-- Keep the previous cache while the user is in the middle of a syntax
or selection error. A successful plan replaces it, dropping removed jobs.
Use a separate state per target when requesting both kinds of checks. -/
def step (files : Sources) (target := Target.modules) : StateM History (Err (List Report)) :=
  fun old => match recheck old files target with
    | .error msg => (.error msg,old)
    | .ok rs => (.ok rs,rs.map Report.judgment)

theorem step_result (files : Sources) (target : Target) (old : History) :
    (step files target old).1 = recheck old files target := by
  unfold step
  cases recheck old files target <;> rfl

/-- Independent jobs certify only their own inputs. Use the program
target to check the entire selected program. -/
theorem recheck_eq (old : History) (files : Sources) (target : Target) :
    (recheck old files target).map (List.map fun r => (r.name,r.judgment.result)) =
    (plan target files).map (List.map fun j => (j.name,accept j.input)) := by
  unfold recheck
  cases plan target files with
  | error => rfl
  | ok jobs => exact congrArg Except.ok (update_eq old jobs)

theorem approved_iff (s : Check) (b : Built) :
    s.result = .ok b ↔ Approved build s.input b := by
  have eq : s.result = accept s.input := s.valid.symm
  rw [eq, ← certify_iff]
  unfold accept
  cases certify build s.input <;> simp [Except.map]

/-- Hand a verified result back to existing consumers without a second
build or a second Reread pass. -/
def Judgment.checked (s : Check) : Err (CheckedWorld build s.input) :=
  match h : s.result with
  | .error msg => .error msg
  | .ok b => .ok (release ⟨b,(approved_iff s b).mp h⟩)

#print axioms invalidate
#print axioms recheck_eq
#print axioms approved_iff
end Surface.Recheck
