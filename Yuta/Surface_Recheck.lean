import Yuta.Surface_Dependencies
import Yuta.Surface_Versions
import Yuta.Surface_Choose
import Yuta.Surface_SyntaxEq

/-! Incremental checks of open modules and selected programs. Recompute the
dependency closure on the *new* graph, then compare the actual inputs to
certify. A hit keeps both the checked world and its approval proof. -/
namespace Surface.Recheck

-- Spec.same deliberately ignores positions. Reusing diagnostics or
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
local instance : DecidableEq Spec := by
  intro x y; cases x; cases y; simp only [Spec.mk.injEq]; infer_instance

/-- Open dependencies stop at a Spec, except when an implementation is
explicitly imported. Its peers must then be included, just as in splitting. -/
def edges (all : List Spec) (x : String) :=
  importsOf all x ++
    match (all.find? (·.name == x)).bind (·.of) with
    | none => []
    | some s => (all.filter (·.of == some s)).map (·.name)

theorem beside_iff (all roots : List Spec) (m : Spec) :
    m ∈ beside all roots ↔ m ∈ all ∧
      Names.Reach (edges all) (roots.map Spec.name) (all.map Spec.name) m.name := by
  rw [← Names.walk_iff]
  unfold beside
  simp only [List.mem_filter,List.contains_iff_mem]
  rfl

/-- Start with the first judgment. Every further step is substitution. -/
def attach (first : Bool) (b : World) (out : World) : Err World :=
  if first then .ok b
  else (out.substitute b.core).map Linking.out

/-- Specification of a fresh link, newest declaration first. -/
def linked : List (List Spec) → Err World
  | [] => .ok {}
  | ms::rest => do
    let out ← linked rest
    attach rest.isEmpty (← accept ms) out

/-- Every reusable result is indexed by the evaluation it reproduces.
A check may fail. A composed prefix must have an actual output world. -/
structure Judgment {I V : Type} (run : I → Err World) (inject : V → Err World) where
  input : I
  result : V
  valid : run input = inject result

/-- The same exact-input rule applies to a declaration and to a prefix.
No evidence is recomputed or cast across an unequal input. -/
def Judgment.reuse {I V} {run : I → Err World} {inject : V → Err World}
    [DecidableEq I] (j : Judgment run inject) (input : I) :
    Option {d : Judgment run inject // d.input = input} :=
  if h : j.input = input then some ⟨j,h⟩ else none

theorem Judgment.agree {I V} {run : I → Err World} {inject : V → Err World}
    (a b : Judgment run inject) (same : a.input = b.input) :
    inject a.result = inject b.result := by
  rw [← a.valid, ← b.valid, same]

abbrev Check := Judgment accept id
abbrev Chain := Judgment linked Except.ok
abbrev Event := DerivationStep World Check Chain
abbrev History := List Event

def checks (history : History) : List Check :=
  history.filterMap fun | .checked c => some c | _ => none

def chains (history : History) : List Chain :=
  history.filterMap fun | .composed c => some c | _ => none

def premises (history : History) := history.filterMap DerivationStep.premise?

/-- Only the replay premises of this build are embedded. Its previous
session is never captured by a new cache entry. -/
def worldSteps (w : World) : History := w.history.map DerivationStep.embed

@[simp] theorem premises_world (w : World) : premises (worldSteps w) = w.history := by
  unfold premises worldSteps
  induction w.history with
  | nil => rfl
  | cons e es ih => simp [ih]

/-- Exact equality, including diagnostic positions, for link checkpoints. -/
def sameInput (a b : List Spec) : Decidable (a = b) := inferInstance

def find (ms : List Spec) : History → Option {s : Check // s.input = ms}
  | [] => none
  | .checked s :: ss => s.reuse ms <|> find ms ss
  | _ :: ss => find ms ss

theorem find_iff (ms : List Spec) (old : History) :
    (find ms old).isSome = true ↔ ms ∈ (checks old).map Judgment.input := by
  induction old with
  | nil => simp [find,checks]
  | cons e ss ih =>
    cases e with
    | checked s =>
      change _ ↔ ms ∈ (s :: checks ss).map Judgment.input
      by_cases h : s.input = ms
      · simp [find,Judgment.reuse,h]
      · simp [find,Judgment.reuse,h,ih,Ne.symm h]
    | _ => exact ih

structure Job where
  name : String
  input : List Spec

structure Report where
  name : String
  judgment : Check
  reused : Bool

def Report.event (r : Report) : Event := .checked r.judgment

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
    (check old j).reused = true ↔ j.input ∈ (checks old).map Judgment.input := by
  rw [← find_iff]
  unfold check
  cases find j.input old <;> rfl

/-- This also reuses equal inputs within the same batch, e.g. mutually
importing modules. The returned cache needs no entries for deleted jobs. -/
def update (run : History → Job → Report) (old : History) : List Job → List Report
  | [] => []
  | j::js =>
    let r := run old j
    r :: update run (r.event::old) js

/-- Reuse flags can vary with history. Any observation invariant under
a single cache lookup is invariant under the growing cache of a batch. -/
theorem update_map {run : History → Job → Report} (observe : Report → α) (answer : Job → α)
    (h : ∀ old j, observe (run old j) = answer j) (old : History) (jobs : List Job) :
    (update run old jobs).map observe = jobs.map answer := by
  induction jobs generalizing old with
  | nil => rfl
  | cons j js ih => simp only [update,List.map_cons,h,ih]

theorem update_eq (old : History) (jobs : List Job) :
    (update check old jobs).map (fun r => (r.name,r.judgment.result)) =
      jobs.map (fun j => (j.name,accept j.input)) := by
  apply update_map
  intro hist j
  simp only [check_eq]
  unfold check; split <;> rfl

/-- A change to a reached module cannot hit its former entry if the
old declaration has disappeared from the new dependency closure. -/
theorem invalidate {before after roots : List Spec} {m : Spec} (name : String)
    (old : Check) (key : old.input = beside before roots)
    (present : m ∈ before)
    (used : Names.Reach (edges before) (roots.map Spec.name) (before.map Spec.name) m.name)
    (gone : m ∉ after) (next : List Spec) :
    (check [.checked old] ⟨name,beside after next⟩).reused = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have eq := (reused_iff ..).mp hit
  change beside after next ∈ [old.input] at eq
  simp only [List.mem_singleton,key] at eq
  have mem := (beside_iff before roots m).mpr ⟨present,used⟩
  rw [← eq] at mem
  exact gone ((beside_iff after next m).mp mem).1

/-- An editor may ask for independent judgments inside open Specs.
These reports certify their own inputs only. A whole program still goes
through the ordinary link, completeness check and rereading pass. -/
structure Boundary where
  source : List (String × Resolved)
  kernel : List (String × List String)

def Boundary.next (b : Boundary) (k : String) : List String :=
  ((b.source.lookup k).map (·.item.uses)).getD [] ++ (b.kernel.lookup k).getD []

def Boundary.retain (b : Boundary) (roots : List String) :=
  Names.walk b.next roots (b.source.map Prod.fst)

theorem Boundary.exact (b : Boundary) (roots : List String) (k : String) :
    k ∈ b.retain roots ↔ Names.Reach b.next roots (b.source.map Prod.fst) k :=
  Names.walk_iff ..

theorem Boundary.least (b : Boundary) (roots keep : List String)
    (start : ∀ x ∈ roots, x ∈ b.source.map Prod.fst → x ∈ keep)
    (closed : ∀ x ∈ keep, ∀ y ∈ b.next x, y ∈ b.source.map Prod.fst → y ∈ keep) :
    b.retain roots ⊆ keep :=
  fun _ h => Names.least b.next roots _ (· ∈ keep) start closed _ h

/-- Index previous open judgments once per batch. Never carry a
linked implementation into the view of an abstract client. -/
abbrev Traces := List (String × Resolved × List String)

def traces (old : History) : Traces := Id.run do
  let mut out : Traces := []
  for judgment in checks old do
    if judgment.input.any (·.of.isSome) then continue
    let .ok built := judgment.result | continue
    for (k,r) in meant judgment.input do
      if out.any (fun e => e.1 == k && e.2.1.item.same r.item) then continue
      if let some deps := built.core.env.readInputs? k Inputs.direct then
        out := (k,r,deps) :: out
  return out

/-- Keep all new resolved references, including constructors and names
erased by placement. A previous kernel trace may only add edges for a
still matching declaration. It never licenses a cache hit by itself. -/
def boundary (previous : Traces) (ms : List Spec) : Boundary :=
  let source := meant ms
  let extra := previous.filterMap fun (k,r,deps) =>
    if (source.lookup k).any (·.item.same r.item) then some (k,deps) else none
  ⟨source,extra⟩

private def restrict (ms : List Spec) (keys : List String) :=
  ms.map fun (m : Spec) => {m with items := m.items.filter fun (i : Item) =>
    (i matches .use ..) || keys.contains (m.name ++ "." ++ i.name)}

/-- Validate the entire new namespace before dropping anything. Re-resolve
the retained declarations afterwards. If a binding changes, check the
original unit instead. Fillers and their evidence stay together. -/
def splitJob (previous : Traces) (j : Job) : List Job := Id.run do
  if j.input.any (·.of.isSome) || !(load j.input [] true).isOk then return [j]
  let some home := j.input.find? (·.name == j.name) | return [j]
  let roots := keysOf [home]
  if roots.isEmpty then return [j]
  let b := boundary previous j.input
  return roots.map fun k =>
    let kept := b.retain [k]
    let ms := restrict j.input kept
    let after := meant ms
    let stable := kept.all fun name => (b.source.lookup name).any fun before =>
      (after.lookup name).any (·.item.same before.item)
    ⟨k,if stable then ms else j.input⟩

/-- An editor checks each module against its open imports. A caller
asking for a linked program must check the selection as a whole. -/
inductive Target where
  | modules
  | declarations
  | program

abbrev Sources := List (String × String)

def Sources.parseAll (files : Sources) : Err (List Spec) := do
  return (← files.mapM fun (path,text) => parse path text).flatten

def Job.alternative (ms : List Spec) : Job :=
  ⟨", ".intercalate ((ms.filter (·.of.isSome)).map Spec.name),ms⟩

def plan (target : Target) (files : Sources) (old : History := []) : Err (List Job) := do
  let all ← files.parseAll
  match target with
  | .modules | .declarations =>
    let c ← Choose.choose all
    let selected := c.program.map fun m => Job.mk m.name (Choose.scope c.program [m.name])
    -- Unselected alternatives have their own scopes. Never combine two
    -- implementations of one Spec into a single input.
    let _ : DecidableEq (List Spec) := sameInput
    let others := (c.others.filter fun ms => !selected.any fun j => decide (j.input = ms)).map Job.alternative
    let jobs := selected ++ others
    if target matches .declarations then
      return jobs.flatMap (splitJob (traces old))
    return jobs
  | .program => return [⟨"program",← Choose.decided all⟩]

def recheck (old : History) (files : Sources) (target := Target.modules) : Err (List Report) :=
  (plan target files old).map (update check old)

/-- Keep the previous cache while the user is in the middle of a syntax
or selection error. A successful plan replaces it, dropping removed jobs.
Use a separate state per target when requesting both kinds of checks. -/
def step (files : Sources) (target := Target.modules) : StateM History (Err (List Report)) :=
  fun old => match recheck old files target with
    | .error msg => (.error msg,old)
    | .ok rs => (.ok rs,rs.map Report.event)

theorem step_result (files : Sources) (target : Target) (old : History) :
    (step files target old).1 = recheck old files target := by
  unfold step
  cases recheck old files target <;> rfl

/-- Equality with a fresh check of each planned input. For declarations
the plan can include extra edges from old traces. It does not certify a
whole program by combining independently checked fragments.
A hit returns exactly its world or its error, not only the same verdict. -/
theorem recheck_eq (old : History) (files : Sources) (target : Target) :
    (recheck old files target).map (List.map fun r => (r.name,r.judgment.result)) =
    (plan target files old).map (List.map fun j => (j.name,accept j.input)) := by
  unfold recheck
  cases plan target files old with
  | error => rfl
  | ok jobs => exact congrArg Except.ok (update_eq old jobs)

theorem approved_iff (s : Check) (b : World) :
    s.result = .ok b ↔ Approved build s.input b := by
  rw [show s.result = accept s.input from s.valid.symm, accept_iff]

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
