import research.ExecutionSafety
import research.EnvironmentNormalization
import research.ResourceReduction
namespace Yuta.ProjectChecking
open Yuta.Term Yuta.Metatheory

-- The checker treats global bodies as opaque after auditing the table.
-- Slots, types, modes and the family/data registries remain significant.
def entryKey (e : Entry) := (e.name,e.binding)

structure SameInterface (d e : Env) : Prop where
  families : d.families = e.families
  data : d.data = e.data
  slots : d.globals.map entryKey = e.globals.map entryKey

variable {d e : Env}

theorem SameInterface.bindings (h : SameInterface d e) :
    d.globals.map Entry.binding = e.globals.map Entry.binding := by
  have k := congrArg (List.map Prod.snd) h.slots
  rw [List.map_map,List.map_map] at k
  exact k

private def lookup (key : String) (es : List Entry) (i : Nat) :=
  ((es.zipIdx i).find? (fun (a,_) => a.name == key)).map fun (a,j) => (a.binding,j)

private theorem sameLookup (key : String) {xs ys : List Entry}
    (h : xs.map entryKey = ys.map entryKey) (i : Nat) :
    lookup key xs i = lookup key ys i := by
  induction xs generalizing ys i with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,entryKey,Prod.mk.injEq] at h
      have tail := ih h.2 (i+1)
      unfold lookup at tail ⊢
      simp only [List.zipIdx_cons,List.find?_cons,h.1.1]
      split
      · simp [h.1.2]
      · exact tail

theorem SameInterface.inference (h : SameInterface d e) (n : Nat) :
    infer d n = infer e n := by
  induction n with
  | zero => funext a g t; rfl
  | succ n ih =>
    funext a g t
    cases t <;> rw [infer.eq_def,infer.eq_def] <;>
      simp only [ih,family,h.families,h.data,h.bindings]
    case global key =>
      have eq := sameLookup key h.slots 0
      unfold lookup at eq
      cases l : d.globals.zipIdx.find? (fun (a,_) => a.name == key) <;>
        cases r : e.globals.zipIdx.find? (fun (a,_) => a.name == key) <;>
        simp only [l,r,Option.map_none,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq ⊢
      all_goals first | contradiction | rfl | rw [eq.1,eq.2]

-- Compare only after both tables have independently passed the audit.
variable (h : SameInterface d e) (old : d.audit true = .ok ()) (fresh : e.audit true = .ok ())
include h old fresh

theorem SameInterface.form (q : Request) : q.form d true = q.form e true := by
  unfold Request.form
  simp only [old,fresh,h.inference,h.data]

theorem SameInterface.measure (q : Request) (n : Nat) (t : Expr) :
    q.measureAt n d t true = q.measureAt n e t true := by
  unfold Request.measureAt
  rw [h.form old fresh,h.inference]

theorem SameInterface.measureAll (g : Ctx) (n : Nat) (ps : List Part) (u : Uses) :
    measureParts n d g true u ps = measureParts n e g true u ps := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih =>
    simp only [measureParts,h.measure old fresh,ih]

def finish (frame : Ctx) (empty : Bool) (m : E Uses) : E (Budgeted frame) := do
  if empty then throw "empty batch"
  let total ← m
  if ok : ∀ i : Fin frame.length, YutaUsage.Fits (frame.get i).mode (total i.val) then
    return ⟨total,ok⟩
  throw "binder usage"

omit h old fresh in
theorem finishEq (env : Env) (g : Ctx) (n : Nat) (ps : List Part) :
    batchAt n env g ps true =
      finish (resources env g) ps.isEmpty (measureParts n env g true zero ps) := rfl

theorem SameInterface.batch (g : Ctx) (ps : List Part) (n : Nat) :
    discard (batchAt n d g ps true) = discard (batchAt n e g ps true) := by
  rw [finishEq,finishEq,h.measureAll old fresh]
  unfold resources
  rw [h.bindings]

theorem SameInterface.inspect (q : Request) (t : Expr) :
    q.check d t = q.check e t := by
  exact h.batch old fresh q.ctx [⟨q.expected,t⟩] limit

-- A new proof of check success with the very same term, no target check.
def replayOpaque {q : Request} (s : Solution d q) : Solution e q :=
  ⟨s.val, (h.inspect old fresh q s.val).symm.trans s.property⟩

#print axioms SameInterface.inspect
#print axioms replayOpaque
end Yuta.ProjectChecking
