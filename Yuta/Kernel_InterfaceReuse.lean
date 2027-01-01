import Yuta.Kernel_IndependentEntries
import Yuta.Kernel_BatchDischarge
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

namespace Yuta.ProjectChecking
open Yuta.Term Yuta.Metatheory

-- Structural references include annotations, motives and all alternatives.
-- Compare the *expanded* images, so a change behind a helper is visible.
open Yuta.Term.Incremental (refs)

variable {d e : Env} {t : Expr}

def current (d e : Env) (t : Expr) :=
  (refs t).all fun k => expanded d (.global k) == expanded e (.global k)

theorem currentSound (h : current d e t = true) : expanded d t = expanded e t := by
  unfold expanded
  induction t using Expr.rec
    (motive_2 := fun xs => ((xs.map refs).flatten.all fun k =>
        expanded d (.global k) == expanded e (.global k)) = true →
      xs.map (expand (definitions d)) = xs.map (expand (definitions e))) with
  | global k => simpa [current,refs,expanded] using h
  | nil => rfl
  | cons _ _ l r =>
    rename_i p
    simp only [List.map_cons,List.flatten_cons,List.all_append,Bool.and_eq_true] at p
    rw [List.map_cons,List.map_cons,l p.1,r p.2]
  | var | univ => simp [expand]
  | pi _ _ _ _ l r | lam _ _ _ _ l r | sigma _ _ _ _ l r | app _ _ l r =>
    simp only [current,refs,List.all_append,Bool.and_eq_true] at h
    simp only [expand,l h.1,r h.2]
  | pack _ _ _ l r s | split _ _ _ l r s | elim _ _ _ _ _ l r s =>
    simp only [current,refs,List.all_append,Bool.and_eq_true] at h
    simp only [expand,l h.1.1,r h.1.2,s h.2]
  | intro _ _ _ l | fam _ _ l =>
    simp only [current,refs] at h
    simp only [expand,l h]

theorem sameGenerator (h : d.families = e.families) (n : Nat) :
    Dynamic.gen d n = Dynamic.gen e n := by
  induction n with
  | zero => funext g t; rfl
  | succ n ih =>
    funext g t
    cases t <;> try rfl
    case app f x => cases f <;> try rfl
                    simp only [Dynamic.gen,ih]
    case split x m t =>
      cases x <;> try rfl
      case pack a x y => cases a <;> try rfl
                         simp only [Dynamic.gen,ih]
    case pack a x y => cases a <;> try rfl
                       simp only [Dynamic.gen,ih]
    case intro => simp only [Dynamic.gen,ih,family,h]

theorem sameProjection (h : d.families = e.families) (n : Nat) :
    Yuta.Observation.payload d n = Yuta.Observation.payload e n := by
  induction n with
  | zero => funext t; rfl
  | succ n ih =>
    funext t
    rw [Yuta.Observation.payload.eq_def,Yuta.Observation.payload.eq_def]
    simp only [ih,family,h]

variable {a : Expr} {m n : Nat}

-- An in-memory artifact carries both the checked source and the connection
-- to the generated code. An untrusted serialized blob has neither proof.
structure Artifact (d : Env) (a t : Expr) (m : Nat) where
  source : Request.check ⟨[],a⟩ d t = .ok ()
  block : Dynamic.Block
  generated : Dynamic.gen d m [] (expanded d t) = .ok block

def emit (s : Solution d ⟨[],a⟩) (m : Nat) : E (Artifact d a s.val m) :=
  match h : Dynamic.gen d m [] (expanded d s.val) with
  | .error msg => .error msg
  | .ok b => .ok ⟨s.property,b,h⟩

theorem Artifact.full (x : Artifact d a t m) : Dynamic.compile d a t m = .ok x.block :=
  bindOK.mpr ⟨_,x.source,x.generated⟩

def Artifact.rebase (x : Artifact d a t m) (i : SameInterface d e)
    (audit : e.audit true = .ok ()) (deps : current d e t = true) : Artifact e a t m := by
  have old := checkedAudit x.source
  refine ⟨(i.inspect old audit _ t).symm.trans x.source,x.block,?_⟩
  rw [← currentSound deps,← sameGenerator i.families]
  exact x.generated

theorem Artifact.reused (x : Artifact d a t m) (i : SameInterface d e)
    (audit : e.audit true = .ok ()) (deps : current d e t = true) :
    Dynamic.compile e a t m = .ok x.block := (x.rebase i audit deps).full

theorem Artifact.observe (x : Artifact d a t m) {v}
    (ref : Yuta.Observation.observe d a t n = .ok v) :
    Dynamic.execute x.block n = .ok v := Dynamic.executeEq x.full ref

-- A stable term and stable expanded goal also support replay. Proof of
-- applicability of a public law may require *additional* implementation pins.
def reuseReplay (x : Replay d a t) (i : SameInterface d e)
    (deps : current d e t = true) (goal : current d e a = true) : Replay e a t := by
  have env : {d with globals := []} = {e with globals := []} := by
    simp only [i.families,i.data]
  refine ⟨⟨x.term,?_,x.stable⟩,?_,?_⟩
  · rw [← currentSound deps]; exact x.reached
  · rw [← env,← currentSound deps,← currentSound goal]; exact x.original
  · rw [← env,← currentSound goal]; exact x.checked

#print axioms currentSound
#print axioms Artifact.reused
#print axioms Artifact.observe
#print axioms reuseReplay
end Yuta.ProjectChecking

namespace Yuta.ProjectChecking
open Yuta.Term Yuta.Metatheory
local instance : DecidableEq Expr := fun x y => decidable_of_iff (x == y) (Expr.eqb_iff x y)
deriving instance DecidableEq for Binder, Field, Row, Family

def compareTables (d e : Env) : Option (PLift (SameInterface d e)) :=
  if f : d.families = e.families then
    if a : d.data = e.data then
      if g : d.globals.map entryKey = e.globals.map entryKey then some ⟨⟨f,a,g⟩⟩
      else none
    else none
  else none

open Yuta.Term.Incremental (refs)

variable {d e : Env} {a t : Expr} {m : Nat}

-- Keep the indexed source, goal and compiler bound fixed. Misses (including
-- audit failures) use the full path, retaining its precise diagnostic.
def Artifact.hit (x : Artifact d a t m) (e : Env) : Option (Artifact e a t m) := do
  let i ← compareTables d e
  match h : e.audit true with
  | .error _ => none
  | .ok _ =>
    if p : current d e t then some (x.rebase i.down h p)
    else none

def incremental (x : Artifact d a t m) (e : Env) : E Dynamic.Block :=
  match x.hit e with
  | some y => .ok y.block
  | none => Dynamic.compile e a t m

theorem cleanEq (x : Artifact d a t m) (e : Env) :
    incremental x e = Dynamic.compile e a t m := by
  unfold incremental
  split
  · rename_i y _; exact y.full.symm
  · rfl

#print axioms cleanEq
end Yuta.ProjectChecking

namespace Yuta.ProjectChecking
open Yuta.Term Yuta.Metatheory

-- The evaluator budgets may differ. Keep the observation depth fixed.
theorem preservedView {d e a t} (i : SameInterface d e)
    (deps : current d e t = true) (l : Replay d a t) (r : Replay e a t) (k : Nat) :
    Yuta.Observation.payload d k l.term = Yuta.Observation.payload e k r.term := by
  have h : Star (expanded e t) l.term := by
    rw [← currentSound deps]
    exact l.reached
  rw [sameProjection i.families,(confluence h r.reached).unique l.stable r.stable]

#print axioms preservedView
end Yuta.ProjectChecking

namespace Yuta.ProjectChecking
-- Compose the incremental equality and VM correctness for the original
-- closed-term backend. The open-function analogue is Increment.cachedRun.
theorem incrementalVM {d e : Yuta.Term.Env} {a t m b n v}
    (x : Artifact d a t m) (ok : incremental x e = .ok b)
    (ref : Yuta.Observation.observe e a t n = .ok v) : Yuta.Metatheory.Dynamic.execute b n = .ok v := by
  rw [cleanEq] at ok
  exact Yuta.Metatheory.Dynamic.executeEq ok ref
#print axioms incrementalVM
end Yuta.ProjectChecking
