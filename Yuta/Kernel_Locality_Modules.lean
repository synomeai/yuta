import Yuta.Kernel_Locality_Core
import Yuta.Kernel_InterfaceReuse

namespace Locality.Modules
open Yuta.Term Yuta.Metatheory Yuta.ProjectChecking CompositionOrigin.Incidence

inductive Probe where
  | source (q : Request) (t : Expr)
  | code (a t : Expr) (m : Nat) (b : Dynamic.Block)

def test (d : Env) : Probe → Prop
  | .source q t => q.check d t = .ok ()
  | .code a t m b => ∃ x : Artifact d a t m, x.block = b

/-- Only selected compilation units require their expanded image to be
stable. Other clients may still use the entire opaque checking interface. -/
def boundary (keep : Expr → Prop) (d : Env) (p : Probe) :=
  (match p with
   | .source .. => True
   | .code _ t .. => keep t) ∧ test d p

variable {d e : Env} {keep : Expr → Prop}

theorem upgrade (i : SameInterface d e) (audit : e.audit true = .ok ())
    (deps : ∀ t, keep t → expanded d t = expanded e t) :
    le (boundary keep) d e := by
  rintro p ⟨allowed,ok⟩
  refine ⟨allowed,?_⟩
  cases p with
  | source q t =>
    exact (i.inspect (checkedAudit ok) audit q t).symm.trans ok
  | code a t m b =>
    obtain ⟨x,rfl⟩ := ok
    refine ⟨⟨(i.inspect (checkedAudit x.source) audit _ t).symm.trans x.source,x.block,?_⟩,rfl⟩
    rw [← deps t allowed,← sameGenerator i.families]
    exact x.generated

/-- A certificate survives arbitrarily many independently checked upgrades.
No intermediate module needs to be retained by the consumer. -/
theorem reuse {a t : Expr} {m : Nat} (x : Artifact d a t m)
    (stable : le (boundary keep) d e) (selected : keep t) :
    Dynamic.compile e a t m = .ok x.block := by
  obtain ⟨y,eq⟩ := (stable (.code a t m x.block) ⟨selected,x,rfl⟩).2
  rw [← eq]
  exact y.full
end Locality.Modules
