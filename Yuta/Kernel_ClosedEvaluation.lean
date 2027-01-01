import Yuta.Kernel_FamilyTranslation
import Yuta.Kernel_Payload
import Yuta.Kernel_NormalForm

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Metatheory
open Yuta.Term

namespace Delta
variable {d : Env}

theorem auditedExpansion (ok : d.audit true = .ok ()) {g t a} (j : TypesWith Listed (asSig d) g t a) :
    TypesWith Listed (asSig {d with globals := []}) (g.map (onBinding (definitions d)))
      (expanded d t) (expanded d a) := by
  have sig := signature (scopedWithoutGlobals (Env.auditScoped ok))
  have clean : ∀ ds key f, family d key = .ok f → cleanFamily ds key f :=
    fun ds _ _ found => familyClean ok found ds
  have images := globalImages (d := d) (familyPrefix ok) (by
    intro es ds cl im t a h
    exact translate cl im sig (clean ds) h)
  exact translate (audit ok) images sig (clean _) j

/-- Definitions may occur in the context, subject and result type. -/
theorem _root_.Yuta.Typing.TypesWith.expand {d : Env} {g t a} (j : TypesWith Listed (asSig d) g t a) (ok : d.audit true = .ok ()) :
    Yuta.Typing.Types (Yuta.Typing.Ordered.signature d.families) (g.map (Delta.onBinding (definitions d)))
      (expanded d t) (expanded d a) :=
  Yuta.Typing.Ordered.types (d := {d with globals := []}) rfl (Delta.auditedExpansion ok j)

theorem checkedExpansion {q : Request} {t} (h : q.check d t = .ok ()) :
    Yuta.Typing.Types (asSig {d with globals := []}) (q.ctx.map (onBinding (definitions d)))
      (expanded d t) (expanded d q.expected) :=
  (Yuta.Typing.Ordered.listed (checkedType h)).expand (checkedAudit h)

-- No post-check of the expanded source, intermediate terms or result.
theorem expandedMulti {q : Request} {t u} (h : q.check d t = .ok ())
    (p : Star (expanded d t) u) :
    Yuta.Typing.Types (asSig {d with globals := []}) (q.ctx.map (onBinding (definitions d))) u (expanded d q.expected) :=
  Yuta.Typing.Ordered.types (d := {d with globals := []}) rfl
    (multiType (scopedWithoutGlobals (checkedEnv h)) (Yuta.Typing.Ordered.listed (checkedExpansion h)) p)

theorem expandedNorm {q : Request} {t u n} (h : q.check d t = .ok ())
    (p : computeAt n (expanded d t) = .ok u) :
    Yuta.Typing.Types (asSig {d with globals := []}) (q.ctx.map (onBinding (definitions d))) u (expanded d q.expected) :=
  expandedMulti h (Compute.star p)

theorem resultType {q : Request} {t} (r : Result d q t) :
    Yuta.Typing.Types (asSig {d with globals := []}) [] r.term (expanded d q.expected) := by
  have h := expandedMulti r.input r.reached
  rw [r.closed,List.map_nil] at h
  exact h

theorem resultCoherent {q : Request} {t u} (p : Join t u) (r : Result d q t) (s : Result d q u) :
    r.term = s.term := by
  have j := expandJoin (checkedClosed r.input) p
  exact ((r.reached.join.symm.trans j).trans s.reached.join).unique
    r.stable s.stable

theorem observationCoherent {q : Request} {t u} (p : Join t u) (r : Result d q t)
    (s : Result d q u) (k : Nat) :
    Yuta.Observation.payload d k r.term = Yuta.Observation.payload d k s.term := by
  exact congrArg (Yuta.Observation.payload d k) (resultCoherent p r s)

#print axioms auditedExpansion
#print axioms expandedNorm
#print axioms resultType
#print axioms resultCoherent
#print axioms observationCoherent
end Delta

open Compute

theorem resolvedNormal {t} (f : settled t = true) (cl : ∀ ds, expand ds t = t) :
    normal t = true :=
  (normal_iff_settled t).mpr ⟨f,cl⟩

theorem completeForm {n t u} (h : computeAt n t = .ok u) (cl : ∀ ds, expand ds u = u) :
    normal u = true := resolvedNormal (correct h).2 cl

theorem checkedNormal {d q t u n} (h : Request.check q d t = .ok ())
    (e : computeAt n (expanded d t) = .ok u) : normal u = true :=
  completeForm e (Delta.noGlobals (Yuta.Typing.Ordered.listed (Delta.expandedNorm h e)) rfl)

#print axioms checkedNormal
end Yuta.Metatheory
