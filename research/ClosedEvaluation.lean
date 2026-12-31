import research.FamilyTranslation
import Yuta.Kernel.Payload

namespace Yuta.Metatheory
open Yuta.Term

namespace Delta
variable {d : Env}

theorem auditedExpansion (ok : d.audit true = .ok ()) {g t a} (j : Judges d g t a) :
    Judges {d with globals := []} (g.map (onBinding (definitions d)))
      (expanded d t) (expanded d a) := by
  have sig := signature (scopedWithoutGlobals (Env.auditScoped ok))
  have clean : ∀ ds key f, family d key = .ok f → cleanFamily ds key f :=
    fun ds _ _ found => familyClean ok found ds
  have images := globalImages (d := d) (familyPrefix ok) (by
    intro es ds cl im t a h
    exact translate cl im sig (clean ds) h)
  exact translate (audit ok) images sig (clean _) j

theorem checkedExpansion {q : Request} {t} (h : q.check d t = .ok ()) :
    Judges {d with globals := []} (q.ctx.map (onBinding (definitions d)))
      (expanded d t) (expanded d q.expected) := by
  exact auditedExpansion (checkedAudit h) (checkedType h)

-- No post-check of the expanded source, intermediate terms or result.
theorem expandedMulti {q : Request} {t u} (h : q.check d t = .ok ())
    (p : Star (expanded d t) u) :
    Judges {d with globals := []} (q.ctx.map (onBinding (definitions d))) u (expanded d q.expected) :=
  multiType (scopedWithoutGlobals (checkedEnv h)) (checkedExpansion h) p

theorem expandedNorm {q : Request} {t u n} (h : q.check d t = .ok ())
    (p : computeAt n (expanded d t) = .ok u) :
    Judges {d with globals := []} (q.ctx.map (onBinding (definitions d))) u (expanded d q.expected) :=
  expandedMulti h (Compute.star p)

theorem resultType {q : Request} {t} (r : Result d q t) :
    Judges {d with globals := []} [] r.term (expanded d q.expected) := by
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
    normal t = true := by
  induction t using Expr.rec
    (motive_2 := fun xs => (xs.map settled).all id = true →
      (∀ ds, xs.map (expand ds) = xs) → (xs.map normal).all id = true) with
  | global k => have := cl [(k,.univ 0)]; simp [expand] at this
  | nil => rfl
  | var | univ => simp [normal]
  | cons =>
    simp only [List.map_cons,List.cons.injEq,forall_and,List.all_cons,id_eq,
      Bool.and_eq_true] at *
    grind
  | _ =>
    simp only [settled,normal,Bool.and_eq_true,expand,Expr.pi.injEq,Expr.lam.injEq,
      Expr.sigma.injEq,Expr.app.injEq,Expr.pack.injEq,Expr.split.injEq,Expr.fam.injEq,
      Expr.intro.injEq,Expr.elim.injEq,forall_and,true_and] at *
    grind

theorem completeForm {n t u} (h : computeAt n t = .ok u) (cl : ∀ ds, expand ds u = u) :
    normal u = true := resolvedNormal (correct h).2 cl

theorem checkedNormal {d q t u n} (h : Request.check q d t = .ok ())
    (e : computeAt n (expanded d t) = .ok u) : normal u = true :=
  completeForm e (Delta.noGlobals (Delta.expandedNorm h e) rfl)

#print axioms checkedNormal
end Yuta.Metatheory
