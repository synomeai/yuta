import Yuta.Kernel_Inversion
import Yuta.Kernel_SignatureTransport
import Yuta.Kernel_EliminationUsage

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term
variable {d : Env} {g : Ctx} {key : String} {m m' : Expr}

theorem scopePar {row bits s} (loc : rowClosed row = true ∧ scopedTel 0 (row.fields.map (Field.binding key)) = true) (h : branchScope key row bits m = .ok s)
    (p : Par m m') (j) : ∃ r, branchScope key row bits m' = .ok r ∧
      Par (s.expected key j row m) (r.expected key j row m') := by
  obtain ⟨w,scope,_⟩ := Yuta.Typing.scopeTransport (qs' := []) (m' := .var 0) (Yuta.Typing.Ordered.scopeZero.mp h)
  have e := Yuta.Typing.Ordered.scopeZero.mpr scope
  obtain ⟨v,a,b⟩ := runBranch loc e (plug [m]) j
  obtain ⟨r,c,f⟩ := runBranch loc e (plug [m']) j
  simp only [runVar] at a b c f
  change branchScope key row bits m = .ok v at a
  rw [h] at a; cases a
  refine ⟨r,c,?_⟩
  have k := (Par.same (w.expected key j row (.var 0))).inst (.cons p .nil)
  rw [← runPlug,← runPlug,b,f] at k
  exact k

theorem parallelType (ok : d.scoped = true) {t a} (j : TypesWith Listed (asSig d) g t a) {u} (p : Par t u) :
    TypesWith Listed (asSig d) g u a :=
  (Sends.unit (signature ok)).links.parallelType (signature ok).tidy j p

theorem multiType (ok : d.scoped = true) {t a u} (j : TypesWith Listed (asSig d) g t a) (p : Star t u) :
    TypesWith Listed (asSig d) g u a :=
  (Sends.unit (signature ok)).links.multiType (signature ok).tidy j p

theorem checkedMulti {q : Request} {t u} (h : q.check d t = .ok ()) (p : Star t u) :
    Yuta.Typing.Types (asSig d) q.ctx u q.expected :=
  Yuta.Typing.multiType (signature (checkedEnv h)).tidy (checkedType h) p

-- Only the expanded source is checked here. The target check in Replay
-- remains useful for its independent usage and implementation checks.
theorem replayDerivation {d a t} (x : Replay d a t) :
    Yuta.Typing.Types (asSig {d with globals := []}) [] x.term (expanded d a) :=
  checkedMulti x.original x.reached

theorem checkedNorm {d q t u n} (ok : Request.check q d t = .ok ()) (runOk : computeAt n t = .ok u) :
    Yuta.Typing.Types (asSig d) q.ctx u q.expected := checkedMulti ok (Compute.star runOk)

#print axioms checkedMulti
#print axioms checkedNorm
#print axioms replayDerivation
end Yuta.Metatheory
