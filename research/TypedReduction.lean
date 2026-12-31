import Yuta.Kernel.Inversion
import Yuta.Kernel.SignatureTransport
import research.EliminationUsage

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term
section
variable {d : Env} {g : Ctx} {a b t u : Expr}

theorem _root_.Yuta.Typing.Retypes.listedMaps {h} (w : Yuta.Typing.Retypes g h) :
    Maps d Expr.var g h :=
  w.images

theorem retype (sig : Signature d) {h} (w : Yuta.Typing.Retypes g h)
    (j : TypesWith Listed (asSig d) g t u) : TypesWith Listed (asSig d) h t u :=
  (Sends.unit sig).links.retype sig.tidy w j

theorem changeDomain (sig : Signature d) {m} (p : Join a b)
    (j : TypesWith Listed (asSig d) (⟨m,a⟩::g) t u) : TypesWith Listed (asSig d) (⟨m,b⟩::g) t u :=
  retype sig (.cons .refl p) j

end

variable {d : Env} {g : Ctx} {key : String} {m m' : Expr}

theorem scopePar {row bits s} (loc : LocalRow key row) (h : branchScope key row bits m = .ok s)
    (p : Par m m') (j) : ∃ r, branchScope key row bits m' = .ok r ∧
      Par (s.expected key j row m) (r.expected key j row m') := by
  obtain ⟨w,scope,_⟩ := Yuta.Typing.scopeTransport (qs' := []) (m' := .var 0) (Yuta.Typing.Ordered.scopeZero.mp h)
  have e := Yuta.Typing.Ordered.scopeZero.mpr scope
  obtain ⟨v,a,b⟩ := loc.2.2 _ _ _ e (plug [m]) j
  obtain ⟨r,c,f⟩ := loc.2.2 _ _ _ e (plug [m']) j
  simp only [runVar] at a b c f
  change branchScope key row bits m = .ok v at a
  rw [h] at a; cases a
  refine ⟨r,c,?_⟩
  have k := (Par.same (w.expected key j row (.var 0))).inst (.cons p .nil)
  rw [← runPlug,← runPlug,b,f] at k
  exact k

theorem armType (sc : RowScopes d) {p bs f j xs ty ix arm bits}
    (el : Elimination d g key p m bs f) (subj : TypesWith Listed (asSig d) g (.intro key j xs) ty)
    (v : Join ty (.fam key ix)) (a : bs[j]? = some arm) (r : p[j]? = some bits) :
    TypesWith Listed (asSig d) g (apps arm (inputs key p m bs xs bits)) (apps m (ix ++ [.intro key j xs])) := by
  obtain ⟨_,row,found,tag,args,h⟩ := subj.shape
  rw [el.found] at found; cases found
  have z : f.rows.zipIdx[j]? = some (row,j) := by simp [tag]
  obtain ⟨_,scope,fn⟩ := selected el.methods (List.mem_of_getElem? (zipAt z (zipAt r a)))
  obtain ⟨fields,closed⟩ := sc _ _ el.found row (List.mem_of_getElem? tag)
  apply (applyArm el scope fields closed args fn).conv
  unfold apps; rw [List.foldl_append,List.foldl_append]
  exact ((h.trans v).fam m).app (.refl _)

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
