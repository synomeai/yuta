import Yuta.Ownership_CheckedEmission

namespace AutoRegion.DerivationFold.Tests
open Yuta.Term Yuta.Admission
variable {D : Fams} {S : Scope}

/-- A second implementation uses ordinary checking without cache. -/
def plain (ok : Yuta.Typing.Ready D.sig) : Certified ok (CPS D) (answers D) where
  alg := ⟨fun m t xs _ done =>
    done ((kernel true ok).step m t (fun p x h => xs p x h _ id))⟩
  valid := by
    intro R m t xs ys ih β done
    apply congrArg done
    apply congrArg ((kernel true ok).step m t)
    funext P p x h
    exact ih p x h _ id

theorem switch (ok : Yuta.Typing.Ready D.sig) (t : Expr) {α : Type}
    (finish : Issued D {} t → α) :
    CheckedEmission.issueWith (plain ok) t finish = CheckedEmission.checkWith ok t finish := by
  rw [CheckedEmission.issue_eq,CheckedEmission.checkWith_eq]

/-- The exact same checks and bills admit different annotations. -/
def tag (ok : Yuta.Typing.Ready D.sig) (b : Bool) :=
  annotate (A := fun _ _ => Bool) ok (fun _ _ _ _ => b)

theorem tags (ok : Yuta.Typing.Ready D.sig) (p : Known D S) (x : Expr) :
    (fold (tag ok true).alg p x).1 = (fold (tag ok false).alg p x).1 ∧
    (fold (tag ok true).alg p x).2 ≠ (fold (tag ok false).alg p x).2 := by
  refine ⟨((tag ok true).sound p x).trans ((tag ok false).sound p x).symm,?_⟩
  have l := equation (tag ok true).alg p x
  have r := equation (tag ok false).alg p x
  dsimp only at l r
  rw [l,r]
  exact (by decide : true ≠ false)

private def accepted (x : Expr) : Bool :=
  let d : Surface.Kernel := default
  (CheckedEmission.issueWith (plain d.log.tabled.table.2.ready) x (fun _ => ())).toOption.isSome

#guard !(accepted (.var 0))
#guard accepted (.univ 0)
#print axioms fusion_iff
#print axioms Certified.sound
#print axioms switch
#print axioms tags
end AutoRegion.DerivationFold.Tests
