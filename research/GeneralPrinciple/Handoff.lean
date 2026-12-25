import Tests.UKHandoff
import research.GeneralPrinciple.General

namespace General.Bridge
open UKModel.Handoff UK2

def verdict (i : Inspect) (g fields : Ctx) (args : List Expr) :=
  (UK35.finish g false (checkArgs i true fields args)).isOk

-- Errors are represented by a constantly rejecting future.
def profile (i : Inspect) (g : Ctx) (r : E State) (ys : List Expr) : Bool :=
  (do settle i g (← r) ys : E _).isOk

theorem exactProfile (i : Inspect) (g fields : Ctx) (chunks : List (List Expr)) :
    profile i g (run i (start fields) chunks) =
      row (verdict i g fields) chunks.flatten :=
  funext (executable i g fields chunks)

theorem canForget (i : Inspect) (g fields : Ctx) {S : Type}
    (q : List (List Expr) → S) :
    Safe (fun cs => profile i g (run i (start fields) cs)) q ↔
    ∀ a b, q a = q b → ∀ ys, verdict i g fields (a.flatten ++ ys) =
      verdict i g fields (b.flatten ++ ys) := by
  simp only [Safe,exactProfile,funext_iff,row]

theorem extend (i : Inspect) (g fields : Ctx) (a b extra : List (List Expr))
    (h : profile i g (run i (start fields) a) = profile i g (run i (start fields) b)) :
    profile i g (run i (start fields) (a ++ extra)) =
      profile i g (run i (start fields) (b ++ extra)) := by
  simp only [exactProfile,List.flatten_append] at h ⊢
  rw [residual,residual (verdict i g fields) b.flatten,h]

#print axioms exactProfile
#print axioms canForget
#print axioms extend
end General.Bridge
