import research.B53.Certificate
import research.B53.Thread
import research.B53.Extension

namespace B53.Replay
open Certificate YutaRun.Direct
variable {k : Key} {p : Routes}

-- The only authority for declaration identity and traversal is local.
-- A bad intermediate plan is rejected before it can be hidden by dead code.
def replay (ds : List Decl) (g : Scope n) (k : Key) (p : Routes) (a : Raw k)
    (M : Term n) (bs : Tag k.decl → Term n) (x : Term n) : B53.E (Info n) := do
  let plan ← receive k p a
  infer ds true g (instantiate plan M bs x)

theorem replay_eq (ds : List Decl) (g : Scope n) (a : Raw k)
    (M : Term n) (bs : Tag k.decl → Term n) (x : Term n) :
    replay ds g k p a M bs x =
      if ∀ j, a j = ops k p j then infer ds true g (.elim k (canonical k p) M bs x)
      else .error "bad plan" := by
  by_cases h : Valid k p a
  · rw [ite_eq_left (congrFun ((exactPlan _).mp h))]
    unfold replay receive
    rw [dite_eq_left h]
    exact Certificate.checked ⟨a,h⟩ ds g M bs x true
  · rw [ite_eq_right (fun e => h ((exactPlan _).mpr (funext e)))]
    unfold replay receive
    rw [dite_eq_right h]
    rfl

theorem budget (a : Plan k p) (c : Tag k.decl → YutaUsage.Q)
    (seed : InductiveReview.Tree k.decl α) (v : α) :
    grade k (routes a) c = 1 ↔ ∀ t : InductiveReview.Tree k.decl α,
      B52.cost (policy k p) (count ∘ c) t = 1 := by
  rw [← one_iff k p c seed v,routes, (exactPlan _).mp a.property]
  have eq : B52.Balanced (policy k (canonical k p)) (count ∘ c) 1 ↔
      B52.Balanced (policy k p) (count ∘ c) 1 := by
    unfold B52.Balanced
    have e (j : Tag k.decl) : B52.plan (policy k (canonical k p)) j =
        B52.plan (policy k p) j := canonical_ops k p j
    simp only [e]
  change grade k (canonical k p) c = 1 ↔ _
  simp only [grade,eq]

open Examples
def test : B53.E Unit := do
  let b := Examples.both (zero (n := 0)) (.lam .once lin N (.var 0))
  let submit := fun ds a => replay ds empty natK [] a (constM natK N) b zero
  let good := ops natK []
  let bad := ops natK recN
  let result ← submit [natK.decl] good
  unless (← quoteData 16 (← B53.run 16 [] result.code)) == zero do throw "result"
  -- Only Succ was corrupted, and the input is Zero.
  match submit [natK.decl] bad with
  | .error "bad plan" => pure ()
  | _ => throw "dead arm"
  match submit [Tests.Direct.listD] good with
  | .error "unknown family" => pure ()
  | _ => throw "foreign table"

#eval test
#guard test.isOk
end B53.Replay
