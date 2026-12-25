import YutaLink.Case

namespace FrameReview
open YutaCore YutaUsage ModuleBoundary

private theorem noneLeft (x : Vec Q n) (h : total x = 0) (i : Fin n) : x i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [total] at h
    have z : ∀ a b : Q, a + b = 0 → a = 0 ∧ b = 0 := by intro a b; cases a <;> cases b <;> decide
    obtain ⟨l,r⟩ := z _ _ h
    cases i using Fin.cases with
    | zero => exact l
    | succ j => exact ih _ r j

theorem single (x : Vec Q n) (h : total x = 1) :
    ∃ j, x j = 1 ∧ ∀ k, k ≠ j → x k = 0 := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [total] at h
    have z : ∀ a b : Q, a + b = 1 → a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 := by intro a b; cases a <;> cases b <;> decide
    rcases z _ _ h with ⟨l,r⟩|⟨l,r⟩
    · refine ⟨0,l,?_⟩
      intro k ne
      cases k using Fin.cases with
      | zero => contradiction
      | succ j => exact noneLeft _ r j
    · obtain ⟨j,e,u⟩ := ih _ r
      refine ⟨j.succ,e,?_⟩
      intro k ne
      cases k using Fin.cases with
      | zero => exact l
      | succ i => exact u i (fun eq => ne (congrArg Fin.succ eq))

-- Static contribution to strict preparation, including captures held for later.
def charge {I J : Interface} (f : Component I J) (i : Fin I.n) (j : Fin J.n) :=
  ((f.plan j).demand i).get 1 * (ceiling J j).get 1

theorem destination {I J : Interface} (f : Component I J) (i : Fin I.n)
    (lin : modes I.ctx i = .pass .linear) :
    ∃ j, modes J.ctx j = .pass .linear ∧ ((f.plan j).demand i).get 1 = 1 ∧
      ∀ k, k ≠ j → charge f i k = 0 := by
  have h := f.safe (ceiling J) (fun _ k => ⟨bounds _ k,Nat.le_refl _⟩) i 1
  rw [lin] at h
  have one : total (charge f i) = 1 := by
    unfold act at h
    rw [total_get] at h
    change 1 ≤ rank (total (charge f i)) ∧ rank (total (charge f i)) ≤ 1 at h
    generalize total (charge f i) = a at *
    cases a <;> first | rfl | exact False.elim ((by decide : ¬ _) h)
  obtain ⟨j,e,u⟩ := single _ one
  have mul : ∀ a b : Q, a * b = 1 → a = 1 ∧ b = 1 := by intro a b; cases a <;> cases b <;> decide
  obtain ⟨l,r⟩ := mul _ _ e
  refine ⟨j,?_,l,u⟩
  change (modes J.ctx j).weight.get 1 = 1 at r
  generalize modes J.ctx j = b at *
  cases b with
  | index => contradiction
  | pass p => cases p <;> first | rfl | contradiction

-- Only live columns are evaluated by Case.load. Their unweighted
-- demand is zero everywhere else, including reusable outputs.
theorem liveDestination {I J : Interface} (f : Component I J) (i : Fin I.n)
    (lin : modes I.ctx i = .pass .linear) :
    ∃ j, modes J.ctx j = .pass .linear ∧ ((f.plan j).demand i).get 1 = 1 ∧
      ∀ k, k ≠ j → (modes J.ctx k).live = true → ((f.plan k).demand i).get 1 = 0 := by
  obtain ⟨j,h,d,u⟩ := destination f i lin
  refine ⟨j,h,d,?_⟩
  intro k ne on
  have e := u k ne
  change ((f.plan k).demand i).get 1 * (modes J.ctx k).weight.get 1 = 0 at e
  generalize modes J.ctx k = b at *
  generalize ((f.plan k).demand i).get 1 = q at *
  cases b with
  | index => contradiction
  | pass p => cases p <;> cases q <;> first | rfl | contradiction

end FrameReview
