import UseSplit
import DirectAfterTests

namespace UseSplit.Tests
open UK2 UK3 Param Yuta.Memory
open Generate.Tests (bit bitD)
open Arena.Flow.Tests (invert)

private def decl : Param.Decl := ⟨"Bit",0,some [],⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩⟩
private def sig : Param.Sig := ⟨[decl],[]⟩
private def ctx := [Binder.mk reuse bit]
private def flipped : Tree := .dispatch "Bit" (.var 0)
  (.cons [] [] (.node "Bit" 1 [] .nil) (.cons [] [] (.node "Bit" 0 [] .nil) .nil))

private theorem branches : Bill [([],UK3.zero),([],UK3.zero)] UK3.zero := by
  intro i c
  constructor
  · rintro ⟨p,h⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h
    subst p
    intro _
    rfl
  · intro e
    cases e

private theorem flippedPaid :
    Paid (flat sig) ctx (invert (.var 0)) flipped (delta 0) := by
  rw [← plusZero (delta 0)]
  refine .elim (f := decl) rfl rfl rfl (.var (b := ⟨reuse,bit⟩) rfl) ?_ branches
  refine .cons (b := {}) (m := bit) (qs := []) rfl ?_ ?_
  · exact .intro (f := decl) (row := ⟨[],[]⟩) rfl rfl .nil
  refine .cons (b := {}) (m := bit) (qs := []) rfl ?_ .empty
  exact .intro (f := decl) (row := ⟨[],[]⟩) rfl rfl .nil

private theorem flippedSpends :
    Spends (flat sig) ctx (invert (.var 0)) (delta 0) := by
  rw [← plusZero (delta 0)]
  refine .elim (f := decl) rfl rfl rfl (.var (b := ⟨reuse,bit⟩) rfl) ?_ branches
  refine .branch (b := {}) (m := bit) (qs := []) rfl ?_ ?_
  · exact .intro (f := decl) (row := ⟨[],[]⟩) rfl rfl .nil
  refine .branch (b := {}) (m := bit) (qs := []) rfl ?_ .empty
  exact .intro (f := decl) (row := ⟨[],[]⟩) rfl rfl .nil

theorem totalInsufficient :
    ¬ ∃ f : Uses → Bool, ∀ t z u, Spends (flat sig) ctx t u →
      Paid (flat sig) ctx t z u → f u = (ReadSub.need z).ask true 0 := by
  rintro ⟨f,h⟩
  have a : f (delta 0) = true := h (.var 0) (.var 0) _
    (.var (b := ⟨reuse,bit⟩) rfl) (.var (b := ⟨reuse,bit⟩) rfl)
  have b : f (delta 0) = false := h _ _ _ flippedSpends flippedPaid
  exact Bool.noConfusion (a.symm.trans b)

-- The same reuse slot pays once for the first field and once for the
-- scrutinee of the second field. Only the first field keeps the input.
theorem overlap :
    let u := plus (delta 0) (delta 0)
    let es := Trees.cons (.var 0) (.cons flipped .nil)
    PaidArgs (flat sig) ctx [linear,linear] [.var 0,invert (.var 0)] es u ∧
    (u 0).get 1 = .many ∧ ResultSub.supp (delta 0) 0 = true ∧
    ResultSub.supp (delta 0) = (ReadSub.args es).ask true ∧
    (ReadSub.need flipped).ask true 0 = false := by
  intro u es
  refine ⟨?_,rfl,rfl,?_,rfl⟩
  · have e : times linear.weight (delta 0) = delta 0 := by
      funext i
      unfold times delta
      split <;> rfl
    have a : PaidArgs (flat sig) ctx [linear,linear] [.var 0,invert (.var 0)] es
        (plus (times linear.weight (delta 0)) (plus (times linear.weight (delta 0)) UK3.zero)) :=
      .keep rfl (.var (b := ⟨reuse,bit⟩) rfl) (.keep rfl flippedPaid .nil)
    rwa [e,plusZero] at a
  · funext i
    cases i <;> rfl

-- Even knowing both the total and the result mask does not fix the
-- residual mask. Here the alternatives charge one or both uses to keep.
theorem restNotUnique :
    let d := delta 0
    let u := plus d d
    u = plus d d ∧ u = plus u UK3.zero ∧
    ResultSub.supp d = ResultSub.supp u ∧ ResultSub.supp d ≠ ResultSub.supp UK3.zero := by
  intro d u
  refine ⟨rfl,(plusZero _).symm,?_,?_⟩
  · unfold u
    rw [ResultSub.add]
    funext i
    exact (Bool.or_self _).symm
  · intro e
    have h : true = false := congrFun e 0
    contradiction

open ReadSub.Tests BindingRelease.Tests

-- Check both open terms against the same result type in the real checker.
#guard Id.run do
  let some k := bitD | return false
  let some a := secondAt k (.var 0) bit | return false
  let some b := secondAt k (invert (.var 0)) bit | return false
  return a.schedule.uses 0 && b.schedule.uses 0 && a.ask true 0 && !b.ask true 0

-- The zero branch returns a fresh constant. The unused arm still forces
-- input 1 to be kept by the conservative dependency rule.
private def chooseOther := Expr.elim "Bit" [[],[]] (.lam .many .index bit bit)
  [off,.var 1] (.var 0)
#guard probe chooseOther == some ([0],.ptr 2,[2,1])
end UseSplit.Tests

#print axioms UseSplit.fromPaid
#print axioms UseSplit.fromSpends
#print axioms UseSplit.emitted
#print axioms UseSplit.Part.substitute
#print axioms UseSplit.once
#print axioms UseSplit.Tests.totalInsufficient
#print axioms UseSplit.Tests.overlap
#print axioms UseSplit.after

#print axioms UseSplit.Tests.restNotUnique
