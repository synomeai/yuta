import PaidRights

/-! Limits of billing alone. These are lemmas, not sample outputs. -/
namespace Arena.PaidRights.Tests
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Arena.Flow
open Conserve (due rights)
open scoped Classical

def single (i : Nat) : Rho := [some ⟨linear,.ptr i⟩]
def own (i : Nat) := [i]
def twice := plus (delta 0) (delta 0)

-- A many bound alone does not preserve exact ticket transfer.
-- Matching it to a linear slot violates Capacity.
theorem noBudget :
    Within (delta 0) twice ∧
    ¬ Capacity (single 0) twice ∧
    due own (delta 0) (single 0) = [0] ∧ due own twice (single 0) = [] ∧
    ¬ (due own twice (single 0)).Perm
        (due own (delta 0) (single 0) ++ due own (delta 0) (single 0)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i c
    cases i with
    | zero => revert c; decide
    | succ i => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  · intro h
    have a : 2 ≤ 1 := h 0 ⟨linear,.ptr 0⟩ rfl rfl
    omega
  · rfl
  · rfl
  · intro h
    have e : 0 = 2 := h.length_eq
    cases e

-- Two locations containing the same source value. The stock relation,
-- Paid proof, source substitution, term, and book can all be shared.
-- This example only uses Stock, not a declaration of a global data type.
def term := Expr.intro "K" 0 []
def obj := Object.node "K" 0 [] []
def book : Book := ⟨[obj,obj],fun _ => term,fun _ => .fam "K" []⟩
def ctx : Ctx := [⟨linear,.fam "K" []⟩]
def env : Sub := fun _ => term

theorem stock (s : Param.Sig) (i : Nat) (lt : i < 2) :
    Stock s book ctx env (single i) (delta 0) (Tree.var 0).reads := by
  refine ⟨rfl,?_⟩
  intro j read
  simp [Tree.reads] at read
  subst j
  refine ⟨⟨linear,.ptr i⟩,⟨linear,.fam "K" []⟩,rfl,rfl,rfl,rfl,
    ⟨.address,?_⟩,?_,fun _ => rfl⟩
  · intro k e; cases e; exact lt
  · intro eq; cases eq

theorem variableRun (i : Nat) :
    Eval (fun _ => False) book.objs (single i) (.var 0) book.objs
      [some ⟨.index,tomb (.ptr i)⟩] (.ptr i) :=
  Eval.var (s := ⟨linear,.ptr i⟩) (s' := ⟨.index,tomb (.ptr i)⟩) rfl .linearMove

theorem notStatic (s : Param.Sig) :
    Paid (Param.flat s) ctx (.var 0) (.var 0) (delta 0) ∧
    ¬ ∃ ids, ∀ r, Stock s book ctx env r (delta 0) (Tree.var 0).reads →
        due own (delta 0) r = ids := by
  refine ⟨.var rfl,?_⟩
  rintro ⟨ids,h⟩
  have e : [0] = [1] := (h _ (stock s 0 (by decide))).trans (h _ (stock s 1 (by decide))).symm
  cases e

-- A borrowed pointer can still be the actual output with no private
-- debit. Empty private tickets cannot justify freeing a shared result.
def borrowed : Rho := [some ⟨reuse,.ptr 0⟩]
theorem stillReadable :
    due (fun _ => []) (delta 0) borrowed = [] ∧
    Eval (fun _ => True) book.objs borrowed (.var 0) book.objs borrowed (.ptr 0) ∧
    Flow.ReadsAt [(.node "K" 0,[])] [⟨linear,.ptr 0⟩] 0 := by
  refine ⟨rfl,?_,.root (by simp [vals])⟩
  exact Eval.var (s := ⟨reuse,.ptr 0⟩) (s' := ⟨reuse,.ptr 0⟩) rfl .shared

#print axioms noBudget
#print axioms notStatic
#print axioms variableRun
#print axioms stillReadable
end Arena.PaidRights.Tests
