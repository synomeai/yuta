import ContextLease

namespace Arena.ContextLease.Tests
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Flow
open scoped Classical

def ctx : Ctx := [⟨reuse,.univ 0⟩]
def term := Expr.intro "K" 0 []
def b : Book := ⟨[.node "K" 0 [] []],fun _ => term,fun _ => .univ 0⟩
def σ : Sub := fun _ => term
def r : Rho := [some ⟨reuse,.ptr 0⟩]
def a : History := [(.node "K" 0,[])]
def many := times reuse.weight (delta 0)

-- This is a countermodel at the Stock/Paid interface. It does not
-- assert global well-typing of the book or reachability of a machine state.
theorem ambiguous (sig : Param.Sig) :
    Yuta.Memory.Paid (Param.flat sig) ctx (.var 0) (.var 0) (delta 0) ∧
    Yuta.Memory.Paid (Param.flat sig) ctx (.univ 0) .imm zero ∧
    Within (delta 0) many ∧ Within zero many ∧
    Stock sig b ctx σ r many (Tree.var 0).reads ∧
    Stock sig b ctx σ r many Tree.imm.reads ∧
    Mask many (Tree.var 0).reads ∧ Mask many Tree.imm.reads ∧
    Flow.ReadsAt a (Lifetime.inputs (Tree.var 0).reads r) 0 ∧
    ¬ Flow.ReadsAt a (Lifetime.inputs Tree.imm.reads r) 0 := by
  have p : Yuta.Memory.Paid (Param.flat sig) ctx (.var 0) (.var 0) (delta 0) := .var rfl
  have q : Yuta.Memory.Paid (Param.flat sig) ctx (.univ 0) .imm zero := .imm .univ
  have x : Within (delta 0) many := by
    intro i c
    cases i with
    | zero => revert c; decide
    | succ i => simp [many,times,delta]; revert c; decide
  have y : Within zero many := by
    intro i c
    cases i with
    | zero => revert c; decide
    | succ i => simp [many,times,delta,zero]; revert c; decide
  have hi : Usage.Upper (Param.frame sig ctx) many := by
    intro i z h
    cases i with
    | zero =>
      change some (⟨reuse,.univ 0⟩ : Binder) = some z at h
      cases h; decide
    | succ i => exact Nat.zero_le _
  have sx : Stock sig b ctx σ r (delta 0) (Tree.var 0).reads := by
    refine ⟨rfl,?_⟩
    intro j read
    simp [Tree.reads] at read
    subst j
    refine ⟨⟨reuse,.ptr 0⟩,⟨reuse,.univ 0⟩,rfl,rfl,rfl,rfl,⟨.address,?_⟩,?_,fun _ => rfl⟩
    · intro k e; cases e; decide
    · intro _ k _
      exact ⟨.univ 0,.refl,by simp [copies]⟩
  have sy : Stock sig b ctx σ r zero Tree.imm.reads :=
    ⟨rfl,fun j h => by simp [Tree.reads] at h⟩
  obtain ⟨s1,m1⟩ := PaidRights.widen x hi sx p.tracks
  obtain ⟨s2,m2⟩ := PaidRights.widen y hi sy q.tracks
  refine ⟨p,q,x,y,s1,s2,m1,m2,.root (by change Value.ptr 0 ∈ [Value.ptr 0]; simp),?_⟩
  intro h
  obtain ⟨_,mem,_⟩ := Lifetime.root h
  cases mem

theorem noBudgetOracle (sig : Param.Sig) :
    ¬ ∃ answer : Prop, ∀ l, Stock sig b ctx σ r many l → Mask many l →
      (Flow.ReadsAt a (Lifetime.inputs l r) 0 ↔ answer) := by
  obtain ⟨_,_,_,_,x,y,m,n,read,off⟩ := ambiguous sig
  rintro ⟨answer,h⟩
  exact off ((h _ y n).mpr ((h _ x m).mp read))

#print axioms noBudgetOracle

-- A private caller is enough to block release even with zero input.
theorem caller :
    SharedLifetime.ClosedIn (fun j => j = 0) SharedLifetime.hist [0] ∧
    SharedLifetime.Clear ([⟨linear,.ptr 1⟩] : Stack) [0] ∧
    ¬ SharedLifetime.NoEdge SharedLifetime.hist [1] [0] ∧
    Flow.ReadsAt SharedLifetime.hist [⟨linear,.ptr 1⟩] 0 := by
  refine ⟨fun j _ _ _ h _ _ _ => by simp [h],by simp [SharedLifetime.Clear,vals],?_,?_⟩
  · intro h
    exact h 1 (by simp) .pair SharedLifetime.fs rfl 0 (by simp) (by simp [SharedLifetime.fs,vals])
  · exact .field (i := 1) (fs := SharedLifetime.fs) (k := .pair)
      (.root (by simp [vals])) rfl (by simp [SharedLifetime.fs,vals])

#print axioms ambiguous
#print axioms caller
#print axioms uniform
end Arena.ContextLease.Tests
