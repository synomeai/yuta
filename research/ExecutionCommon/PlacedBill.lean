import BillMinimal

/-! Exact grades need not commute with substitution. Their zero tests do.
The sum below is used exclusively as a proof witness. -/
namespace Arena.BillMinimal
open UK2 UK3 OneContext Yuta.Memory
open YutaUsage (Q rank)
variable {ps : Bills} {i : Nat} {F : Uses → Uses}

theorem both (ps : Bills) (i : Nat) (c : Fin 2) :
    (spent ps i).get c = 0 ↔ ∀ p ∈ ps, (p.2 i).get c = 0 := by
  match c with
  | 1 => exact support ps i
  | 0 =>
    rw [← zeroIff]
    change (charge (plans ps) i).get 0 = 0 ↔ _
    simp only [charge]
    split
    · exact Iff.rfl
    · rename_i h
      refine ⟨fun q => (by cases q),fun z => ?_⟩
      have r : cost (plans ps) i 1 = 0 := by
        apply zeroIff.mpr
        intro p mem
        have ord := (p.2 i).ordered 0 1 (by decide)
        rw [zeroIff.mp z p mem] at ord
        revert ord; cases (p.2 i).get 1 <;> decide
      exact (h (by rw [r]; exact Nat.zero_le _)).elim

private def total : Bills → Uses
  | [] => zero
  | p::ps => plus p.2 (total ps)

private theorem off (ps : Bills) (j : Nat) (c : Fin 2) :
    (total ps j).get c = 0 ↔ ∀ p ∈ ps, (p.2 j).get c = 0 := by
  induction ps with
  | nil => exact ⟨fun _ _ e => (by cases e),fun _ => rfl⟩
  | cons p ps ih =>
    have add : ∀ x y : Q, x + y = 0 ↔ x = 0 ∧ y = 0 := by
      intro x y; cases x <;> cases y <;> decide
    change (p.2 j).get c + (total ps j).get c = 0 ↔ _
    rw [add,ih,List.forall_mem_cons]

private theorem saturated (ps : Bills) :
    times reuse.weight (spent ps) = times reuse.weight (total ps) := by
  funext j
  apply YutaUsage.Grade.ext
  intro c
  have eq : ∀ x y : Q, (x = 0 ↔ y = 0) → Q.many * x = Q.many * y := by
    intro x y; cases x <;> cases y <;> decide
  have w : reuse.weight.get c = Q.many := by match c with | 0 | 1 => rfl
  change reuse.weight.get c * _ = reuse.weight.get c * _
  rw [w]
  exact eq _ _ ((both ps j c).trans (off ps j c).symm)

private theorem distribute (lin : Linear F) (ps : Bills) :
    F (total ps) = total (through F ps) := by
  induction ps with
  | nil => exact lin.empty
  | cons p ps ih =>
    change F (plus p.2 (total ps)) = plus (F p.2) (total (through F ps))
    rw [lin.add,ih]

theorem commute (lin : Linear F) (ps : Bills) :
    times reuse.weight (F (spent ps)) = times reuse.weight (spent (through F ps)) := by
  rw [← lin.scale,saturated ps,lin.scale,distribute lin,← saturated]

theorem placedSupport {D : Fams} {S : Scope} (pay : OneContext.Pays D S F)
    (xs : Plans) (j : Nat) (c : Fin 2) :
    (F (spentOf xs).den j).get c = 0 ↔ ∀ p ∈ xs, (F p.2.den j).get c = 0 := by
  rw [denSpent]
  have h := congrArg (fun u : Uses => (u j).get c) (commute pay.linear (denPlans xs))
  have eq : ∀ x y : Q, Q.many * x = Q.many * y → (x = 0 ↔ y = 0) := by
    intro x y; cases x <;> cases y <;> decide
  have w : reuse.weight.get c = Q.many := by match c with | 0 | 1 => rfl
  change reuse.weight.get c * (F (spent (denPlans xs)) j).get c =
    reuse.weight.get c * (spent (through F (denPlans xs)) j).get c at h
  rw [w] at h
  rw [eq _ _ h,both]
  simp only [through,denPlans,List.forall_mem_map]

/-- This is exactly the map used by Pays.put when the actual argument
is paid at F arg.den. It cannot replace the original Admit witness. -/
theorem betaPlaced (lin : Linear F) (arg body : Sparse) :
    F (beta arg body).den =
      (Usage.replaceTop (F arg.den) ∘ UK3.extend F) body.den := by
  rw [betaDen,Usage.replaceTop,lin.add,lin.scale]
  rfl

theorem put {D : Fams} {S : Scope} (ok : Param.Ready D.sig)
    (pay : OneContext.Pays D S F) {b : Binder} {x : Expr}
    (ty : Param.Types D.sig S.ctx x b.ty) (arg body : Sparse)
    (paid : b.mode.consumes = true →
      Param.Spends (Param.flat D.sig) S.ctx x (F arg.den))
    (hi : Usage.Upper (Param.frame D.sig S.ctx) (times b.mode.weight (F arg.den))) :
    ∃ G, OneContext.Pays D (S.put b.mode x) G ∧ F (beta arg body).den = G body.den :=
  ⟨_,pay.put ok ty paid hi,betaPlaced pay.linear arg body⟩

#print axioms put
#print axioms commute
#print axioms placedSupport
end Arena.BillMinimal
