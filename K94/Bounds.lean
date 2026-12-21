import K92
namespace Yuta.K94
open K1 Mixed Research.K91B
variable {n m : Nat}

-- Substitution after merging alternatives can lose precision but cannot
-- make the enclosing interval narrower than merging after substitution.
theorem enclosure (M : Mat D m n) (x y : Band n) :
    Below (mapB M (alt x y)).low (alt (mapB M x) (mapB M y)).low ∧
    Below (alt (mapB M x) (mapB M y)).high (mapB M (alt x y)).high := by
  have a : Below (alt x y).low x.low := by
    intro i c; simp [alt,meet,lrank]; omega
  have b : Below (alt x y).low y.low := by
    intro i c; simp [alt,meet,lrank]; omega
  have d : Below x.high (alt x y).high := by
    intro i c; simp [alt,join,urank]; omega
  have e : Below y.high (alt x y).high := by
    intro i c; simp [alt,join,urank]; omega
  constructor
  · intro i c
    simp only [alt,meet,lrank,Nat.le_min]
    exact ⟨Mixed.monotone M a i c,Mixed.monotone M b i c⟩
  · intro i c
    simp only [alt,join,urank,Nat.max_le]
    exact ⟨Mixed.monotone M d i c,Mixed.monotone M e i c⟩

theorem branchSafe {G : Env n} {H : Env m} {M : Mat D m n} {x y : Band n}
    (h : Maps G H M) (a : fits G (alt x y)) :
    fits H (alt (mapB M x) (mapB M y)) := by
  have z := typedMap h a
  have p := enclosure M x y
  exact ⟨z.1.trans p.1,p.2.trans z.2⟩

-- Both source and target are reusable. The imprecision survives even
-- for an admissible matrix; treating equality as a gate is too strong.
theorem strict :
    Maps (fun _ => .reuse) (fun _ => .reuse) Research.K91B.merge ∧
    (mapB Research.K91B.merge (alt (exactD left) (exactD right))).high ≠
      (alt (mapB Research.K91B.merge (exactD left))
        (mapB Research.K91B.merge (exactD right))).high := by
  constructor
  · rw [endpoints]; unfold Below; decide +kernel
  · intro h
    have a := congrArg (fun v : Demand 1 => (v 0).get 0) h
    contradiction
end Yuta.K94
