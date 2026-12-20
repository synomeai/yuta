import K7.Check

namespace Yuta.K7
open Mixed K1
variable {n : Nat}

def bothMatrix (x y : Demand n) : Mat D n (n+2) :=
  fun i => Fin.cases (y i) (Fin.cases (x i) (eye i))

theorem bothAct (x y : Demand n) (v : Demand (n+2)) :
    act (bothMatrix x y) v = fun i => (v 1 * x i + v 0 * y i) + v i.succ.succ := by
  funext i
  change total (fun j => Fin.cases (y i) (Fin.cases (x i) (eye i)) j * v j) = _
  rw [total]
  simp only [Fin.cases_zero,Fin.cases_succ]
  rw [total]
  simp only [Fin.cases_zero,Fin.cases_succ]
  have tail := congrFun (identity (fun j : Fin n => v j.succ.succ)) i
  change y i * v 0 + (x i * v 1 + act eye (fun j : Fin n => v j.succ.succ) i) = _
  rw [tail,Rig.mc (y i),Rig.mc (x i),← Rig.aa,Rig.ac (v 0 * y i)]

private theorem scalar (l h q a x low high : Q)
    (contract : l = h ∨ (l = 0 ∧ h = .many))
    (target : low = 0 ∨ (low = 1 ∧ high = 1))
    (uses : rank l ≤ rank q ∧ rank q ≤ rank h)
    (fit : rank low ≤ rank (a + h*x) ∧ rank (a + h*x) ≤ rank high) :
    rank low ≤ rank (a + q*x) ∧ rank (a + q*x) ≤ rank high := by
  rcases contract with rfl|⟨rfl,rfl⟩
  · have e := Nat.le_antisymm uses.2 uses.1
    have same : q = l := by cases q <;> cases l <;> first | rfl | contradiction
    rwa [same]
  · refine ⟨?_,Nat.le_trans (addMono a a _ _ (Nat.le_refl _) (mulMono q .many x x uses.2 (Nat.le_refl _))) fit.2⟩
    rcases target with rfl|⟨rfl,rfl⟩
    · exact Nat.zero_le _
    · obtain ⟨l,h⟩ := fit
      cases a <;> cases x <;> cases q <;> first | decide | contradiction

private theorem replaceBound {G : Env n} {b : Mode} {q : D} (u v : Demand n)
    (h : within b q = true) (ok : OK G (fun i => u i + hi b * v i)) :
    OK G (fun i => u i + q * v i) := by
  have point (i : Fin n) (c : Fin 2) :=
    scalar ((lo b).get c) ((hi b).get c) (q.get c) ((u i).get c) ((v i).get c)
      ((lo (G i)).get c) ((hi (G i)).get c)
      (by rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> cases b <;> decide)
      (by rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> cases G i <;> decide)
      (of_decide_eq_true h c) ⟨ok.1 i c,ok.2 i c⟩
  exact ⟨fun i c => (point i c).1,fun i c => (point i c).2⟩

private theorem leftComm (a b c : D) : a + (b + c) = b + (a + c) := by
  rw [← Rig.aa, Rig.ac a b, Rig.aa]

-- The scanner budgets a package at field maxima. Substitution may use
-- fewer copies of a reusable field, but never lose an outer obligation.
theorem splitBudget {G : Env n} {b c : Mode} (x y : Demand n) (v : Demand (n+2))
    (left : within b (v 1) = true) (right : within c (v 0) = true)
    (ok : OK G (fun i => (hi b * x i + hi c * y i) + v i.succ.succ)) :
    OK G (act (bothMatrix x y) v) := by
  let tail := fun i : Fin n => v i.succ.succ
  have a := replaceBound (G := G) (fun i => tail i + hi c * y i) x left (by
    simpa only [tail,Rig.aa,Rig.ac,leftComm] using ok)
  have z := replaceBound (G := G) (fun i => tail i + v 1 * x i) y right (by
    simpa only [Rig.aa,Rig.ac,leftComm] using a)
  rw [bothAct]
  simpa only [tail,Rig.aa,Rig.ac,leftComm] using z

-- Connect the matrix lemma to an actual split(pack ...) scan.
theorem scannedBudget {Γ : Ctx n} {view : View} {S X Y A : Term n}
    {M B : Term (n+1)} {t : Term (n+2)} {b c : Mode} {x y v p q r d plan}
    (shape : view S = .sigma b c A B)
    (ann : inferWith view Γ (.pack S X Y) = some S)
    (first : scan view Γ X = some (x,p)) (second : scan view Γ Y = some (y,q))
    (body : scan view (.bind (.bind Γ b A) c B) t = some (v,r))
    (scanned : scan view Γ (.split (.pack S X Y) M t) = some (d,plan))
    (fits : OK (modes Γ) d) : OK (modes Γ) (act (bothMatrix x y) v) := by
  simp [scan,ann,shape,first,second,body,guard] at scanned
  split at scanned <;> try contradiction
  rename_i allowed
  cases scanned
  exact splitBudget x y v allowed.2 allowed.1 fits

end Yuta.K7
