import Yuta.Kernel.UK3.Conservation

namespace UK3
open UK2 Expr
open YutaUsage (D Mode Q rank Rig Fits)
variable {d : Env} {g : Ctx} {key : String} {p : Routes} {m : Expr} {bs : List Expr}

@[simp] theorem plusZero (u : Uses) : plus u zero = u :=
  funext fun _ => by unfold plus zero; rw [Rig.ac,Rig.za]
@[simp] theorem zeroPlus (u : Uses) : plus zero u = u := funext fun _ => Rig.za _
theorem plusAssoc (u v w : Uses) : plus (plus u v) w = plus u (plus v w) :=
  funext fun _ => Rig.aa _ _ _
theorem plusComm (u v : Uses) : plus u v = plus v u := funext fun _ => Rig.ac _ _
theorem plusLeft (u v w : Uses) : plus u (plus v w) = plus v (plus u w) := by
  rw [← plusAssoc,plusComm u,plusAssoc]
theorem scaleAdd (a : D) (u v : Uses) :
    times a (plus u v) = plus (times a u) (times a v) := funext fun _ => Rig.dist _ _ _

def calls (k : Uses) : List Mode → Uses
  | [] => zero
  | b::ms => plus (times b.weight k) (calls k ms)

theorem sameRec {fs bits m' s s' t t'}
    (a : grow key m s fs bits = .ok t) (b : grow key m' s' fs bits = .ok t')
    (e : s.recursive = s'.recursive) : t.recursive = t'.recursive := by
  induction fs generalizing bits s s' with
  | nil =>
    cases bits with
    | nil => rw [grow] at a b; cases a; cases b; exact e
    | cons => simp [grow,throw] at a
  | cons f fs ih =>
    cases bits with
    | nil => simp [grow,throw] at a
    | cons z zs =>
      cases z with
      | false => rw [grow] at a b; exact ih a b e
      | true =>
        cases f with
        | stored => rw [grow] at a; contradiction
        | child => rw [grow] at a b; exact ih a b (congrArg (List.cons _) e)

theorem built {row bits s} (ok : branchScope key row bits m = .ok s) :
    grow key m {} row.fields bits = .ok s ∧ bits.length = row.fields.length := by
  unfold branchScope at ok
  rw [bindOK] at ok
  obtain ⟨_,h,t⟩ := ok
  simp only at t
  split at t
  · rename_i he
    cases t
    simp at he
    exact ⟨h,he.1.1⟩
  · contradiction

theorem chargeEq (k : Uses) (ms : List Mode) (i : Nat) (c : Fin 2) :
    rank (((calls k ms) i).get c) = min 2 (descentCost ms c * rank ((k i).get c)) := by
  have add : ∀ x y : Q, rank (x+y) = min 2 (rank x + rank y) := by
    intro x y; cases x <;> cases y <;> decide
  have mul : ∀ x y : Q, rank (x*y) = min 2 (rank x * rank y) := by
    intro x y; cases x <;> cases y <;> decide
  induction ms with
  | nil => simp [descentCost]; rfl
  | cons b ms ih =>
    change rank (b.weight.get c * (k i).get c + ((calls k ms) i).get c) = _
    rw [add,mul,ih]
    unfold descentCost
    rw [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

def Within (v u : Uses) := ∀ i c,
  rank ((v i).get c) ≤ rank ((u i).get c) ∧
  (rank ((u i).get c) ≤ 1 → (v i).get c = (u i).get c)

theorem withinCharge {ms w k} (h : Pays ms w k) (u : Uses) :
    Within (plus w (plus u (calls k ms))) (plus u k) := by
  rw [plusLeft]
  intro i c
  have cost := h i c
  have eq := chargeEq k ms i c
  unfold FitsArm at cost
  change rank ((u i).get c + ((w i).get c + ((calls k ms) i).get c)) ≤
    rank ((u i).get c + (k i).get c) ∧ _
  have add : ∀ x y : Q, rank (x+y) = min 2 (rank x + rank y) := by
    intro x y; cases x <;> cases y <;> decide
  have inj : ∀ x y : Q, rank x = rank y → x = y := by
    intro x y; cases x <;> cases y <;> decide
  constructor
  · simp only [add]; omega
  · intro l
    apply inj
    change rank ((u i).get c + ((w i).get c + ((calls k ms) i).get c)) =
      rank ((u i).get c + (k i).get c)
    change rank ((u i).get c + (k i).get c) ≤ 1 at l
    simp only [add] at l ⊢
    omega

theorem Within.budget {u v frame} (h : Within v u) (ok : InBudget frame u) :
    InBudget frame v := by
  intro i c
  obtain ⟨l,r⟩ := ok i c
  obtain ⟨bound,fixed⟩ := h i c
  refine ⟨?_,Nat.le_trans bound r⟩
  by_cases small : rank ((u i).get c) ≤ 1
  · rw [fixed small]; exact l
  have z : ∀ m : Mode, 1 < rank (m.weight.get c) → rank (m.low.get c) = 0 := by
    intro m
    match c with
    | 0 | 1 => cases m with
      | index | copied => decide
      | pass a => cases a <;> decide
  rw [z _ (by omega)]
  exact Nat.zero_le _

end UK3
