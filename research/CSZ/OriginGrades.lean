import YutaCore.Case

namespace OriginGrades
open YutaCore YutaUsage

def pos (q : Q) := decide (q ≠ 0)
def brief (d : D) := (d.get 0,pos (d.get 1))

theorem posAdd (x y : Q) : pos (x + y) = (pos x || pos y) := by
  cases x <;> cases y <;> decide
theorem posMul (x y : Q) : pos (x * y) = (pos x && pos y) := by
  cases x <;> cases y <;> decide

def plus (x y : Q × Bool) := (x.1 + y.1, x.2 || y.2)
def times (x y : Q × Bool) := (x.1 * y.1, x.2 && y.2)
theorem add (x y : D) : brief (x+y) = plus (brief x) (brief y) :=
  Prod.ext rfl (posAdd _ _)
theorem mul (x y : D) : brief (x*y) = times (brief x) (brief y) :=
  Prod.ext rfl (posMul _ _)

def grade : Fin 6 → D
  | 0 => 0
  | 1 => pair 1 0 (by decide)
  | 2 => 1
  | 3 => pair .many 0 (by decide)
  | 4 => pair .many 1 (by decide)
  | 5 => pair .many .many (by decide)

theorem covers (d : D) : ∃ i, grade i = d := by
  have h := six d
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h
  · refine ⟨0,?_⟩; apply Grade.ext; intro i; rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    exact h.1.symm
    exact h.2.symm
  · refine ⟨1,?_⟩; apply Grade.ext; intro i; rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    exact h.1.symm
    exact h.2.symm
  · refine ⟨2,?_⟩; apply Grade.ext; intro i; rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    exact h.1.symm
    exact h.2.symm
  · refine ⟨3,?_⟩; apply Grade.ext; intro i; rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    exact h.1.symm
    exact h.2.symm
  · refine ⟨4,?_⟩; apply Grade.ext; intro i; rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    exact h.1.symm
    exact h.2.symm
  · refine ⟨5,?_⟩; apply Grade.ext; intro i; rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    exact h.1.symm
    exact h.2.symm

def mode : Fin 5 → Mode
  | 0 => .index
  | 1 => .pass .erased
  | 2 => .pass .linear
  | 3 => .pass .ghostReuse
  | 4 => .pass .reuse

theorem modesAll (b : Mode) : ∃ i, mode i = b := by
  cases b with
  | index => exact ⟨0,rfl⟩
  | pass a => cases a
              · exact ⟨2,rfl⟩
              · exact ⟨1,rfl⟩
              · exact ⟨4,rfl⟩
              · exact ⟨3,rfl⟩

set_option maxHeartbeats 4000000 in
theorem classify : ∀ i j : Fin 6,
    (brief (grade i) = brief (grade j) ↔
      ∀ b : Fin 5, Fits (mode b) (grade i) ↔ Fits (mode b) (grade j)) ∧
    (brief (grade i) = brief (grade j) ↔ i = j ∨ (i.val ≥ 4 ∧ j.val ≥ 4)) := by
  decide

theorem exactFits (x y : D) :
    brief x = brief y ↔ ∀ b, Fits b x ↔ Fits b y := by
  obtain ⟨i,rfl⟩ := covers x
  obtain ⟨j,rfl⟩ := covers y
  rw [(classify i j).1]
  constructor
  · intro h b
    obtain ⟨k,rfl⟩ := modesAll b
    exact h k
  · exact fun h k => h _

-- Readability is exactly the second component even before type checking.
theorem live (b : Mode) : pos (b.weight.get 1) = b.live := by
  obtain ⟨i,rfl⟩ := modesAll b
  exact (by decide : ∀ k : Fin 5, pos ((mode k).weight.get 1) = (mode k).live) i

theorem reads (p : Plan n) (i : Fin n) :
    (brief (p.demand i)).2 = p.reads i := by
  induction p with
  | missing => rfl
  | var j =>
    by_cases h : i=j
    · subst j; simp [Plan.demand,Plan.reads]; rfl
    · have e : (i == j) = false := by simp [h]
      simp [Plan.demand,Plan.reads,h,e]; rfl
  | lam _ _ ih => exact ih _
  | app b p q l r =>
    simp only [Plan.demand,add,mul,plus,times,Plan.reads,l,r]
    rw [show (brief b.weight).2 = b.live from live b]
  | pack b c p q l r =>
    simp only [Plan.demand,add,mul,plus,times,Plan.reads,l,r]
    rw [show (brief b.weight).2 = b.live from live b,
      show (brief c.weight).2 = c.live from live c]
  | split b c p q l r =>
    simp only [Plan.demand,add,plus,Plan.reads,l,r]

end OriginGrades

namespace OriginGrades
open YutaCore YutaUsage
variable {n m : Nat}

theorem sumEq (x y : Vec D n) (e : ∀ i, brief (x i) = brief (y i)) :
    brief (total x) = brief (total y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total,add]
    rw [e 0,ih _ _ (fun i => e i.succ)]

theorem actEq (M N : Mat D m n) (x y : Demand n)
    (a : ∀ i j, brief (M i j) = brief (N i j))
    (b : ∀ i, brief (x i) = brief (y i)) (i : Fin m) :
    brief (act M x i) = brief (act N y i) := by
  apply sumEq
  intro j
  simp only [mul,a i j,b j]

theorem safeEq (g : Ctx n) (h : Ctx m) (M N : Mat D m n)
    (a : ∀ i j, brief (M i j) = brief (N i j)) : Safe g h M ↔ Safe g h N := by
  have fits (v : Demand n) (i : Fin m) :=
    (exactFits _ _).mp (actEq M N v v a (fun _ => rfl) i) (modes h i)
  exact ⟨fun s v b i => (fits v i).mp (s v b i),fun s v b i => (fits v i).mpr (s v b i)⟩

theorem subst (p q : Plan n) (s t : Plan.Images n m)
    (a : ∀ i j, brief (Plan.columns s i j) = brief (Plan.columns t i j))
    (b : ∀ i, brief (p.demand i) = brief (q.demand i)) (i : Fin m) :
    brief ((p.replace s).demand i) = brief ((q.replace t).demand i) := by
  rw [Plan.replaceDemand,Plan.replaceDemand]
  exact actEq _ _ _ _ a b i

theorem pickPos (hi : Bool) (x y : Q) :
    pos (Case.pick hi x y) = if hi then pos x || pos y else pos x && pos y := by
  cases hi <;> cases x <;> cases y <;> decide

theorem merge (hi : Bool) (x y : D) :
    brief (Case.joinD hi x y) =
    (Case.pick hi (brief x).1 (brief y).1,
     if hi then (brief x).2 || (brief y).2 else (brief x).2 && (brief y).2) :=
  Prod.ext rfl (pickPos _ _ _)

-- The original order on arbitrary grades does not factor through this quotient.
example : brief (grade 4) = brief (grade 5) ∧
    rank ((grade 4).get 1) < rank ((grade 5).get 1) := by decide

end OriginGrades

namespace OriginGrades
open YutaCore YutaUsage
def cap : Nat → Q
  | 0 => 0
  | 1 => 1
  | _+2 => .many

theorem capRank (i : Nat) : rank (cap i) = min i 2 := by
  match i with
  | 0 | 1 => rfl
  | _+2 => simp only [cap,rank]; omega
theorem capAdd (i j : Nat) : cap (i+j) = cap i + cap j := by
  match i,j with
  | 0, _ => rw [Nat.zero_add]; exact (Rig.za _).symm
  | _+1,0 => rw [Rig.ac,Nat.add_zero]; exact (Rig.za _).symm
  | 1,1 | 1,_+2 | _+2,1 | _+2,_+2 => rfl

theorem capMul (i j : Nat) : cap (i*j) = cap i * cap j := by
  match i,j with
  | 0,_ => rw [Nat.zero_mul]; exact (Rig.zm _).symm
  | 1,_ => rw [Nat.one_mul]; exact (Rig.om _).symm
  | _+2,0 => rw [Nat.mul_zero,Rig.mc]; exact (Rig.zm _).symm
  | _+2,1 => rw [Nat.mul_one,Rig.mc]; exact (Rig.om _).symm
  | a+2,b+2 =>
    have h : 2 ≤ (a+2)*(b+2) := by
      rw [Nat.mul_add,Nat.mul_two]; omega
    generalize (a+2)*(b+2) = k at *
    match k with
    | 0 | 1 => omega
    | _+2 => rfl

def count (l r : Nat) (h : r ≤ l) : D :=
  pair (cap l) (cap r) (by rw [capRank,capRank]; omega)
theorem exactCount (l r : Nat) (h : r ≤ l) :
    (Fits (.pass .linear) (count l r h) ↔ l = 1 ∧ r = 1) ∧
    (Fits (.pass .erased) (count l r h) ↔ l = 1 ∧ r = 0) := by
  have fixed (b : Mode) (e : b.low = b.weight) :
      Fits b (count l r h) ↔
      min l 2 = rank (b.low.get 0) ∧ min r 2 = rank (b.low.get 1) := by
    rw [← capRank,← capRank]
    constructor
    · intro t
      have x := t 0
      have y := t 1
      rw [← e] at x y
      exact ⟨Nat.le_antisymm x.2 x.1,Nat.le_antisymm y.2 y.1⟩
    · rintro ⟨x,y⟩ i
      rw [← e]
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact ⟨Nat.le_of_eq x.symm,Nat.le_of_eq x⟩
      · exact ⟨Nat.le_of_eq y.symm,Nat.le_of_eq y⟩
  rw [fixed _ rfl,fixed _ rfl]
  change (min l 2 = 1 ∧ min r 2 = 1 ↔ _) ∧ (min l 2 = 1 ∧ min r 2 = 0 ↔ _)
  omega
end OriginGrades

namespace OriginGrades
open YutaCore YutaUsage

-- Derive the substitution matrix rather than postulate its representation.
variable {R : Type} [Rig R] {n m : Nat}
structure LinearMap (f : Vec R n → Vec R m) : Prop where
  zero : f (fun _ => 0) = fun _ => 0
  add : ∀ x y, f (fun i => x i + y i) = fun i => f x i + f y i
  scale : ∀ r x, f (fun i => r * x i) = fun i => r * f x i

theorem distribute {f : Vec R n → Vec R m} (h : LinearMap f)
    {k : Nat} (xs : Fin k → Vec R n) (i : Fin m) :
    f (fun j => total (fun t => xs t j)) i = total (fun t => f (xs t) i) := by
  induction k with
  | zero => simp only [total,h.zero]
  | succ k ih =>
    simp only [total,h.add]
    rw [ih (fun t => xs t.succ)]

theorem forced {f : Vec R n → Vec R m} (h : LinearMap f) :
    f = act (fun i j => f (basis j) i) := by
  funext v i
  have dec : (fun j => total (fun t => v t * basis t j)) = v := by
    funext j
    apply Eq.trans _ (YutaUsage.select v j)
    apply congrArg total
    funext t
    rw [Rig.mc]
    simp [basis,eq_comm]
  have e := distribute h (fun t j => v t * basis t j) i
  rw [dec] at e
  apply e.trans
  apply congrArg total
  funext t
  rw [h.scale,Rig.mc]

theorem uniqueMatrix {M N : Mat R m n} (e : act M = act N) : M = N := by
  funext i j
  have h := congrFun e (basis j)
  rw [act_basis,act_basis] at h
  exact congrFun h i

theorem captureEq (g : Ctx n) (x y : Demand n)
    (h : ∀ i, brief (x i) = brief (y i)) : CanCapture g x ↔ CanCapture g y := by
  have l (i) : (x i).get 0 = (y i).get 0 := congrArg Prod.fst (h i)
  simp only [CanCapture,l]
#print axioms forced
end OriginGrades
