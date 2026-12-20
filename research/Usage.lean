import K2.Grades

namespace Yuta.K1
variable {n k m : Nat}

-- Zeroing removed columns is sound precisely for zero contributions when
-- measured individually (saturation can hide losses in an aggregate).
def mask (keep : Fin n → Bool) (v : Vec Q n) : Vec Q n :=
  fun j => if keep j then v j else 0

theorem maskSafe (M : Mat Q m n) (v : Vec Q n) (keep : Fin n → Bool)
    (h : ∀ i j, keep j = false → M i j = 0 ∨ v j = 0) :
    act M (mask keep v) = act M v := by
  funext i
  apply congrArg total
  funext j
  unfold mask
  cases e : keep j with
  | true => rfl
  | false =>
    rcases h i j e with hz|hz
    · rw [hz,Rig.zm,Rig.zm]
    · rw [hz]; rfl

example : act (eye : Mat Q 1 1) (mask (fun _ => false) (fun _ => 1)) ≠
    act eye (fun _ => 1) := by
  rw [identity,identity]
  exact fun h => absurd (congrFun h 0) (by decide)

-- A tiny syntax for simultaneous substitution. No binders or conversion.
inductive Expr (k n : Nat) where
  | var (i : Fin n)
  | both (a b : Expr k n)
  | scale (d : Grade k) (a : Expr k n)

def usage : Expr k n → Vec (Grade k) n
  | .var i => basis i
  | .both a b => fun j => usage a j + usage b j
  | .scale d a => fun j => d * usage a j

def sub (σ : Fin n → Expr k m) : Expr k n → Expr k m
  | .var i => σ i
  | .both a b => .both (sub σ a) (sub σ b)
  | .scale d a => .scale d (sub σ a)

def columns (σ : Fin n → Expr k m) : Mat (Grade k) m n := fun i j => usage (σ j) i

theorem usage_sub (σ : Fin n → Expr k m) (t : Expr k n) :
    usage (sub σ t) = act (columns σ) (usage t) := by
  induction t with
  | var i => simp only [sub,usage,act_basis]; rfl
  | both a b ha hb => simp only [sub,usage,ha,hb,act_add]
  | scale d a ha => simp only [sub,usage,ha,act_scale]

theorem columns_sub {p : Nat} (τ : Fin m → Expr k p) (σ : Fin n → Expr k m) :
    columns (fun j => sub τ (σ j)) = mul (columns τ) (columns σ) := by
  funext i j
  exact congrFun (usage_sub τ (σ j)) i

-- Alternative accounting for the same erased slot.
def inspect : Refined :=
  ⟨fun i => if i.val = 0 then 1 else 0, by
    intro i j h
    split <;> split <;> simp [rank] <;> omega⟩
def spend : Refined :=
  ⟨fun i => if i.val = 2 then 0 else 1, by
    intro i j h
    split <;> split <;> simp [rank] <;> omega⟩

def forget (d : Refined) : D := pair (d.get 0) (d.get 2) (d.ordered 0 2 (by decide))

example : forget (inspect + 1) = pair .many 1 (by decide) := rfl
example : forget (inspect + spend) = forget (spend + spend) := rfl

theorem noD : ¬ ∃ allow : D → Prop, ∀ d : Refined, allow (forget d) ↔ d.get 1 = 1 := by
  rintro ⟨allow,h⟩
  have ok := (h (inspect + spend)).mpr rfl
  have bad := (h (spend + spend)).mp ok
  contradiction

-- Projection of the tree keeps the original variable numbering.
inductive Run (n : Nat) where
  | skip
  | var (i : Fin n)
  | both (a b : Run n)
  | scale (q : Q) (a : Run n)

def project (c : Fin k) : Expr k n → Run n
  | .var i => .var i
  | .both a b => .both (project c a) (project c b)
  | .scale d a => if d.get c = 0 then .skip else .scale (d.get c) (project c a)

def runSub (σ : Fin n → Run m) : Run n → Run m
  | .skip => .skip
  | .var i => σ i
  | .both a b => .both (runSub σ a) (runSub σ b)
  | .scale q a => .scale q (runSub σ a)

theorem project_sub (c : Fin k) (σ : Fin n → Expr k m) (t : Expr k n) :
    project c (sub σ t) = runSub (fun i => project c (σ i)) (project c t) := by
  induction t with
  | var i => rfl
  | both a b ha hb => simp only [sub,project,runSub,ha,hb]
  | scale d a ha =>
    by_cases h : d.get c = 0 <;> simp [sub,project,runSub,h,ha]

def runUsage : Run n → Vec Q n
  | .skip => fun _ => 0
  | .var i => basis i
  | .both a b => fun j => runUsage a j + runUsage b j
  | .scale q a => fun j => q * runUsage a j

theorem project_usage (c : Fin k) (t : Expr k n) (j : Fin n) :
    runUsage (project c t) j = (usage t j).get c := by
  induction t with
  | var i => simp only [project,runUsage,usage,basis]; split <;> rfl
  | both a b ha hb => simp only [project,runUsage,usage,ha,hb]; rfl
  | scale d a ha =>
    simp only [project,usage]
    change _ = d.get c * (usage a j).get c
    split
    · rename_i h; rw [h,Rig.zm]; rfl
    · simp only [runUsage,ha]

-- Keep consumption and runtime. Type references must still be checked
-- for scope and recorded separately for declaration dependencies.
def charge (d : Refined) : D := pair (d.get 1) (d.get 2) (d.ordered 1 2 (by decide))

example : charge inspect = 0 := by
  apply Grade.ext
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

example : (charge (inspect + spend)).get 0 = 1 := rfl
example : (charge (spend + spend)).get 0 = .many := rfl

theorem charge_act (M : Mat Refined m n) (v : Vec Refined n) :
    (fun i => charge (act M v i)) = act (fun i j => charge (M i j)) (fun j => charge (v j)) := by
  funext i
  apply Grade.ext
  intro c
  have h := congrFun (channel (fun i j => charge (M i j)) (fun j => charge (v j)) c) i
  refine Eq.trans ?_ h.symm
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
  · exact congrFun (channel M v 1) i
  · exact congrFun (channel M v 2) i

end Yuta.K1
