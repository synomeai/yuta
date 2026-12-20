import Init

/-! K1. Standalone, with no imports from either kernel. -/
namespace Yuta.K1

-- Counts, not permissions: many means at least two occurrences.
inductive Q where
  | none | once | many
  deriving DecidableEq, Repr

instance : Zero Q := ⟨.none⟩
instance : One Q := ⟨.once⟩
instance : Add Q := ⟨fun a b => match a,b with
  | .none,x | x,.none => x
  | _,_ => .many⟩
instance : Mul Q := ⟨fun a b => match a,b with
  | .none,_ | _,.none => .none
  | .once,x | x,.once => x
  | .many,.many => .many⟩

class Rig (R : Type) extends Zero R, One R, Add R, Mul R where
  za : ∀ a : R, 0 + a = a
  ac : ∀ a b : R, a + b = b + a
  aa : ∀ a b c : R, (a + b) + c = a + (b + c)
  zm : ∀ a : R, 0 * a = 0
  om : ∀ a : R, 1 * a = a
  mc : ∀ a b : R, a * b = b * a
  ma : ∀ a b c : R, (a * b) * c = a * (b * c)
  dist : ∀ a b c : R, a * (b + c) = a * b + a * c

instance : Rig Q where
  za := by intro a; cases a <;> rfl
  ac := by intro a b; cases a <;> cases b <;> rfl
  aa := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zm := by intro a; cases a <;> rfl
  om := by intro a; cases a <;> rfl
  mc := by intro a b; cases a <;> cases b <;> rfl
  ma := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  dist := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

def rank : Q → Nat | .none => 0 | .once => 1 | .many => 2

theorem addMono (a b c d : Q) (h : rank a ≤ rank b) (k : rank c ≤ rank d) :
    rank (a+c) ≤ rank (b+d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | decide | contradiction
theorem mulMono (a b c d : Q) (h : rank a ≤ rank b) (k : rank c ≤ rank d) :
    rank (a*c) ≤ rank (b*d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | decide | contradiction

-- Channels ordered from broadest to narrowest. D has two (logical,
-- runtime). The extra channel in Refined counts consuming uses.
structure Grade (n : Nat) where
  get : Fin n → Q
  ordered : ∀ i j, i ≤ j → rank (get j) ≤ rank (get i)

variable {n : Nat}

theorem Grade.ext {a b : Grade n} (h : ∀ i, a.get i = b.get i) : a = b := by
  cases a; cases b; congr; exact funext h

instance : Zero (Grade n) := ⟨⟨fun _ => 0,fun _ _ _ => Nat.le_refl _⟩⟩
instance : One (Grade n) := ⟨⟨fun _ => 1,fun _ _ _ => Nat.le_refl _⟩⟩
instance : Add (Grade n) := ⟨fun a b => ⟨fun i => a.get i + b.get i,
  fun i j h => addMono _ _ _ _ (a.ordered i j h) (b.ordered i j h)⟩⟩
instance : Mul (Grade n) := ⟨fun a b => ⟨fun i => a.get i * b.get i,
  fun i j h => mulMono _ _ _ _ (a.ordered i j h) (b.ordered i j h)⟩⟩

instance : Rig (Grade n) where
  za := fun a => Grade.ext fun i => Rig.za (a.get i)
  ac := fun a b => Grade.ext fun i => Rig.ac (a.get i) (b.get i)
  aa := fun a b c => Grade.ext fun i => Rig.aa (a.get i) (b.get i) (c.get i)
  zm := fun a => Grade.ext fun i => Rig.zm (a.get i)
  om := fun a => Grade.ext fun i => Rig.om (a.get i)
  mc := fun a b => Grade.ext fun i => Rig.mc (a.get i) (b.get i)
  ma := fun a b c => Grade.ext fun i => Rig.ma (a.get i) (b.get i) (c.get i)
  dist := fun a b c => Grade.ext fun i => Rig.dist (a.get i) (b.get i) (c.get i)

abbrev D := Grade 2
abbrev Refined := Grade 3

def pair (l r : Q) (ok : rank r ≤ rank l) : D :=
  ⟨fun i => if i.val = 0 then l else r, by
    intro i j h
    split <;> split <;> omega⟩

theorem six (d : D) :
    (d.get 0,d.get 1) ∈ ([(0,0),(1,0),(1,1),(.many,0),(.many,1),(.many,.many)] : List (Q × Q)) := by
  have h := d.ordered 0 1 (by decide)
  generalize d.get 0 = a at *
  generalize d.get 1 = b at *
  cases a <;> cases b <;> first | decide | contradiction

theorem pairEta (d : D) : pair (d.get 0) (d.get 1) (d.ordered 0 1 (by decide)) = d := by
  apply Grade.ext
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

section Matrix
variable {R : Type} [Rig R] {p m k : Nat}
open Rig

abbrev Vec (R : Type) (n : Nat) := Fin n → R
abbrev Mat (R : Type) (m n : Nat) := Fin m → Fin n → R

def total : {n : Nat} → Vec R n → R
  | 0,_ => 0
  | _+1,f => f 0 + total (fun i => f i.succ)

theorem totalZero (n : Nat) : total (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,za]; exact ih

theorem totalPlus (f g : Vec R n) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => exact (za 0).symm
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => f i.succ) (fun i => g i.succ),aa,aa,← aa (g 0),ac (g 0),aa]

theorem factor (a : R) (f : Vec R n) :
    total (fun i => a * f i) = a * total f := by
  induction n with
  | zero => exact (show a * 0 = 0 by rw [mc,zm]).symm
  | succ n ih =>
    simp only [total,dist]
    rw [ih (fun i => f i.succ)]

theorem swapSum (f : Mat R m n) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction m with
  | zero => exact (totalZero n).symm
  | succ m ih =>
    simp only [total]
    rw [ih (fun i => f i.succ)]
    exact (totalPlus (f 0) (fun j => total (fun i => f i.succ j))).symm

def act (M : Mat R m n) (v : Vec R n) : Vec R m :=
  fun i => total fun j => M i j * v j
def mul (M : Mat R p m) (N : Mat R m n) : Mat R p n :=
  fun i j => act M (fun k => N k j) i
def basis (j : Fin n) : Vec R n := fun i => if i = j then 1 else 0
def eye : Mat R n n := fun i j => basis j i

theorem act_add (M : Mat R m n) (v w : Vec R n) :
    act M (fun j => v j + w j) = fun i => act M v i + act M w i := by
  funext i
  simp only [act,dist]
  exact totalPlus _ _

theorem act_scale (M : Mat R m n) (q : R) (v : Vec R n) :
    act M (fun i => q * v i) = fun i => q * act M v i := by
  funext i
  unfold act
  rw [← factor]
  exact congrArg total (funext fun j => by rw [← ma,mc (M i j),ma])

theorem select (v : Vec R n) (j : Fin n) :
    total (fun i => basis j i * v i) = v j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [total,basis,Fin.succ_ne_zero,ite_false,ite_true,om,zm,totalZero]
      rw [ac,za]
    | succ j =>
      simp only [total,basis,Ne.symm (Fin.succ_ne_zero j),Fin.succ_inj,ite_false,zm,za]
      exact ih (fun i => v i.succ) j

theorem act_basis (M : Mat R m n) (j : Fin n) :
    act M (basis j) = fun i => M i j := by
  funext i
  exact (congrArg total (funext fun k => mc (M i k) (basis j k))).trans (select (M i) j)

theorem identity (v : Vec R n) : act eye v = v := by
  funext i
  unfold act eye basis
  simp only [eq_comm (a := i)]
  exact select v i

theorem compose (M : Mat R p m) (N : Mat R m n) (v : Vec R n) :
    act M (act N v) = act (mul M N) v := by
  funext i
  unfold mul act
  simp only [← factor,← ma]
  rw [swapSum (fun k j => M i k * N k j * v j)]
  apply congrArg total
  funext j
  rw [mc _ (v j),← factor]
  exact congrArg total (funext fun k => mc _ _)

theorem assoc (L : Mat R k p) (M : Mat R p m) (N : Mat R m n) :
    mul (mul L M) N = mul L (mul M N) := by
  funext i j
  exact congrFun (compose L M (fun t => N t j)).symm i

end Matrix

variable {k m : Nat}

theorem total_get (f : Vec (Grade k) n) (c : Fin k) :
    (total f).get c = total (fun i => (f i).get c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    exact congrArg (fun x => (f 0).get c + x) (ih (fun i => f i.succ))

theorem channel (M : Mat (Grade k) m n) (v : Vec (Grade k) n) (c : Fin k) :
    (fun i => (act M v i).get c) = act (fun i j => (M i j).get c) (fun j => (v j).get c) :=
  funext fun i => total_get (fun j => M i j * v j) c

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
