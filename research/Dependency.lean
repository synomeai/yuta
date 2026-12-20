import research.Usage

/-! K1b: a first-order indexed receipt. No imports from the candidate kernel. -/
namespace Yuta.K1b
open K1

variable {n m p : Nat}

-- Pure descriptions have no eliminator back into executable terms.
inductive Ix (n : Nat) where
  | unit
  | var (i : Fin n)
  | pair (x y : Ix n)
  deriving DecidableEq

def inst (σ : Fin n → Ix m) : Ix n → Ix m
  | .unit => .unit
  | .var i => σ i
  | .pair x y => .pair (inst σ x) (inst σ y)

theorem inst_inst (τ : Fin m → Ix p) (σ : Fin n → Ix m) (x : Ix n) :
    inst τ (inst σ x) = inst (fun i => inst τ (σ i)) x := by
  induction x <;> simp_all [inst]

-- Receipt ((λz. f) x) and Receipt i. Templates are closed except for z.
inductive Ty (n : Nat) where
  | receipt (i : Ix n)
  | app (f : Ix 1) (x : Ix n)

def eval (f : Ix 1) (x : Ix n) := inst (fun _ => x) f

def index : Ty n → Ix n
  | .receipt i => i
  | .app f x => eval f x

def reindex (σ : Fin n → Ix m) : Ty n → Ty m
  | .receipt i => .receipt (inst σ i)
  | .app f x => .app f (inst σ x)

theorem natural (σ : Fin n → Ix m) (A : Ty n) :
    index (reindex σ A) = inst σ (index A) := by
  cases A with
  | receipt => rfl
  | app f x => exact (inst_inst σ (fun _ => x) f).symm

def refs (j : Fin n) : Ix n → Nat
  | .unit => 0
  | .var i => if i = j then 1 else 0
  | .pair x y => refs j x + refs j y

theorem beta_refs (j : Fin n) (f : Ix 1) (x : Ix n) :
    refs j (eval f x) = refs 0 f * refs j x := by
  induction f with
  | unit => simp [eval,inst,refs]
  | var i => have h : i = 0 := by omega
             simp [eval,inst,refs,h]
  | pair a b ha hb => simp [eval,inst,refs,Nat.add_mul] at *; rw [ha,hb]

abbrev T (n : Nat) := Expr 2 n
def ghost : D := pair 1 0 (by decide)

-- Only a consuming erasure wrapper is available. In particular there
-- is no scale-by-zero term constructor for hiding a dropped ticket.
inductive Valid : T n → Prop where
  | var (i) : Valid (.var i)
  | both : Valid a → Valid b → Valid (.both a b)
  | hide : Valid a → Valid (.scale ghost a)

def desc : T n → Ix n
  | .var i => .var i
  | .both a b => .pair (desc a) (desc b)
  | .scale _ a => desc a

theorem desc_sub (σ : Fin n → T m) (t : T n) :
    desc (sub σ t) = inst (fun i => desc (σ i)) (desc t) := by
  induction t <;> simp_all [sub,desc,inst]

theorem valid_sub {t : T n} (ht : Valid t) {σ : Fin n → T m} (hs : ∀ i, Valid (σ i)) :
    Valid (sub σ t) := by
  induction ht with
  | var i => exact hs i
  | both _ _ a b => exact .both a b
  | hide _ a => exact .hide a

-- pack f t produces a receipt describing t through the pure template f.
-- Every slot is linear, either erased (true) or present (false).
abbrev Ctx (n : Nat) := Fin n → Bool
def budget (Γ : Ctx n) : Vec D n := fun i => if Γ i then ghost else 1

structure Checks (Γ : Ctx n) (f : Ix 1) (t : T n) (A : Ty n) : Prop where
  valid : Valid t
  result : index A = eval f (desc t)
  exactUse : usage t = budget Γ

variable {Γ : Ctx n} {Δ : Ctx m} {f : Ix 1} {t : T n} {A B : Ty n}

theorem convert (e : index A = index B) : Checks Γ f t A ↔ Checks Γ f t B := by
  constructor
  · intro h; exact ⟨h.valid,e.symm.trans h.result,h.exactUse⟩
  · intro h; exact ⟨h.valid,e.trans h.result,h.exactUse⟩

theorem beta (x : Ix n) (g : Ix 1) :
    Checks Γ f t (.app g x) ↔ Checks Γ f t (.receipt (eval g x)) := convert rfl

theorem erased (h : Checks Γ f t A) (i : Fin n) (hi : Γ i = true) :
    runUsage (project 1 t) i = 0 := by
  rw [project_usage,h.exactUse]
  simp only [budget,hi,ite_true]
  rfl

-- This is a joint check on the entire substitution, not on each column.
def Fits (Γ : Ctx n) (Δ : Ctx m) (σ : Fin n → T m) :=
  act (columns σ) (budget Γ) = budget Δ

theorem subst_iff (h : Checks Γ f t A) {σ : Fin n → T m} (hs : ∀ i, Valid (σ i)) :
    Checks Δ f (sub σ t) (reindex (fun i => desc (σ i)) A) ↔ Fits Γ Δ σ := by
  have eq : usage (sub σ t) = act (columns σ) (budget Γ) := by rw [usage_sub,h.exactUse]
  constructor
  · intro k; exact eq.symm.trans k.exactUse
  · intro ok
    refine ⟨valid_sub h.valid hs,?_,eq.trans ok⟩
    rw [natural,h.result,desc_sub]
    exact inst_inst _ (fun _ => desc t) f

-- Open the newest binder in both the term and its result type.
def extend (Γ : Ctx n) (e : Bool) : Ctx (n+1) := Fin.cases e Γ
-- The ambient slots can be embedded into a larger target. The argument
-- can then draw from the remaining slots. Fits catches overlaps.
def plug (ρ : Fin n → Fin m) (u : T m) : Fin (n+1) → T m :=
  Fin.cases u (fun j => Expr.var (ρ j))

theorem open_iff {b : T (n+1)} {C : Ty (n+1)} {e : Bool} {u : T m}
    (h : Checks (extend Γ e) f b C) (hu : Valid u) (ρ : Fin n → Fin m) :
    Checks Δ f (sub (plug ρ u) b) (reindex (fun i => desc (plug ρ u i)) C) ↔
      Fits (extend Γ e) Δ (plug ρ u) := by
  apply subst_iff h
  intro i
  cases i using Fin.cases with
  | zero => exact hu
  | succ j => exact .var (ρ j)

-- For each target slot, only one source can contribute a consumption.
theorem single (a b : Q) (h : a + b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  cases a <;> cases b <;> first | decide | contradiction

theorem one_source (v : Vec Q n) (h : total v = 1) :
    ∃ j, v j = 1 ∧ ∀ i, i ≠ j → v i = 0 := by
  have zeroes {k : Nat} (w : Vec Q k) (hw : total w = 0) : ∀ i, w i = 0 := by
    induction k with
    | zero => exact fun i => Fin.elim0 i
    | succ k ih =>
      rw [total] at hw
      have z (a b : Q) (e : a + b = 0) : a = 0 ∧ b = 0 := by
        cases a <;> cases b <;> first | decide | contradiction
      obtain ⟨ha,hb⟩ := z _ _ hw
      exact Fin.cases ha (ih _ hb)
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [total] at h
    rcases single _ _ h with ⟨ha,hb⟩|⟨ha,hb⟩
    · refine ⟨0,ha,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact fun h => (h rfl).elim
      | succ j => exact fun _ => zeroes _ hb j
    · obtain ⟨j,hj,rest⟩ := ih _ hb
      refine ⟨j.succ,hj,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact fun _ => ha
      | succ k => exact fun ne => rest k (fun e => ne (congrArg Fin.succ e))

theorem exclusive {σ : Fin n → T m} (h : Fits Γ Δ σ) (i : Fin m) :
    ∃ j, (usage (σ j) i).get 0 = 1 ∧ ∀ k, k ≠ j → (usage (σ k) i).get 0 = 0 := by
  have one {s : Nat} (G : Ctx s) (j : Fin s) : (budget G j).get 0 = 1 := by
    unfold budget; split <;> rfl
  have eq := congrFun (channel (columns σ) (budget Γ) 0) i
  unfold Fits at h
  rw [h,one] at eq
  simp only [one,act,columns] at eq
  have mulOne (a : Q) : a * 1 = a := by rw [Rig.mc,Rig.om]
  simp only [mulOne] at eq
  exact one_source _ eq.symm

-- A change to any erased argument can change the result index, but
-- cannot change the projected tree. No validity assumption on the images.
theorem project_agree (b : T n) (σ τ : Fin n → T m)
    (same : ∀ i, (usage b i).get 1 ≠ 0 → project 1 (σ i) = project 1 (τ i)) :
    project 1 (sub σ b) = project 1 (sub τ b) := by
  have add0 (a b : Q) (e : a + b = 0) : a = 0 ∧ b = 0 := by
    cases a <;> cases b <;> first | decide | contradiction
  have mul0 (a b : Q) (e : a * b = 0) : a = 0 ∨ b = 0 := by
    cases a <;> cases b <;> first | decide | contradiction
  induction b with
  | var i =>
    apply same i
    simp only [usage,basis,ite_true]
    exact (show (1 : Q) ≠ 0 by decide)
  | both a b ha hb =>
    have split0 (i : Fin n) (e : (usage (.both a b) i).get 1 = 0) :=
      add0 ((usage a i).get 1) ((usage b i).get 1) e
    simp only [sub,project]
    rw [ha (fun i ne => same i fun e => ne (split0 i e).1),
        hb (fun i ne => same i fun e => ne (split0 i e).2)]
  | scale d a ha =>
    simp only [sub,project]
    split
    · rfl
    · rename_i hd
      rw [ha (fun i ne => same i fun e =>
        ne ((mul0 (d.get 1) ((usage a i).get 1) e).resolve_left hd))]

theorem noninterference (h : Checks Γ f t A) (σ τ : Fin n → T m)
    (live : ∀ i, Γ i = false → project 1 (σ i) = project 1 (τ i)) :
    project 1 (sub σ t) = project 1 (sub τ t) := by
  apply project_agree
  intro i ne
  apply live
  cases e : Γ i with
  | false => rfl
  | true =>
    exact (ne ((project_usage 1 t i).symm.trans (erased h i e))).elim

namespace Tests
def dup : Ix 1 := .pair (.var 0) (.var 0)
def x : T 1 := .var 0
def hidden : T 1 := .scale ghost x
def erasedCtx : Ctx 1 := fun _ => true

example : refs 0 (eval dup (.var (0 : Fin 1))) = 2 := rfl
example : refs 0 (eval .unit (.var (0 : Fin 1))) = 0 := rfl

theorem anyTemplate (g : Ix 1) : Checks erasedCtx g hidden (.app g (.var 0)) := by
  refine ⟨.hide (.var _),rfl,?_⟩
  funext i
  have : i = 0 := by omega
  subst i
  apply Grade.ext
  intro j
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> rfl

example : Checks erasedCtx dup hidden (.receipt (.pair (.var 0) (.var 0))) :=
  (beta _ dup).mp (anyTemplate dup)

example : ¬ Checks erasedCtx dup hidden (.receipt .unit) := by
  intro h
  have bad : Ix.unit = (Ix.pair (.var 0) (.var 0) : Ix 1) := h.result
  contradiction

-- Runtime occurrence of an erased slot fails even with the correct index.
example : ¬ Checks erasedCtx dup x (.app dup (.var 0)) := by
  intro h
  have bad : (1 : Q) = 0 := erased h 0 rfl
  contradiction

example : ¬ Checks erasedCtx dup (.both hidden hidden) (.app dup (.pair (.var 0) (.var 0))) := by
  intro h
  have bad : Q.many = 1 := congrArg (fun d : D => d.get 0) (congrFun h.exactUse 0)
  contradiction

-- Binder 0 is erased, slot 1 is live. Both contribute to the index.
def ctx : Ctx 2 := extend (fun _ : Fin 1 => false) true
def body : T 2 := .both (.scale ghost (.var 0)) (.var 1)
def result : Ty 2 := .app dup (.pair (.var 0) (.var 1))
theorem body_ok : Checks ctx dup body result := by
  refine ⟨.both (.hide (.var _)) (.var _),rfl,?_⟩
  funext i
  apply Grade.ext
  intro j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> rfl

-- A reference in the return type cannot discharge a linear obligation.
example : ¬ Checks ctx .unit (.var 1) (.app .unit (.var 0)) := by
  intro h
  have bad : (0 : Q) = 1 := congrArg (fun d : D => d.get 0) (congrFun h.exactUse 0)
  contradiction

def move (j : Fin 2) := plug (fun _ : Fin 1 => (0 : Fin 2)) (.var j)
def target : Ctx 2 := fun i => i == 1

theorem separate : Checks target dup (sub (move 1) body)
    (reindex (fun i => desc (move 1 i)) result) := by
  apply (open_iff body_ok (Valid.var (1 : Fin 2)) (fun _ => 0)).mpr
  funext i
  apply Grade.ext
  intro j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> rfl

-- Only one target slot: rejection cannot be due to an unused second slot.
def alias : Fin 2 → T 1 := fun _ => x
example (G : Ctx 1) : ¬ Checks G dup (sub alias body)
    (reindex (fun i => desc (alias i)) result) := by
  intro h
  have bad : Q.many = (budget G 0).get 0 :=
    congrArg (fun d : D => d.get 0) (congrFun h.exactUse 0)
  unfold budget at bad
  split at bad <;> contradiction

end Tests
end Yuta.K1b
