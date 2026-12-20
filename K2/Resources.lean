import K2.Infer
import K2.Capture

/-! Resource checking for exact Pi types. Demand is a conservative
    summary over a function's declared argument contract. -/
namespace Yuta.K2
open K1 Mixed
variable {n : Nat}

-- Conservative until abstract providers and conversion are available.
def shareable : Term n → Bool
  | .univ _ | .pi .many .. => true
  | _ => false

def permits (b : Mode) (A : Term n) : Bool :=
  match b with
  | .reuse | .ghostReuse => shareable A
  | _ => true

-- Check nested contracts even inside type annotations and context entries.
def contracts : {n : Nat} → Term n → Bool
  | _, .univ _ | _, .var _ => true
  | _, .pi _ b a t | _, .lam _ b a t => permits b a && contracts a && contracts t
  | _, .app f x => contracts f && contracts x

def declarations : {n : Nat} → Ctx n → Bool
  | _, .nil => true
  | _, .bind g b a => declarations g && permits b a && contracts a

def Within (b : Mode) (q : D) :=
  ∀ c, rank ((lo b).get c) ≤ rank (q.get c) ∧ rank (q.get c) ≤ rank ((hi b).get c)

instance (b : Mode) (q : D) : Decidable (Within b q) := by unfold Within; infer_instance
instance (G : Env n) (v : Demand n) : Decidable (Free G v) := by unfold Free; infer_instance
instance (G : Env n) (v : Demand n) : Decidable (OK G v) := by unfold OK; infer_instance

def outer (v : Demand (n+1)) : Demand n := fun i => v i.succ
def combine (b : Mode) (f x : Demand n) : Demand n := fun i => f i + hi b * x i

inductive Uses : {n : Nat} → Ctx n → Term n → Demand n → Prop where
  | univ : Uses Γ (.univ i) (fun _ => 0)
  | pi : Uses Γ (.pi k b A B) (fun _ => 0)
  | var (i) : Uses Γ (.var i) (basis i)
  | lam : Uses (.bind Γ b A) t v → Within b (v 0) →
      (k = .many → Dup (modes Γ) (outer v)) →
      Uses Γ (.lam k b A t) (outer v)
  | app : Has Γ f (.pi k b A B) → Uses Γ f u → Uses Γ x v →
      Uses Γ (.app f x) (combine b u v)

variable {Γ : Ctx n} {t A : Term n} {d : Demand n}

def measure {n : Nat} (Γ : Ctx n) : Term n → Option (Demand n)
  | .univ _ | .pi .. => some (fun _ => 0)
  | .var i => some (basis i)
  | .lam k b A t =>
    match measure (.bind Γ b A) t with
    | none => none
    | some v =>
      if Within b (v 0) ∧ (k = .many → Dup (modes Γ) (outer v)) then some (outer v)
      else none
  | .app f x =>
    match infer Γ f, measure Γ f, measure Γ x with
    | some (.pi _ b _ _), some u, some v => some (combine b u v)
    | _, _, _ => none

theorem Uses.complete (p : Uses Γ t d) : measure Γ t = some d := by
  induction p with
  | univ | pi | var => rfl
  | lam _ w cap ih =>
    simp only [measure,ih]
    simp [w]; exact cap
  | app h _ _ a x => simp [measure,K2.complete h,a,x]

theorem measureSound (e : measure Γ t = some d) : Uses Γ t d := by
  induction t with
  | univ => rw [measure] at e; cases e; exact .univ
  | pi => rw [measure] at e; cases e; exact .pi
  | var => rw [measure] at e; cases e; exact .var _
  | lam _ _ _ _ _ ih =>
    rw [measure] at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    rename_i ok
    cases e
    exact .lam (ih ‹_›) ok.1 ok.2
  | app _ _ a x =>
    rw [measure] at e
    split at e <;> try contradiction
    cases e; exact .app (sound ‹_›) (a ‹_›) (x ‹_›)

def ResourceChecked (Γ : Ctx n) (t A : Term n) :=
  Checked Γ t A ∧ declarations Γ = true ∧ contracts t = true ∧
    ∃ v, Uses Γ t v ∧ OK (modes Γ) v

def check (Γ : Ctx n) (t : Term n) : Option (Term n) :=
  if declarations Γ && contracts t then
    match measure Γ t with
    | some v => if OK (modes Γ) v then checkType Γ t else none
    | none => none
  else none

theorem check_exact : check Γ t = some A ↔ ResourceChecked Γ t A := by
  constructor
  · intro e
    unfold check at e
    split at e <;> try contradiction
    rename_i dc
    split at e <;> try contradiction
    rename_i v hv
    split at e <;> try contradiction
    rename_i ok
    exact ⟨checkType_exact.mp e,(Bool.and_eq_true _ _).mp dc |>.1,
      (Bool.and_eq_true _ _).mp dc |>.2,v,measureSound hv,ok⟩
  · rintro ⟨p,g,c,v,w,ok⟩
    simp [check,g,c,w.complete,ok,checkType_exact.mpr p]

theorem reusable_no_capture {a : Term n} {body : Term (n+1)}
    (p : Uses Γ (.lam .many b a body) d) (i : Fin n)
    (h : modes Γ i = .linear ∨ modes Γ i = .erased) : d i = 0 := by
  cases p with
  | lam _ _ cap => exact (cap rfl).zero i h

theorem Within.exact {b : Mode} {q : D} (w : Within b q)
    (lin : b = .linear ∨ b = .erased) : q = lo b := by
  have e : hi b = lo b := by rcases lin with rfl|rfl <;> rfl
  apply Grade.ext
  intro c
  have h := w c
  rw [e] at h
  have a := Nat.le_antisymm h.2 h.1
  generalize q.get c = x at *
  generalize (lo b).get c = y at *
  cases x <;> cases y <;> first | rfl | contradiction

theorem accepted_linear (h : check Γ t = some A) (i : Fin n)
    (lin : modes Γ i = .linear ∨ modes Γ i = .erased) :
    ∃ v, measure Γ t = some v ∧ v i = lo (modes Γ i) := by
  obtain ⟨_,_,_,v,w,l,u⟩ := check_exact.mp h
  have ok : Within (modes Γ i) (v i) := fun c => ⟨l i c,u i c⟩
  exact ⟨v,w.complete,ok.exact lin⟩

-- For a slot with an exact linear bound, an unbounded contribution
-- would saturate the count, so the argument cannot contribute there.
private theorem channelSafe (l h q a x : Q) (shape : l = h ∨ (l = 0 ∧ h = .many))
    (range : rank l ≤ rank q ∧ rank q ≤ rank h)
    (low : Q) (lowShape : low = 0 ∨ low = 1)
    (fit : rank low ≤ rank (a + h * x)) (upper : Q)
    (fit' : rank (a + h * x) ≤ rank upper) (tight : low = 1 → upper = 1) :
    rank low ≤ rank (a + q * x) ∧ rank (a + q * x) ≤ rank upper := by
  rcases shape with rfl|⟨rfl,rfl⟩
  · have e := Nat.le_antisymm range.2 range.1
    have eq : q = l := by cases q <;> cases l <;> first | rfl | contradiction
    rw [eq]; exact ⟨fit,fit'⟩
  · have high := Nat.le_trans (addMono a a _ _ (Nat.le_refl _) (mulMono q .many x x range.2 (Nat.le_refl _))) fit'
    refine ⟨?_,high⟩
    rcases lowShape with rfl|rfl
    · exact Nat.zero_le _
    · have := tight rfl
      subst upper
      cases a <;> cases x <;> cases q <;> first | decide | contradiction

-- Using the upper endpoint in an application suffices for every
-- realization of the parameter contract, including zero uses.
theorem combine_safe {G : Env n} {u v : Demand n} {b : Mode} {q : D}
    (ok : OK G (combine b u v)) (w : Within b q) :
    OK G (fun i => u i + q * v i) := by
  have h (i : Fin n) (c : Fin 2) :=
    channelSafe ((lo b).get c) ((hi b).get c) (q.get c) ((u i).get c) ((v i).get c)
      (by rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> cases b <;> decide)
      (w c) ((lo (G i)).get c)
      (by rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> cases G i <;> decide)
      (ok.1 i c) ((hi (G i)).get c) (ok.2 i c)
      (by rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> cases G i <;> decide)
  exact ⟨fun i c => (h i c).1, fun i c => (h i c).2⟩

variable {G : Env n} {v : Demand n}

-- Unlike runtime visibility, consumption bounds descend into erased arguments.
def ConsumptionOK (G : Env n) (v : Demand n) :=
  ∀ i, rank ((v i).get 0) ≤ rank ((hi (G i)).get 0)

theorem consumptionUpper (h : Below v (hi ∘ G)) : ConsumptionOK G v :=
  fun i => h i 0

theorem consumptionBody {b : Mode} {w : Demand (n+1)}
    (h : ConsumptionOK G (outer w)) (arg : Within b (w 0)) :
    ConsumptionOK (extendEnv b G) w := by
  intro i
  cases i using Fin.cases with
  | zero => exact (arg 0).2
  | succ j => exact h j

theorem consumptionApp {b : Mode} {u : Demand n} (h : ConsumptionOK G (combine b u v)) :
    ConsumptionOK G u ∧ ConsumptionOK G v := by
  have parts (i : Fin n) :
      rank ((u i).get 0) ≤ rank ((hi (G i)).get 0) ∧
      rank ((v i).get 0) ≤ rank ((hi (G i)).get 0) := by
    have a : rank ((u i).get 0 + (hi b).get 0 * (v i).get 0) ≤ rank ((hi (G i)).get 0) := h i
    have mono (x y : Q) :
        rank x ≤ rank (x + (hi b).get 0 * y) ∧ rank y ≤ rank (x + (hi b).get 0 * y) := by
      cases b <;> cases x <;> cases y <;> decide
    exact ⟨Nat.le_trans (mono _ _).1 a,Nat.le_trans (mono _ _).2 a⟩
  exact ⟨fun i => (parts i).1,fun i => (parts i).2⟩

-- If a parameter can be repeated, a well-budgeted application cannot
-- supply an argument consuming a linear slot. This uses consumption only.
theorem argumentDup {u : Demand n} {b : Mode} (many : (hi b).get 0 = .many)
    (h : ConsumptionOK G (combine b u v)) : Dup G v := by
  intro i
  have a : rank ((u i).get 0 + (hi b).get 0 * (v i).get 0) ≤ rank ((hi (G i)).get 0) := h i
  rw [many] at a
  generalize (u i).get 0 = x at *
  generalize (v i).get 0 = y at *
  generalize (hi (G i)).get 0 = z at *
  cases x <;> cases y <;> cases z <;> first | decide | contradiction

-- Substituting into a reusable closure: either the bound variable was
-- linear and cannot be captured, or its image must be duplicable.
theorem captureSub {u : Demand (n+1)} {b : Mode}
    (h : Dup (extendEnv b G) u) (image : (hi b).get 0 = .many → Dup G v) :
    Dup G (fun i => u i.succ + u 0 * v i) := by
  intro i
  rcases h i.succ with free|zero
  · exact .inl free
  · rcases h 0 with many|absent
    · rcases image many i with allow|z
      · exact .inl allow
      · right
        change (u i.succ).get 0 + (u 0).get 0 * (v i).get 0 = 0
        rw [zero,z,Rig.mc _ 0,Rig.zm,Rig.za]
    · right
      change (u i.succ).get 0 + (u 0).get 0 * (v i).get 0 = 0
      rw [zero,absent,Rig.zm,Rig.za]

end Yuta.K2
