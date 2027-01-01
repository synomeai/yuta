import Yuta.Kernel_Budget
import Yuta.Kernel_Terms

namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (Grant Q D rank Fits Rig)

def push (x : D) (u : Uses) : Uses := fun i => Nat.casesOn i x u

-- Exact grades must agree on every branch. many allows any saturated count.
def FitsArm (r : Nat) (b k : Q) :=
  rank k ≤ 1 → rank b + r * rank k = rank k
def Pays (ms : List Grant) (b k : Uses) :=
  ∀ i c, FitsArm (descentCost ms c) ((b i).get c) ((k i).get c)

theorem FitsArm.le {r b k} (h : FitsArm r b k) : rank b ≤ rank k := by
  by_cases e : rank k ≤ 1
  · exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq (h e))
  · exact Nat.le_trans (YutaUsage.rank_le _) (Nat.lt_of_not_ge e)

/-- One slot of an elimination: every arm agrees with the total `k`, and a total
of exactly one is really used by some arm. Without the second half an
elimination whose every arm recurses could be charged once for nothing. -/
def Fair {J : Type} (r : J → Nat) (b : J → Q) (k : Q) :=
  (∀ j, FitsArm (r j) (b j) k) ∧ (k = 1 → ∃ j, b j = 1)

def Settles {J : Type} (ms : J → List Grant) (b : J → Uses) (k : Uses) :=
  ∀ i c, Fair (fun j => descentCost (ms j) c) (fun j => (b j i).get c) ((k i).get c)

abbrev Additive (F : Uses → Uses) := ∀ u v, F (plus u v) = plus (F u) (F v)

structure Linear (F : Uses → Uses) : Prop where
  add : Additive F
  scale : ∀ a u, F (times a u) = times a (F u)

theorem zeroScale (u : Uses) : times 0 u = zero := funext fun _ => YutaUsage.Rig.zm _

theorem Linear.empty {F} (l : Linear F) : F zero = zero := by
  simpa only [zeroScale] using l.scale 0 zero

theorem _root_.Yuta.Typing.idLinear : Linear (id : Uses → Uses) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Linear.comp {F G} (a : Linear F) (b : Linear G) : Linear (F ∘ G) where
  add _ _ := by simp only [Function.comp_apply,b.add,a.add]
  scale _ _ := by simp only [Function.comp_apply,b.scale,a.scale]

def calls (k : Uses) : List Grant → Uses
  | [] => zero
  | b::ms => plus (times b.weight k) (calls k ms)

theorem chargeEq (k : Uses) (ms : List Grant) (i : Nat) (c : Fin 2) :
    rank (((calls k ms) i).get c) = min 2 (descentCost ms c * rank ((k i).get c)) := by
  induction ms with
  | nil => simp [descentCost]; rfl
  | cons b ms ih =>
    change rank (b.weight.get c * (k i).get c + ((calls k ms) i).get c) = _
    rw [YutaUsage.rank_add,YutaUsage.rank_mul,ih]
    unfold descentCost
    rw [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

/-- Duplicating only the logical use is the identity exactly when
the logical channel has no ones. It equals full duplication exactly
when the runtime channel has no ones. -/
private theorem noSingle (k : Uses) (c : Fin 2) :
    (∀ i, (k i).get c ≠ 1) ↔
    plus k (times Grant.erased.weight k) = if c = 0 then k else plus k k := by
  have dup (q : Q) : q ≠ 1 ↔ q + q = q := by cases q <;> decide
  have channels (u v : Uses) : u = v ↔
      ∀ i, (u i).get 0 = (v i).get 0 ∧ (u i).get 1 = (v i).get 1 :=
    ⟨by rintro rfl i; exact ⟨rfl,rfl⟩,fun h => funext fun i =>
      YutaUsage.Grade.ext fun d => by match d with | 0 => exact (h i).1 | 1 => exact (h i).2⟩
  rw [channels]
  match c with
  | 0 =>
    change _ ↔ ∀ i, (k i).get 0 + (1 : Q) * (k i).get 0 = (k i).get 0 ∧
      (k i).get 1 + (0 : Q) * (k i).get 1 = (k i).get 1
    simp only [Rig.om,Rig.zm,Rig.az,and_true,dup]
  | 1 =>
    change _ ↔ ∀ i, (k i).get 0 + (1 : Q) * (k i).get 0 = (k i).get 0 + (k i).get 0 ∧
      (k i).get 1 + (0 : Q) * (k i).get 1 = (k i).get 1 + (k i).get 1
    simp only [Rig.om,Rig.zm,Rig.az,true_and,dup,eq_comm]

theorem Linear.once {F : Uses → Uses} (l : Linear F) {k : Uses} {i c}
    (one : (F k i).get c = 1) : ∃ j, (k j).get c = 1 := by
  apply Classical.byContradiction
  intro h
  have a := congrArg F ((noSingle k c).mp fun j e => h ⟨j,e⟩)
  rw [l.add,l.scale,apply_ite F,l.add] at a
  exact (noSingle (F k) c).mpr a i one

/-- The only removable demand is an additive idempotent. At a finite
coordinate it has to be zero, and at a saturated one it can be many. -/
theorem within_iff_padding {u v : Uses} :
    Within u v ↔ ∃ p, plus p p = p ∧ plus u p = v := by
  constructor
  · intro h
    let p : Uses := fun i =>
      ⟨fun c => if rank ((v i).get c) = 2 then .many else 0, by
        intro c d le
        have := (v i).ordered c d le
        have := YutaUsage.rank_le ((v i).get c)
        split <;> split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _ | omega⟩
    refine ⟨p,?_,?_⟩
    · funext i
      apply YutaUsage.Grade.ext
      intro c
      change (p i).get c + (p i).get c = _
      dsimp only [p]
      split <;> rfl
    · funext i
      apply YutaUsage.Grade.ext
      intro c
      change (u i).get c + (p i).get c = _
      dsimp only [p]
      have := h i c
      revert this
      cases (u i).get c <;> cases (v i).get c <;> decide
  · rintro ⟨p,idem,rfl⟩ i c
    have e := congrArg (fun w : Uses => (w i).get c) idem
    change (p i).get c + (p i).get c = (p i).get c at e
    change Usage.Small ((u i).get c) ((u i).get c + (p i).get c)
    revert e
    cases (u i).get c <;> cases (p i).get c <;> decide

theorem Additive.within {F : Uses → Uses} (l : Additive F) {u v} (h : Within u v) :
    Within (F u) (F v) := by
  obtain ⟨p,idem,rfl⟩ := within_iff_padding.mp h
  exact within_iff_padding.mpr ⟨F p,(l _ _).symm.trans (congrArg F idem),(l _ _).symm⟩

/-- Outside the frame a budget imposes no constraint, even on maps that
read infinitely many coordinates. Both channels there must be saturated. -/
def ceiling (g : Ctx) : Uses := fun i =>
  ((g[i]?).map fun b => b.mode.weight).getD Grant.reuse.weight

theorem budget_iff_within {g : Ctx} {u : Uses} : InBudget g u ↔ Within u (ceiling g) := by
  rw [← Yuta.Typing.Budget.iff_fin]
  constructor
  · intro ok i c
    unfold ceiling
    cases e : g[i]? with
    | none => apply (Usage.small_iff ..).mpr; right; match c with | 0 | 1 => rfl
    | some b => exact Usage.fits_iff.mp (ok i b e) c
  · intro h i b e
    apply Usage.fits_iff.mpr
    simpa only [ceiling,e,Option.map_some,Option.getD_some] using h i

/-- Exact grades and weakening are both preserved by addition, so the
image of one greatest demand decides universal budget preservation. -/
theorem Additive.budget_iff {F : Uses → Uses} (l : Additive F) (g h : Ctx) :
    (∀ u, InBudget g u → InBudget h (F u)) ↔ InBudget h (F (ceiling g)) :=
  ⟨fun safe => safe _ (budget_iff_within.mpr (Usage.self _)),
   fun test _ ok => budget_iff_within.mpr
     (Usage.trans (l.within (budget_iff_within.mp ok)) (budget_iff_within.mp test))⟩

theorem pays_iff_within {ms b k} : Pays ms b k ↔ Within (plus b (calls k ms)) k := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro c
  change (_ → _) ↔ (_ → (b i).get c + ((calls k ms) i).get c = _)
  apply imp_congr_right
  intro low
  rw [← YutaUsage.rank_injective.eq_iff,YutaUsage.rank_add,chargeEq]
  omega

theorem Linear.pays {F : Uses → Uses} (l : Linear F) {ms b k} (h : Pays ms b k) :
    Pays ms (F b) (F k) := by
  have recs (xs) : F (calls k xs) = calls (F k) xs := by
    induction xs with
    | nil => exact l.empty
    | cons m xs ih => rw [calls,l.add,l.scale,ih,calls]
  simpa only [pays_iff_within,l.add,recs] using l.add.within (pays_iff_within.mp h)

theorem Linear.arms {F} (l : Linear F) {J : Type} {ms : J → List Grant} {b k}
    (h : Settles ms b k) : Settles ms (fun j => F (b j)) (F k) := by
  have paid (j : J) : Pays (ms j) (F (b j)) (F k) :=
    l.pays (fun i c => (h i c).1 j)
  intro i c
  refine ⟨fun j => paid j i c,fun one => ?_⟩
  obtain ⟨a,ha⟩ := l.once one
  obtain ⟨j,hj⟩ := (h a c).2 ha
  have orig := (h a c).1 j
  have dest := paid j i c
  unfold FitsArm at orig dest
  change (b j a).get c = 1 at hj
  simp only [ha,hj] at orig
  rw [one] at dest
  refine ⟨j,YutaUsage.rank_injective ?_⟩
  change rank ((F (b j) i).get c) = rank 1
  simp only [show rank 1 = 1 by rfl,Nat.mul_one] at orig dest ⊢
  omega

def through (F : Uses → Uses) (ps : Bills) : Bills := ps.map fun p => (p.1,F p.2)

/-- `k` is a total for the arms: `Pays` for each, and no charge without a use. -/
def Bill (ps : Bills) (k : Uses) :=
  Settles (fun p : {p // p ∈ ps} => p.val.1) (fun p => p.val.2) k

theorem Bill.pays {ps k} (b : Bill ps k) {p} (mem : p ∈ ps) : Pays p.1 p.2 k :=
  fun i c => (b i c).1 ⟨p,mem⟩

theorem Linear.bill {F ps k} (l : Linear F) (b : Bill ps k) : Bill (through F ps) (F k) := by
  intro i c
  obtain ⟨x,y⟩ := l.arms b i c
  refine ⟨?_,fun e => ?_⟩
  · rintro ⟨p,mem⟩
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
    exact x ⟨q,m⟩
  · obtain ⟨⟨q,mem⟩,z⟩ := y e
    exact ⟨⟨_,List.mem_map.mpr ⟨q,mem,rfl⟩⟩,z⟩

def extend (F : Uses → Uses) (u : Uses) := push (u 0) (F (tail u))
def insert (u : Uses) := push 0 u

variable {F : Uses → Uses}
theorem Linear.extendUp (l : Linear F) : Linear (extend F) where
  add := by
    intro u v
    unfold extend
    rw [show tail (plus u v) = plus (tail u) (tail v) from rfl,l.add]
    funext i; cases i <;> rfl
  scale := by
    intro a u
    unfold extend
    rw [show tail (times a u) = times a (tail u) from rfl,l.scale]
    funext i; cases i <;> rfl

theorem insertLinear : Linear insert where
  add := by intro u v; funext i; cases i <;> rfl
  scale := by
    intro a u; funext i
    cases i with
    | zero => exact (show a * 0 = 0 by rw [YutaUsage.Rig.mc,YutaUsage.Rig.zm]).symm
    | succ => rfl

end Yuta.Metatheory
