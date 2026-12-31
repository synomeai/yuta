import Yuta.Kernel.Terms

namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (Grant Q D rank Fits)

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

theorem FitsArm.add {r} {b k b' k' : Q} (h : FitsArm r b k) (j : FitsArm r b' k') :
    FitsArm r (b+b') (k+k') := by
  unfold FitsArm at *
  rw [YutaUsage.rank_add,YutaUsage.rank_add]
  cases k <;> cases k' <;> simp [rank] at * <;> omega

theorem FitsArm.scale {r} {b k : Q} (h : FitsArm r b k) (a : Q) :
    FitsArm r (a*b) (a*k) := by
  unfold FitsArm at *
  rw [YutaUsage.rank_mul,YutaUsage.rank_mul]
  cases a <;> cases k <;> simp [rank] at * <;> omega

/-- One slot of an elimination: every arm agrees with the total `k`, and a total
of exactly one is really used by some arm. Without the second half an
elimination whose every arm recurses could be charged once for nothing. -/
def Fair {J : Type} (r : J → Nat) (b : J → Q) (k : Q) :=
  (∀ j, FitsArm (r j) (b j) k) ∧ (k = 1 → ∃ j, b j = 1)

namespace Fair
variable {J : Type} {r : J → Nat} {b b' : J → Q} {k k' : Q}
theorem zero : Fair r (fun _ => 0) 0 :=
  ⟨fun _ => by simp [FitsArm,show rank 0 = 0 by rfl],fun h => by cases h⟩
theorem add (h : Fair r b k) (l : Fair r b' k') : Fair r (fun j => b j + b' j) (k+k') := by
  refine ⟨fun j => (h.1 j).add (l.1 j),fun e => ?_⟩
  have split : ∀ x y : Q, x + y = 1 → (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
    intro x y; cases x <;> cases y <;> decide
  have none {r b} (h : FitsArm r b 0) : b = 0 :=
    YutaUsage.rank_injective (Nat.le_antisymm h.le (Nat.zero_le _))
  rcases split _ _ e with ⟨x,rfl⟩ | ⟨rfl,y⟩
  · obtain ⟨j,z⟩ := h.2 x
    exact ⟨j,by change b j + b' j = 1; rw [z,none (l.1 j)]; rfl⟩
  · obtain ⟨j,z⟩ := l.2 y
    exact ⟨j,by change b j + b' j = 1; rw [z,none (h.1 j)]; rfl⟩
theorem scale (h : Fair r b k) (a : Q) : Fair r (fun j => a * b j) (a*k) := by
  refine ⟨fun j => (h.1 j).scale a,fun e => ?_⟩
  have both : ∀ x y : Q, x * y = 1 → x = 1 ∧ y = 1 := by
    intro x y; cases x <;> cases y <;> decide
  obtain ⟨rfl,y⟩ := both _ _ e
  obtain ⟨j,z⟩ := h.2 y
  exact ⟨j,by change 1 * b j = 1; rw [z]; rfl⟩
end Fair

def Settles {J : Type} (ms : J → List Grant) (b : J → Uses) (k : Uses) :=
  ∀ i c, Fair (fun j => descentCost (ms j) c) (fun j => (b j i).get c) ((k i).get c)

structure Linear (F : Uses → Uses) : Prop where
  add : ∀ u v, F (plus u v) = plus (F u) (F v)
  scale : ∀ a u, F (times a u) = times a (F u)
  arms : ∀ {J : Type} {ms : J → List Grant} {b k}, Settles ms b k → Settles ms (fun j => F (b j)) (F k)

theorem zeroScale (u : Uses) : times 0 u = zero := funext fun _ => YutaUsage.Rig.zm _

theorem Linear.empty {F} (l : Linear F) : F zero = zero := by
  simpa only [zeroScale] using l.scale 0 zero

theorem _root_.Yuta.Typing.idLinear : Linear (id : Uses → Uses) := ⟨fun _ _ => rfl,fun _ _ => rfl,fun h => h⟩

theorem Linear.comp {F G} (a : Linear F) (b : Linear G) : Linear (F ∘ G) where
  add _ _ := by simp only [Function.comp_apply,b.add,a.add]
  scale _ _ := by simp only [Function.comp_apply,b.scale,a.scale]
  arms h := a.arms (b.arms h)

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
  arms := by
    intro J ms b k h i c
    cases i with
    | zero => exact h 0 c
    | succ i => exact l.arms (b := fun j => tail (b j)) (k := tail k) (fun j => h (j+1)) i c

theorem insertLinear : Linear insert where
  add := by intro u v; funext i; cases i <;> rfl
  scale := by
    intro a u; funext i
    cases i with
    | zero => exact (show a * 0 = 0 by rw [YutaUsage.Rig.mc,YutaUsage.Rig.zm]).symm
    | succ => rfl
  arms := by
    intro J ms b k h i c
    cases i with
    | zero => exact .zero
    | succ i => exact h i c

end Yuta.Metatheory
