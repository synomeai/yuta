import Yuta.Kernel_CoGeneration_Wiring
import Yuta.Kernel_CoGeneration_Boundary

/-! Finite lists index actual occurrences. Their entries need not be
distinct. Reversing the list can change the order but not the bill. -/
namespace CoGeneration.Wiring
open CompositionOrigin.Incidence
variable {A B : Type}

def bill (c : A → Nat) : List A → Nat
  | [] => 0
  | x::xs => c x + bill c xs

theorem append (c : A → Nat) (x y : List A) :
    bill c (x ++ y) = bill c x + bill c y := by
  induction x <;> simp_all [bill,Nat.add_assoc]

theorem perm (c : A → Nat) {x y : List A} (p : x.Perm y) :
    bill c x = bill c y := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [bill,ih]
  | swap => simp only [bill]; omega
  | trans _ _ a b => exact a.trans b

theorem splice (c : B → Nat) (f : A → List B) (x : List A) :
    bill c (x.flatMap f) = bill (fun a => bill c (f a)) x := by
  induction x <;> simp_all [bill,append]

variable [DecidableEq A]
def unitAt (a b : A) : Nat := if b = a then 1 else 0
def load (x : List A) (a : A) := bill (unitAt a) x
def fits (x : List A) (stock : A → Nat) := ∀ a, load x a ≤ stock a

theorem counts (xs : List A) (a : A) :
    load xs a = xs.count a := by
  unfold load
  induction xs with
  | nil => rfl
  | cons x l ih => simp [bill,unitAt,ih,List.count_cons,Nat.add_comm]

theorem exactSplit (x y : List A) (s : A → Nat) :
    fits (x ++ y) s ↔ ∃ l r, fits x l ∧ fits y r ∧ ∀ a, l a + r a = s a := by
  simp only [fits,load,append]
  constructor
  · intro h
    refine ⟨load x,fun a => s a - load x a,fun _ => Nat.le_refl _,?_,?_⟩
    all_goals intro a; specialize h a; simp only [load]; omega
  · rintro ⟨l,r,u,v,e⟩ a
    rw [← e a]
    exact Nat.add_le_add (u a) (v a)

theorem replacement (x y : List A) :
    le fits x y ↔ ∀ a, load y a ≤ load x a :=
  ⟨fun h => h (load x) (fun _ => Nat.le_refl _),
   fun h _ k a => Nat.le_trans (h a) (k a)⟩

omit [DecidableEq A] in
theorem budgetPull (f : A → List B) :
    Pulls (fun x (q : (A → Nat) × Nat) => bill q.1 x ≤ q.2)
          (fun y (q : (B → Nat) × Nat) => bill q.1 y ≤ q.2)
          (fun x => x.flatMap f) :=
  fun ⟨c,n⟩ => ⟨(fun a => bill c (f a),n),fun x => by simp only [splice]⟩

/-- Two concurrent unit requests fail on unit stock exactly when their
ports are wired to the same source. -/
theorem conflict {P : Type} (G : Net P A) (p q : P) :
    ¬ fits [G.src p,G.src q] (fun _ => 1) ↔ share G p q := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    apply h
    intro a
    unfold share at n
    simp only [load,bill,unitAt]
    split <;> split <;> grind
  · intro h k
    unfold share at h
    have a := k (G.src q)
    simp [load,bill,unitAt,h] at a

end CoGeneration.Wiring

namespace CoGeneration.Kernel.Replace
open Wiring

/-- The name supplied at a leaf may be a whole trace of open requests.
A local let evaluates the left side once, then supplies a free read. -/
def emit {A : Type} : Expr → (Nat → List A) → List A
  | .empty, _ => []
  | .var i, d => d i
  | .push _ x, d => emit x d
  | .cat x y, d => emit x d ++ emit y d
  | .bind x y, d => emit x d ++ emit y (cons [] d)

def ports (x : Expr) := emit x (fun i => [i])

def portsAlg {A : Type} : Alg S (fun _ => (Nat → List A) → List A)
  | _, .nil, _ | _, .ext .., _ | _, .empty .., _ => fun _ => []
  | _, .var _ i .., _ => fun d => d i
  | _, .push .., k => k ()
  | _, .cat .., k => fun d => k false d ++ k true d
  | _, .bind .., k => fun d => k false d ++ k true (cons [] d)

theorem generatedPorts (i) (t : Tree S i) :
    ports (raw i) = fold portsAlg i t (fun j => [j]) := by
  have h := (initial (fun j _ => emit (raw j)) (portsAlg (A := Nat))).mp (by
    intro j a k
    change Rule _ at a
    cases a <;> rfl)
  exact congrFun (congrFun (congrFun h i) t) _

theorem emitRen {A} (x : Expr) (r : Nat → Nat) (d : Nat → List A) :
    emit (ren x r) d = emit x (d ∘ r) := by
  induction x generalizing r d with
  | bind x y u v =>
    have e : cons [] d ∘ bump r = cons [] (d ∘ r) := by funext i; cases i <;> rfl
    unfold bump at e
    simp only [ren,walk,emit,u,v,e]
  | _ => simp_all only [ren,walk,emit,Function.comp_apply]

theorem emitSub {A} (x : Expr) (s : Nat → Expr) (d : Nat → List A) :
    emit (sub x s) d = emit x (fun i => emit (s i) d) := by
  induction x generalizing s d with
  | bind x y u v =>
    have e : (fun i => emit (lift s i) (cons [] d)) = cons [] (fun i => emit (s i) d) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact emitRen (s i) Nat.succ (cons [] d)
    unfold lift at e
    simp only [sub,walk,emit,u,v,e]
  | _ => simp_all only [sub,walk,emit,id_eq]

theorem flatten {A B : Type} (x : Expr) (d : Nat → List A) (f : A → List B) :
    (emit x d).flatMap f = emit x (fun i => (d i).flatMap f) := by
  induction x generalizing d with
  | bind x y u v =>
    have e : (fun i => (cons [] d i).flatMap f) = cons [] (fun i => (d i).flatMap f) := by
      funext i; cases i <;> rfl
    simp only [emit,List.flatMap_append,u,v,e]
  | _ => simp_all [emit]

theorem graft (x : Expr) (s : Nat → Expr) :
    ports (sub x s) = (ports x).flatMap (fun i => ports (s i)) := by
  simp [ports,emitSub,flatten]


def base : Expr → Nat
  | .empty | .var _ => 0
  | .push _ x => base x + 1
  | .cat x y | .bind x y => base x + base y

theorem account (x : Expr) (d : Input) {A} (c : A → Nat) (r : Nat → List A)
    (h : ∀ i, (d i).2 = bill c (r i)) :
    (eval x d).2 = base x + bill c (emit x r) := by
  induction x generalizing d r with
  | empty => rfl
  | var i => simp [eval,base,emit,h]
  | push b x u => simp only [eval,base,emit,u d r h]; omega
  | cat x y u v => simp only [eval,base,emit,append,u d r h,v d r h]; omega
  | bind x y u v =>
    have a := v (extend (eval x d).1 d) (cons [] r) (by
      intro i
      cases i with
      | zero => rfl
      | succ i => exact h i)
    simp only [eval,base,emit,append,u d r h,a]
    omega

theorem cost (x : Expr) (d : Input) :
    (eval x d).2 = base x + bill (fun i => (d i).2) (ports x) :=
  account x d _ (fun i => [i]) (fun _ => rfl)

theorem occurrences (x : Expr) (i : Nat) :
    uses x i = load (ports x) i := by
  let d : Input := fun _ => ([],0)
  let e : Input := fun j => ([],unitAt i j)
  have h := congrArg Prod.snd (delta x d e i 1 (by intro j; simp [d,e,unitAt]))
  have z : (eval x d).2 = base x := by
    have a := account x d (fun _ : Nat => 0) (fun _ => []) (fun _ => rfl)
    have zero (l : List Nat) : bill (fun _ => 0) l = 0 := by
      induction l <;> simp_all only [bill,Nat.zero_add]
    rw [zero] at a
    exact a
  change (eval x e).2 = (eval x d).2 + uses x i * 1 at h
  rw [cost x e,z,Nat.mul_one] at h
  exact (Nat.add_left_cancel h).symm

theorem chain (x : Expr) (s : Nat → Expr) (j : Nat) :
    uses (sub x s) j = bill (fun i => uses (s i) j) (ports x) := by
  simp only [occurrences,load,graft,splice]

/-- The resource figure in Replace.fundamental calculated directly
from the original ports, including ignored and repeated arguments. -/
theorem runIff {g d : Ctx} {x : Expr} {n} {s : Nat → Expr}
    (t : Tree S (.vec g x n)) (m : Typed g d s) (v : Env d) (h : Nat) :
    (run (store d v) (sub x s) h).isSome = true ↔
      base x + bill (fun i => (eval (s i) (input d v)).2) (ports x) ≤ h := by
  obtain ⟨p⟩ := build _ _ _ _ (typed _ t d s _ (prices m v))
  have e := congrArg Prod.snd ((evalSub x s (input d v)).symm.trans (agrees _ p v))
  change (eval x (route s (input d v))).2 = fold charge _ p at e
  rw [cost] at e
  rw [correct _ p v,← e]
  simp only [pay,route]
  by_cases k : base x + bill (fun i => (eval (s i) (input d v)).2) (ports x) ≤ h <;> simp [k]

theorem orderGap :
    ports (.cat (.var 0) (.var 1)) ≠ ports (.cat (.var 1) (.var 0)) ∧
    (∀ c, bill c (ports (.cat (.var 0) (.var 1))) =
      bill c (ports (.cat (.var 1) (.var 0)))) ∧
    run [[true],[false]] (.cat (.var 0) (.var 1)) 0 ≠
      run [[true],[false]] (.cat (.var 1) (.var 0)) 0 :=
  ⟨by decide,fun c => Nat.add_comm (c 0) (c 1),by decide⟩

end CoGeneration.Kernel.Replace

namespace CoGeneration.Wiring
variable {P V A : Type} [DecidableEq A]

/-- Two requests compete for one slot per physical location only if
they overlap and their producers map to the same location. -/
theorem collision (G : Net P V) (slot : V → A) (p q : P) :
    (∃ c, live G p c ∧ live G q c ∧
      ¬ fits [slot (G.src p),slot (G.src q)] (fun _ => 1)) ↔
    slot (G.src p) = slot (G.src q) ∧
      ∀ u v, (u = p ∨ u = q) → (v = p ∨ v = q) → ¬ Reach G (G.dst u) (G.src v) := by
  have k := conflict (P := P) (A := A) ⟨slot ∘ G.src,slot ∘ G.dst⟩ p q
  rw [← overlap G]
  constructor
  · exact fun ⟨c,a,b,h⟩ => ⟨k.mp h,c,a,b⟩
  · exact fun ⟨e,c,a,b⟩ => ⟨c,a,b,k.mpr e⟩

end CoGeneration.Wiring
