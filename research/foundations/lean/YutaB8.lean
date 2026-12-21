import YutaB7
import K11.H.Allocation

namespace Yuta.B8
namespace Wire
variable {I O P Q S T U : Type}
abbrev Stream (I : Type) := Nat → I
abbrev Strategy (I O S : Type) := S → I → O × S

def state (p : Strategy I O S) (s : S) (x : Stream I) : Nat → S
  | 0 => s
  | n+1 => (p (state p s x n) (x n)).2
def run (p : Strategy I O S) (s : S) (x : Stream I) (n : Nat) := (p (state p s x n) (x n)).1
def causal (f : Stream I → Stream O) :=
  ∀ x y n, (∀ i, i ≤ n → x i = y i) → f x n = f y n

theorem historyEq (p : Strategy I O S) (s : S) (x y : Stream I) (n : Nat)
    (h : ∀ i, i < n → x i = y i) : state p s x n = state p s y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,state,ih (fun i e => h i (by omega)),h n (by omega)]

theorem physical (p : Strategy I O S) (s : S) : causal (run p s) := by
  intro x y n e
  unfold run
  rw [historyEq p s x y n (fun i k => e i (by omega)),e n (Nat.le_refl _)]

-- Replay a historyEq with a fixed filler for the unobserved future.
def record (f : Stream I → Stream O) : Strategy I O (Nat × Stream I) :=
  fun (n,h) a =>
    let h' := fun j => if j = n then a else h j
    (f h' n,(n+1,h'))

theorem realizes (f : Stream I → Stream O) (h : causal f) (pad : I) :
    run (record f) (0,fun _ => pad) = f := by
  funext x n
  let z := (0,fun _ : Nat => pad)
  have inv (i : Nat) :
      (state (record f) z x i).1 = i ∧ ∀ j, j < i → (state (record f) z x i).2 j = x j := by
    induction i with
    | zero => exact ⟨rfl,fun j e => by omega⟩
    | succ i ih =>
      simp only [state,record,ih.1]
      refine ⟨trivial,?_⟩
      intro j le
      split
      · subst j; rfl
      · exact ih.2 j (by omega)
  change run (record f) z x n = _
  simp only [run,record,(inv n).1]
  apply h
  intro i le
  split
  · subst i; rfl
  · exact (inv n).2 i (by omega)

theorem characterization (f : Stream I → Stream O) (pad : I) :
    causal f ↔ ∃ (S : Type) (p : Strategy I O S) (s : S), run p s = f := by
  constructor
  · exact fun h => ⟨_,_,_,realizes f h pad⟩
  · rintro ⟨_,p,s,rfl⟩; exact physical p s

def series (p : Strategy I O S) (q : Strategy O P T) : Strategy I P (S × T) :=
  fun (s,t) i =>
    let (o,u) := p s i
    let (v,w) := q t o
    (v,(u,w))

theorem composed (p : Strategy I O S) (q : Strategy O P T) (s : S) (t : T) (x : Stream I) :
    run (series p q) (s,t) x = run q t (run p s x) := by
  have inv (n : Nat) : state (series p q) (s,t) x n =
      (state p s x n,state q t (run p s x) n) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [state,ih,series,run]
  funext n
  unfold run
  rw [inv]; rfl

theorem assoc (p : Strategy I O S) (q : Strategy O P T) (r : Strategy P Q U)
    (s : S) (t : T) (u : U) (x : Stream I) :
    run (series (series p q) r) ((s,t),u) x = run (series p (series q r)) (s,t,u) x := by
  simp only [composed]

def strict (f : Stream I → Stream O) :=
  ∀ x y n, (∀ i, i < n → x i = y i) → f x n = f y n

-- The controller acts before the current reply. The environment sees its command.
def loop (p : Stream O → Stream I) (q : Stream I → Stream O) (pad : O) : Nat → Stream O
  | 0 => fun _ => pad
  | n+1 => q (p (loop p q pad n))
theorem uniqueLoop (p : Stream O → Stream I) (q : Stream I → Stream O) (pad : O)
    (hp : strict p) (hq : causal q) :
    ∃ y, y = q (p y) ∧ ∀ z, z = q (p z) → z = y := by
  have slow : strict (q ∘ p) := by
    intro x y n h
    exact hq _ _ n (fun i e => hp x y i (fun j l => h j (by omega)))
  let y := fun n => loop p q pad (n+1) n
  have stable (k : Nat) : ∀ i, i < k → loop p q pad k i = y i := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hi
      cases k with
      | zero => omega
      | succ k =>
        exact slow (loop p q pad k) (loop p q pad i) i
          (fun j l => (ih k (by omega) j (by omega)).trans (ih i hi j l).symm)
  have fix : y = q (p y) := funext fun n => slow _ _ n (stable n)
  refine ⟨y,fix,?_⟩
  intro z hz
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih => exact (congrFun hz n).trans ((slow z y n ih).trans (congrFun fix n).symm)

theorem instant : (¬ ∃ x : Bool, x = !x) ∧ (∃ x y : Bool, x ≠ y ∧ x = id x ∧ y = id y) := by
  decide
end Wire
end Yuta.B8
namespace Yuta.B8
namespace Play
open B7.Game Wire
variable {S : Type}
def driver (g : Arena S) (p : Plan S) : Strategy Bool Nat S :=
  fun x b => (p.choose x,g.next x (p.choose x) b)
theorem early (g : Arena S) (p : Plan S) (s : S) : strict (run (driver g p) s) := by
  intro x y n h
  exact congrArg p.choose (historyEq (driver g p) s x y n h)
theorem adaptive (g : Arena S) (c : Certificate S g) (s : S) (h : c.plan.inside s = true)
    (env : Stream Nat → Stream Bool) (hc : causal env) :
    ∃ b, b = env (run (driver g c.plan) s b) ∧
      (∀ z, z = env (run (driver g c.plan) s z) → z = b) ∧
      wins g (B7.Game.state g c.plan s b) := by
  obtain ⟨b,e,u⟩ := uniqueLoop _ env false (early g c.plan s) hc
  exact ⟨b,e,u,generated g c s h b⟩
end Play

namespace Contract
variable {P E X A B : Type}
def meets (R : P → E → Prop) (D : E → Prop) (p : P) := ∀ e, D e → R p e
def feasible (R : P → E → Prop) (D : E → Prop) := ∃ p, meets R D p
def greatest (R : P → E → Prop) (D : E → Prop) :=
  feasible R D ∧ ∀ C, feasible R C → ∀ e, C e → D e
theorem fixed (R : P → E → Prop) (p : P) : meets R (R p) p := fun _ h => h
theorem criterion (R : P → E → Prop) (D : E → Prop) :
    greatest R D ↔ feasible R D ∧ ∀ e, D e ↔ ∃ p, R p e := by
  constructor
  · rintro ⟨⟨p,h⟩,m⟩
    refine ⟨⟨p,h⟩,fun e => ⟨fun d => ⟨p,h e d⟩,?_⟩⟩
    rintro ⟨q,r⟩
    exact m _ ⟨q,fixed R q⟩ e r
  · rintro ⟨h,u⟩
    refine ⟨h,?_⟩
    rintro C ⟨p,t⟩ e d
    exact (u e).mpr ⟨p,t e d⟩

def compose (join : A → B → P) (F : A → Prop) (G : B → Prop) (p : P) :=
  ∃ a b, F a ∧ G b ∧ join a b = p
theorem refine (join : A → B → P) {F F' : A → Prop} {G G' : B → Prop}
    (l : ∀ a, F' a → F a) (r : ∀ b, G' b → G b) :
    ∀ p, compose join F' G' p → compose join F G p := by
  rintro p ⟨a,b,u,v,e⟩
  exact ⟨a,b,l a u,r b v,e⟩

theorem localRule (x : E → X) (R : E → A → Prop) :
    (∃ p : X → A, ∀ w, R w (p (x w))) ↔ ∀ v, ∃ a, ∀ w, x w = v → R w a := by
  constructor
  · rintro ⟨p,h⟩ v
    exact ⟨p v,fun w e => e ▸ h w⟩
  · intro h
    exact ⟨fun v => (h v).choose,fun w => (h (x w)).choose_spec w rfl⟩
theorem splitRule {Y : Type} (x : E → X) (y : E → Y) (R : E → A → B → Prop) :
    (∃ p : X → A, ∃ q : Y → B, ∀ w, R w (p (x w)) (q (y w))) ↔
    ∃ p : X → A, ∀ v, ∃ b, ∀ w, y w = v → R w (p (x w)) b :=
  exists_congr fun p => localRule y (fun w => R w (p (x w)))
end Contract

namespace Keys
open K11.H.Allocation Contract
variable {k : Nat}
def legal (a w : Fin k) := check linearPair (handles w a) = true
theorem missing (D : Fin k → Prop) : feasible legal D ↔ ∃ a, ¬ D a := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,fun d => (twoKeys a a).mp (h a d) rfl⟩
  · rintro ⟨a,h⟩
    exact ⟨a,fun w d => (twoKeys w a).mpr (fun e => h (e ▸ d))⟩
theorem noGreatest (x y : Fin k) (ne : x ≠ y) (D : Fin k → Prop) : ¬ greatest legal D := by
  intro g
  obtain ⟨a,h⟩ := (missing D).mp g.1
  apply h
  apply ((criterion legal D).mp g).2 a |>.mpr
  by_cases e : a = x
  · exact ⟨y,(twoKeys a y).mpr (e.symm ▸ ne)⟩
  · exact ⟨x,(twoKeys a x).mpr e⟩
theorem signal {M : Type} (m : Fin k → M) (x : Fin k) :
    (∃ q : M → Fin k, ∀ w, legal (q (m w)) w) ↔ ∃ y, m y ≠ m x := by
  classical
  constructor
  · rintro ⟨q,h⟩
    refine ⟨q (m x),fun e => ?_⟩
    have t := h (q (m x))
    rw [e] at t
    exact (twoKeys _ _).mp t rfl
  · rintro ⟨y,h⟩
    refine ⟨fun v => if v = m x then y else x,fun w => (twoKeys _ _).mpr ?_⟩
    dsimp only; split <;> intro e <;> subst w <;> contradiction
end Keys
end Yuta.B8
namespace Yuta.B8.Cycle
open B7.Trace
variable {S : Type}
def orbit (step : S → S) (s : S) : Nat → S
  | 0 => s
  | n+1 => step (orbit step s n)
theorem exactCycle (step : S → S) (s : S) (hit : S → Prop) (i j : Nat)
    (lt : i < j) (eq : orbit step s i = orbit step s j) :
    often (fun n => hit (orbit step s n)) ↔ ∃ n, i ≤ n ∧ n < j ∧ hit (orbit step s n) := by
  have period (k : Nat) : orbit step s (i+k) = orbit step s (j+k) := by
    induction k with
    | zero => exact eq
    | succ k ih => exact congrArg step ih
  constructor
  · intro h
    obtain ⟨n,l,e⟩ := h i
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases t : n < j
      · exact ⟨n,l,t,e⟩
      · have p := period (n-j)
        rw [show j+(n-j) = n by omega] at p
        exact ih (i+(n-j)) (by omega) (by omega) (p.symm ▸ e)
  · rintro ⟨n,l,_,e⟩ m
    have up (a : Nat) : ∃ k, a ≤ k ∧ i ≤ k ∧ hit (orbit step s k) := by
      induction a with
      | zero => exact ⟨n,by omega,l,e⟩
      | succ a ih =>
        obtain ⟨k,r,u,v⟩ := ih
        have p := period (k-i)
        rw [show i+(k-i) = k by omega] at p
        exact ⟨j+(k-i),by omega,by omega,p ▸ v⟩
    obtain ⟨k,t,_,v⟩ := up m
    exact ⟨k,t,v⟩
end Yuta.B8.Cycle

namespace Yuta.B8.Routing
open K11.H.Allocation
def key (b : Bool) : Fin 2 := if b then 1 else 0
def ok (x y a b : Bool) :=
  check linearPair (handles (key a) (key (if x && y then b else !b))) = true
theorem parity (x y a b : Bool) : ok x y a b ↔ xor a b = (x && y) := by
  unfold ok
  rw [twoKeys]
  cases x <;> cases y <;> cases a <;> cases b <;> decide
theorem enough {M : Type} (m : Bool → M) :
    (∃ f : Bool → Bool, ∃ g : M → Bool → Bool, ∀ x y, ok x y (f x) (g (m x) y)) ↔
    m false ≠ m true := by
  classical
  simp only [parity]
  constructor
  · rintro ⟨f,g,h⟩ e
    have t : ∀ a c b d : Bool, ¬ (xor a b = false ∧ xor a d = false ∧
        xor c b = false ∧ xor c d = true) := by decide
    have u := h false false
    have v := h false true
    rw [e] at u v
    exact t _ _ _ _ ⟨u,v,h true false,h true true⟩
  · intro e
    refine ⟨fun _ => false,fun v y => if v = m true then y else false,?_⟩
    intro x y
    cases x <;> simp [e]
theorem proper (i j : Bool) :
    ∃ f g : Bool → Bool, ∀ x y, (x,y) ≠ (i,j) → ok x y (f x) (g y) := by
  simp only [parity]
  refine ⟨fun x => x && !j,fun y => xor (y && !i) (!i && !j),?_⟩
  cases i <;> cases j <;> decide
end Yuta.B8.Routing
namespace Yuta.B8.Contract
variable {W X Y A B : Type}
def uniform (x : W → X) (f : W → A) := ∀ u v, x u = x v → f u = f v
theorem factor [Inhabited A] (x : W → X) (f : W → A) :
    (∃ p : X → A, ∀ w, f w = p (x w)) ↔ uniform x f := by
  rw [localRule x (fun w a => f w = a)]
  constructor
  · intro h u v e
    obtain ⟨a,t⟩ := h (x v)
    exact (t u e).trans (t v rfl).symm
  · intro h v
    by_cases e : ∃ w, x w = v
    · obtain ⟨u,rfl⟩ := e
      exact ⟨f u,fun w l => h w u l⟩
    · exact ⟨default,fun w l => False.elim (e ⟨w,l⟩)⟩
theorem decompose [Inhabited A] [Inhabited B] (x : W → X) (y : W → Y) (f : W → A × B) :
    (∃ p : X → A, ∃ q : Y → B, ∀ w, f w = (p (x w),q (y w))) ↔
    uniform x (fun w => (f w).1) ∧ uniform y (fun w => (f w).2) := by
  rw [← factor,← factor]
  constructor
  · rintro ⟨p,q,h⟩
    exact ⟨⟨p,fun w => congrArg Prod.fst (h w)⟩,⟨q,fun w => congrArg Prod.snd (h w)⟩⟩
  · rintro ⟨⟨p,h⟩,⟨q,k⟩⟩
    exact ⟨p,q,fun w => Prod.ext (h w) (k w)⟩
end Yuta.B8.Contract
