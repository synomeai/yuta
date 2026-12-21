import YutaB8

namespace Yuta.B9
open B8.Contract
namespace Info
variable {X Y M A : Type}
def sufficient (f : X → Y → A) (m : X → M) :=
  ∃ d : M → Y → A, ∀ x y, d (m x) y = f x y

theorem rows [Inhabited A] (f : X → Y → A) (m : X → M) :
    sufficient f m ↔ uniform m f := by
  rw [← factor m f]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,fun x => (funext (h x)).symm⟩
  · rintro ⟨d,h⟩
    exact ⟨d,fun x y => congrFun (h x).symm y⟩

theorem least [Inhabited A] (f : X → Y → A) :
    sufficient f f ∧ ∀ m : X → M, sufficient f m → ∃ r : M → Y → A, ∀ x, f x = r (m x) :=
  ⟨⟨id,fun _ _ => rfl⟩,fun m h => (factor m f).mpr ((rows f m).mp h)⟩

-- With free choice of implementation, messages must cover entire fibers.
theorem relational (R : X → Y → A → Prop) (m : X → M) :
    (∃ d : M → Y → A, ∀ x y, R x y (d (m x) y)) ↔
    ∀ v y, ∃ a, ∀ x, m x = v → R x y a := by
  constructor
  · rintro ⟨d,h⟩ v y
    exact ⟨d v y,fun x e => e ▸ h x y⟩
  · intro h
    exact ⟨fun v y => (h v y).choose,fun x y => (h (m x) y).choose_spec x rfl⟩

-- A least observation need not exist even if two messages suffice.
def cut (i x : Fin 3) := decide (x = i)
def works {V : Type} (m : Fin 3 → V) := ∃ d : V → Fin 3, ∀ w, B8.Keys.legal (d (m w)) w
theorem incomparable {V : Type} (m : Fin 3 → V)
    (a : uniform (cut 0) m) (b : uniform (cut 1) m) : ¬ works m := by
  intro h
  obtain ⟨w,e⟩ := (B8.Keys.signal m 0).mp h
  apply e
  have u := a 1 2 (by decide)
  have v := b 2 0 (by decide)
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 w with rfl|rfl|rfl
  · rfl
  · exact u.trans v
  · exact v
theorem cuts : works (cut 0) ∧ works (cut 1) :=
  ⟨(B8.Keys.signal _ 0).mpr ⟨1,by decide⟩,(B8.Keys.signal _ 0).mpr ⟨1,by decide⟩⟩
end Info

namespace Time
open B8.Wire
def lag (d : Nat) (x : Stream Bool) (n : Nat) := if d ≤ n then x (n-d) else false
theorem deadline (d k : Nat) :
    (∃ f : Stream Bool → Stream Bool, causal f ∧ ∀ x, f (lag d x) = lag k x) ↔ d ≤ k := by
  constructor
  · rintro ⟨f,h,t⟩
    apply Classical.byContradiction; intro hdk
    have e := h (lag d (fun _ => true)) (lag d (fun _ => false)) k
      (fun i l => by simp [lag,show ¬ d ≤ i by omega])
    rw [t,t] at e
    simp [lag] at e
  · intro h
    refine ⟨lag (k-d),?_,?_⟩
    · intro x y n e
      unfold lag
      split
      · exact e _ (by omega)
      · rfl
    · intro x
      funext n
      unfold lag
      by_cases e : k ≤ n
      · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left e,show n-(k-d)-d=n-k by omega]
      · rw [ite_eq_right e]; split
        · rw [ite_eq_right (by omega)]
        · rfl

theorem register {S : Type} (q : Strategy Bool Bool S) (s : S)
    (h : ∀ x, run q s x = lag 1 x) : (q s false).2 ≠ (q s true).2 := by
  intro e
  let a := fun _ : Nat => false
  let b := fun n : Nat => decide (n = 0)
  have t : run q s a 1 = run q s b 1 :=
    congrArg (fun u => (q u false).1) e
  rw [h,h] at t
  contradiction
end Time
end Yuta.B9
namespace Yuta.B9
namespace Rights
open K11.H.Authority K11.H.Boundary
def cell (t : Ticket) (ok : Bool) : Cell := ⟨t,if ok then .committed else .revoked⟩
def exitOp (b : Bool) : Action := if b then .resume else .recover
theorem legal (t u : Ticket) (ok b : Bool) :
    May (cell t ok) u (exitOp b) ↔ u = t ∧ b = ok := by
  cases b <;> cases ok <;> simp [enabled,cell,exitOp,edge]
theorem place {W O : Type} (view : W → O) (token : W → Ticket) (done : W → Bool)
    (seed : Ticket) :
    (∃ agent : O → Ticket × Bool, ∀ w,
      May (cell (token w) (done w)) (agent (view w)).1 (exitOp (agent (view w)).2)) ↔
    B8.Contract.uniform view (fun w => (token w,done w)) := by
  letI : Inhabited Ticket := ⟨seed⟩
  rw [← B8.Contract.factor]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,fun w => (Prod.ext ((legal _ _ _ _).mp (h w)).1
      ((legal _ _ _ _).mp (h w)).2).symm⟩
  · rintro ⟨p,h⟩
    exact ⟨p,fun w => (legal _ _ _ _).mpr
      ⟨congrArg Prod.fst (h w).symm,congrArg Prod.snd (h w).symm⟩⟩
end Rights
namespace Time
open B8.Wire
def delay : Strategy Bool Bool Bool := fun s b => (s,b)
theorem one (x : Stream Bool) : run delay false x = lag 1 x := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [run,state,delay,lag]
theorem unpredictable (f : Stream Bool → Stream Bool) (hf : causal f)
    (safe : ∀ x n, f (lag 1 x) n = true → x n = true) :
    ∀ x n, f (lag 1 x) n = false := by
  intro x n
  let y := fun i => if i = n then false else x i
  have e := hf (lag 1 x) (lag 1 y) n (by
    intro i l
    unfold lag
    split
    · simp [y,show i-1 ≠ n by omega]
    · rfl)
  rw [e]
  cases h : f (lag 1 y) n with
  | false => rfl
  | true => have t := safe y n h; simp [y] at t
end Time
end Yuta.B9
namespace Yuta.B9.Graph
open B8.Contract
variable {I X A : Type}
def essential (f : (I → X) → A) (i : I) :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y
def view (edge : I → Prop) (x : I → X) := fun i : {k // edge k} => x i.val

theorem routes [Inhabited A] (ids : List I) (all : ∀ i, i ∈ ids)
    (f : (I → X) → A) (edge : I → Prop) :
    (∃ d : ({i // edge i} → X) → A, ∀ x, f x = d (view edge x)) ↔
      ∀ i, essential f i → edge i := by
  classical
  rw [factor]
  constructor
  · intro h i e
    obtain ⟨x,y,t,v⟩ := e
    apply Classical.byContradiction
    intro no
    exact v (h x y (funext fun j => t j.val (fun p => no (p ▸ j.property))))
  · intro need x y same
    have eq (l : List I) (a : I → X) (outside : ∀ i, i ∉ l → a i = y i)
        (agree : ∀ i, edge i → a i = y i) : f a = f y := by
      induction l generalizing a with
      | nil => exact congrArg f (funext fun i => outside i (by simp))
      | cons i l ih =>
        let b := fun j => if j = i then y j else a j
        have ab : f a = f b := by
          apply Classical.byContradiction
          intro ne
          have t := need i ⟨a,b,fun j h => by simp [b,h],ne⟩
          exact ne (congrArg f (funext fun j => by
            by_cases e : j = i
            · subst j; simpa [b] using agree i t
            · simp [b,e]))
        refine ab.trans (ih b ?_ ?_)
        · intro j h
          by_cases e : j = i
          · simp [b,e]
          · simpa [b,e] using outside j (by simp [h,e])
        · intro j h
          simp [b,agree j h]
    exact eq ids x (fun i h => False.elim (h (all i))) (fun i h => congrFun same ⟨i,h⟩)
end Yuta.B9.Graph
