import Yuta.Ownership_ResourceOrigin_ResourceAlgebra

/-! The universal additive invariant of a join relation and basic steps.
For total commutative composition the invariant recovers reachability
exactly when primitive moves are reversible. Partial composition can
lose information even for reversible moves. -/
namespace Yuta.UniversalConservation
open Yuta.ResourceAlgebra
structure System (S : Type) where
  join : S → S → S → Prop
  step : S → S → Prop

variable {S T : Type} (R : System S)
inductive Reach : S → S → Prop
  | idle (x) : Reach x x
  | atom {x y} : R.step x y → Reach x y
  | seq {x y z} : Reach x y → Reach y z → Reach x z
  | par {a b c d x y} : R.join a b x → R.join c d y → Reach a c → Reach b d → Reach x y

structure Law (M : Space T) (f : S → T) : Prop where
  add : ∀ {a b c}, R.join a b c → f c = M.join (f a) (f b)
  safe : ∀ {a b}, R.step a b → f a = f b

variable (M : Space T) (f : S → T)

theorem conserved (h : Law R M f) : Preserves f (Reach R) := by
  intro x y p
  induction p with
  | idle => rfl
  | atom e => exact h.safe e
  | seq _ _ a b => exact a.trans b
  | par i j _ _ a b => rw [h.add i,h.add j,a,b]

inductive Same : List S → List S → Prop
  | refl (a) : Same a a
  | sym {a b} : Same a b → Same b a
  | trans {a b c} : Same a b → Same b c → Same a c
  | swap (a b) : Same (a++b) (b++a)
  | pair {a b c d} : Same a c → Same b d → Same (a++b) (c++d)
  | fuse {a b c} : R.join a b c → Same [c] [a,b]
  | move {a b} : R.step a b → Same [a] [b]

def eqv : Setoid (List S) := ⟨Same R,⟨Same.refl,Same.sym,Same.trans⟩⟩
abbrev U := Quotient (eqv R)
def word := Quotient.mk (eqv R)
def base (x : S) := word R [x]

def universal : Space (U R) where
  empty := word R []
  join := Quotient.lift₂ (fun a b => word R (a++b))
    (fun _ _ _ _ h k => Quotient.sound (Same.pair h k))
  unit q := Quotient.inductionOn q (fun _ => rfl)
  comm p q := Quotient.inductionOn₂ p q (fun a b => Quotient.sound (Same.swap a b))
  assoc p q r := Quotient.inductionOn₃ p q r (fun a b c =>
    congrArg (word R) (List.append_assoc a b c))

theorem lawBase : Law R (universal R) (base R) :=
  ⟨fun h => Quotient.sound (Same.fuse h),fun h => Quotient.sound (Same.move h)⟩

def eval : List S → T
  | [] => M.empty
  | x::xs => M.join (f x) (eval xs)

theorem app (a b : List S) :
    eval M f (a++b) = M.join (eval M f a) (eval M f b) := by
  induction a with
  | nil => exact (M.unit _).symm
  | cons x xs ih => simp only [List.cons_append,eval,ih,M.assoc]

theorem one (a : S) : eval M f [a] = f a :=
  (M.comm _ _).trans (M.unit _)

theorem respects (h : Law R M f) {a b} (p : Same R a b) : eval M f a = eval M f b := by
  induction p with
  | refl => rfl
  | sym _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | swap => rw [app,app,M.comm]
  | pair _ _ i j => rw [app,app,i,j]
  | fuse e => rw [one,h.add e,eval,one]
  | move e => rw [one,one,h.safe e]

def factor (h : Law R M f) : U R → T :=
  Quotient.lift (eval M f) (fun _ _ p => respects R M f h p)

structure Extends (g : U R → T) : Prop where
  empty : g (word R []) = M.empty
  add : ∀ a b, g ((universal R).join a b) = M.join (g a) (g b)
  single : ∀ x, g (base R x) = f x

theorem universalProperty (h : Law R M f) :
    ∃ g, Extends R M f g ∧ ∀ k, Extends R M f k → k = g := by
  refine ⟨factor R M f h,⟨rfl,fun a b => Quotient.inductionOn₂ a b (app M f),one M f⟩,?_⟩
  intro k e
  funext x
  induction x using Quotient.inductionOn with
  | _ a =>
    change k (word R a) = eval M f a
    induction a with
    | nil => exact e.empty
    | cons i l ih =>
      change k ((universal R).join (base R i) (word R l)) = M.join (f i) (eval M f l)
      rw [e.add,e.single,ih]

theorem complete (x y : S) :
    base R x = base R y ↔
    ∀ (B : Type) (N : Space B) (g : S → B), Law R N g → g x = g y := by
  constructor
  · intro e B N g h
    obtain ⟨k,p,_⟩ := universalProperty R N g h
    rw [← p.single x,← p.single y,e]
  · exact fun h => h _ _ _ (lawBase R)

variable (A : Space S) (p : Step S)
def graph : System S := ⟨fun a b c => c = A.join a b,p⟩

theorem bridge (x y : S) :
    Reach (graph A p) x y ↔ ∃ f, Built A (fun g => g = Eq ∨ g = p) f ∧ f x y := by
  constructor
  · intro h
    induction h with
    | idle => exact ⟨Eq,.atom (.inl rfl),rfl⟩
    | atom e => exact ⟨p,.atom (.inr rfl),e⟩
    | seq _ _ i j =>
      obtain ⟨u,h,a⟩ := i
      obtain ⟨v,k,b⟩ := j
      exact ⟨_,.serial h k,_,a,b⟩
    | par e g _ _ i j =>
      obtain ⟨u,h,a⟩ := i
      obtain ⟨v,k,b⟩ := j
      exact ⟨_,.split h k,_,_,_,_,e,g,a,b⟩
  · rintro ⟨f,h,g⟩
    induction h generalizing x y with
    | atom a =>
      rcases a with rfl|rfl
      · cases g; exact .idle _
      · exact .atom g
    | serial _ _ i j =>
      obtain ⟨_,a,b⟩ := g
      exact .seq (i _ _ a) (j _ _ b)
    | split _ _ i j =>
      obtain ⟨_,_,_,_,h,k,a,b⟩ := g
      exact .par h k (i _ _ a) (j _ _ b)

structure Ordered (N : Space T) where
  le : T → T → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  frame : ∀ {a c}, le a c → ∀ b, le (N.join a b) (N.join c b)

/-- Commutativity lets us frame the second comparison on the left. -/
theorem Ordered.mono {N : Space T} (O : Ordered N) {a b c d}
    (i : O.le a c) (j : O.le b d) : O.le (N.join a b) (N.join c d) := by
  apply O.trans (O.frame i b)
  rw [N.comm c b,N.comm c d]
  exact O.frame j c

theorem directed (x y : S) :
    Reach (graph A p) x y ↔
    ∀ (V : Type) (B : Space V) (O : Ordered B) (g : S → V),
    (∀ a b, g (A.join a b) = B.join (g a) (g b)) →
    (∀ a b, p a b → O.le (g a) (g b)) → O.le (g x) (g y) := by
  constructor
  · intro h V B O g add safe
    induction h with
    | idle => exact O.refl _
    | atom e => exact safe _ _ e
    | seq _ _ i j => exact O.trans i j
    | par a b _ _ i j =>
      simp only [graph] at a b
      rw [a,b,add,add]; exact O.mono i j
  · intro h
    let O : Ordered A := ⟨Reach (graph A p),Reach.idle,Reach.seq,fun i j => .par rfl rfl i (.idle j)⟩
    exact h S A O id (fun _ _ => rfl) (fun _ _ e => Reach.atom e)

def rev := ∀ x y, p x y → Reach (graph A p) y x

theorem backwards (r : rev A p) {x y} (a : Reach (graph A p) x y) :
    Reach (graph A p) y x := by
  let reverse : Ordered A :=
    ⟨fun a b => Reach (graph A p) b a, Reach.idle, fun h k => .seq k h,
      fun h k => .par rfl rfl h (.idle k)⟩
  exact (directed A p x y).mp a S A reverse id (fun _ _ => rfl) r

theorem simulate (r : rev A p) {u v} (h : Same (graph A p) u v) :
    Reach (graph A p) (eval A id u) (eval A id v) := by
  induction h with
  | refl => exact .idle _
  | sym _ i => exact backwards A p r i
  | trans _ _ i j => exact .seq i j
  | swap => rw [app,app,A.comm]; exact .idle _
  | pair _ _ i j => rw [app,app]; exact .par rfl rfl i j
  | fuse e =>
    rw [one,eval,one]
    change _ = A.join _ _ at e
    rw [e]; exact .idle _
  | move e => rw [one,one]; exact .atom e

theorem restore :
    (∀ x y, base (graph A p) x = base (graph A p) y ↔ Reach (graph A p) x y)
      ↔ rev A p := by
  constructor
  · intro h x y k
    exact (h _ _).mp ((lawBase _).safe k).symm
  · refine fun r x y => ⟨fun e => ?_,conserved _ _ _ (lawBase _) x y⟩
    have a := simulate A p r (u := [x]) (v := [y]) (Quotient.exact e)
    rw [one,one] at a
    exact a

def spend : Step Nat := fun a b => a = 1 ∧ b = 0

theorem loss :
    base (graph natural spend) 0 = base (graph natural spend) 1 ∧
    ¬ Reach (graph natural spend) 0 1 := by
  let decreasing : Ordered natural :=
    ⟨fun a b => b ≤ a,Nat.le_refl,fun h k => Nat.le_trans k h,fun h k => Nat.add_le_add_right h k⟩
  refine ⟨((lawBase (graph natural spend)).safe (a:=1) (b:=0) ⟨rfl,rfl⟩).symm, fun h => ?_⟩
  exact Nat.not_succ_le_zero _ ((directed natural spend 0 1).mp h Nat natural decreasing id
    (fun _ _ => rfl) (by rintro _ _ ⟨rfl,rfl⟩; exact Nat.zero_le _))

namespace Partial

abbrev Bag := Nat × Nat × Nat
def a : Bag := (1,0,0)
def b : Bag := (0,1,0)
def c : Bag := (0,0,1)
def wt (x : Bag) := x.1 + x.2.1 + x.2.2
def sum (x y : Bag) : Bag := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
def J (x y z : Bag) := z = sum x y ∧ wt z ≤ 2
def zero : Bag := (0,0,0)
def full (x : Bag) := x = zero ∨ x = sum a b ∨ x = sum a c
def toy : System Bag := ⟨J,fun x y => full x ∧ full y⟩

theorem comm (x y z : Bag) : J x y z ↔ J y x z := by
  simp [J,sum,Nat.add_comm]
theorem assoc (x y z w : Bag) :
    (∃ u, J x y u ∧ J u z w) ↔ ∃ v, J y z v ∧ J x v w := by
  simp only [J]
  constructor
  · rintro ⟨_,⟨rfl,h⟩,rfl,k⟩
    refine ⟨sum y z,⟨rfl,?_⟩,?_,k⟩
    · simp only [wt,sum] at *; omega
    · simp [sum,Nat.add_assoc]
  · rintro ⟨_,⟨rfl,h⟩,rfl,k⟩
    refine ⟨sum x y,⟨rfl,?_⟩,?_,k⟩
    · simp only [wt,sum] at *; omega
    · simp [sum,Nat.add_assoc]

theorem reversible (x y) (h : toy.step x y) : toy.step y x := ⟨h.2,h.1⟩
theorem plus (x y : Bag) : wt (sum x y) = wt x + wt y := by
  simp only [wt,sum]; omega

theorem heavy {x} (h : full x) (k : x ≠ zero) : wt x = 2 := by
  rcases h with rfl | rfl | rfl
  · contradiction
  · rfl
  · rfl

theorem rest {x y} (h : full x) (k : x ≠ zero) (w : wt (sum x y) ≤ 2) : y = zero := by
  rw [plus,heavy h k] at w
  rcases y with ⟨_,_,_⟩
  simp only [zero,wt,Prod.mk.injEq] at *
  omega

theorem mix {x y} (h : full x) (k : full y) (w : wt (sum x y) ≤ 2) : full (sum x y) := by
  by_cases z : x = zero
  · simpa [z,zero,sum] using k
  · rw [rest h z w]; simpa [zero,sum] using h

theorem frame {x y u} (h : full x) (k : full y)
    (w : wt (sum x u) ≤ 2) (v : wt (sum y u) ≤ 2) :
    sum x u = sum y u ∨ full (sum x u) ∧ full (sum y u) := by
  by_cases z : u = zero
  · right; exact ⟨mix h (.inl z) w,mix k (.inl z) v⟩
  · have i : x = zero := Classical.byContradiction fun n => z (rest h n w)
    have j : y = zero := Classical.byContradiction fun n => z (rest k n v)
    left; rw [i,j]

theorem charac {x y} (e : Reach toy x y) : x = y ∨ full x ∧ full y := by
  induction e with
  | idle => exact .inl rfl
  | atom h => exact .inr h
  | seq _ _ i j =>
    rcases i with rfl|h
    · exact j
    rcases j with rfl|k
    · exact .inr h
    exact .inr ⟨h.1,k.2⟩
  | par i j _ _ h k =>
    change J _ _ _ at i j
    obtain ⟨rfl,hi⟩ := i
    obtain ⟨rfl,hj⟩ := j
    rcases h with rfl | ⟨hl,hs⟩ <;> rcases k with rfl | ⟨hr,ht⟩
    · exact .inl rfl
    · have s (x y : Bag) : sum x y = sum y x := by simp [sum,Nat.add_comm]
      rw [s] at hi hj
      have e := frame hr ht hi hj
      simpa only [s] using e
    · exact frame hl hs hi hj
    · exact .inr ⟨mix hl hr hi,mix hs ht hj⟩

theorem obstruction :
    base toy b = base toy c ∧ ¬ Reach toy b c := by
  have same : base toy (sum a b) = base toy (sum a c) :=
    (lawBase toy).safe ⟨.inr (.inl rfl),.inr (.inr rfl)⟩
  have z : base toy (sum a b) = base toy zero :=
    (lawBase toy).safe ⟨.inr (.inl rfl),.inl rfl⟩
  have fuse (u v : Bag) (h : wt (sum u v) ≤ 2) :
      base toy (sum u v) = (universal toy).join (base toy u) (base toy v) :=
    (lawBase toy).add (a:=u) (b:=v) ⟨rfl,h⟩
  have eq := (fuse a b (by decide)).symm.trans (same.trans (fuse a c (by decide)))
  have inv := (fuse a b (by decide)).symm.trans z
  let M := universal toy
  have cancel (x : Bag) (small : wt (sum zero x) ≤ 2) :
      M.join (M.join (base toy a) (base toy b)) (base toy x) = base toy x := by
    change M.join (M.join _ _) _ = _
    have iz : M.join (base toy a) (base toy b) = base toy zero := inv
    rw [iz]
    exact (fuse zero x small).symm.trans (by simp [sum,zero])
  have expand (x : Bag) (small : wt (sum zero x) ≤ 2) :
      M.join (base toy b) (M.join (base toy a) (base toy x)) = base toy x := by
    rw [← M.assoc,M.comm (base toy b)]; exact cancel _ small
  constructor
  · exact (expand b (by decide)).symm.trans
      ((congrArg (M.join (base toy b)) eq).trans (expand c (by decide)))
  · intro h
    have k := charac h
    simp [b,c,full,a,zero,sum] at k
end Partial
end Yuta.UniversalConservation
