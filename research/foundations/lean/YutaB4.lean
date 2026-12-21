import K11.H.Link
namespace Yuta.B4
-- Only feasible configurations are vertices. Costs are explicit, not VM depth.
abbrev Graph (S : Type) := S → S → Nat → Prop
inductive Path {S : Type} (g : Graph S) : S → S → Nat → Prop where
  | stay (x) : Path g x x 0
  | more {x y z m n} : g x y m → Path g y z n → Path g x z (m+n)
namespace Path
variable {S T : Type} {g : Graph S} {d : Graph T} {x y z : S} {m n : Nat}
theorem one (e : g x y m) : Path g x y m := by
  simpa using (Path.more e (.stay y))
theorem join (p : Path g x y m) (q : Path g y z n) : Path g x z (m+n) := by
  induction p with
  | stay => simpa
  | more e _ ih => rw [Nat.add_assoc]; exact .more e (ih q)
theorem invariant (f : S → T) (h : ∀ a b k, g a b k → f a = f b)
    (p : Path g x y m) : f x = f y := by
  induction p with
  | stay => rfl
  | more e _ ih => exact (h _ _ _ e).trans ih
theorem bound (f : S → Nat) (h : ∀ a b k, g a b k → f a ≤ k + f b)
    (p : Path g x y m) : f x ≤ m + f y := by
  induction p with
  | stay => simp
  | more e _ ih => exact Nat.le_trans (h _ _ _ e) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left ih _)
theorem simulate (f : S → T) (c : Nat)
    (h : ∀ a b k, g a b k → ∃ n, Path d (f a) (f b) n ∧ n ≤ c*k)
    (p : Path g x y m) : ∃ n, Path d (f x) (f y) n ∧ n ≤ c*m := by
  induction p with
  | stay => exact ⟨0,.stay _,by simp⟩
  | more e _ ih =>
    obtain ⟨a,u,ha⟩ := h _ _ _ e
    obtain ⟨b,v,hb⟩ := ih
    exact ⟨_,u.join v,by rw [Nat.mul_add]; exact Nat.add_le_add ha hb⟩
end Path

structure Interface (A B M : Type) where
  left : M → A → Prop
  right : M → B → Prop

namespace Interface
variable {A B M : Type} (d : Interface A B M)
def has (m : M) (x : A × B) := d.left m x.1 ∧ d.right m x.2
def exactFor (r : A × B → Prop) := ∀ x, r x ↔ ∃ m, d.has m x
def adjacent (x y : A × B) := x.1 = y.1 ∨ x.2 = y.2
def supports (r : A × B → Prop) :=
  ∀ x y, r x → r y → adjacent x y → ∃ m, d.has m x ∧ d.has m y
def Base (r : A × B → Prop) := {x // r x}
def vertex := {p : M × (A × B) // d.has p.1 p.2}
def point (u : d.vertex) := u.val.2
def edit (r : A × B → Prop) : Graph (Base r) :=
  fun u v n => adjacent u.val v.val ∧ n = 1
def edge (switchCost : Nat) : Graph d.vertex := fun u v n =>
  (u.val.1 = v.val.1 ∧ adjacent (d.point u) (d.point v) ∧ n = 1) ∨
  (d.point u = d.point v ∧ n = switchCost)

theorem cross {x y : A × B} {m : M} (u : d.has m x) (v : d.has m y) :
    d.has m (x.1,y.2) := ⟨u.1,v.2⟩
theorem sound {r : A × B → Prop} (e : d.exactFor r) (u : d.vertex) :
    r (d.point u) := (e _).mpr ⟨_,u.property⟩
def project {r : A × B → Prop} (e : d.exactFor r) (u : d.vertex) : Base r :=
  ⟨_,d.sound e u⟩

theorem forget {r : A × B → Prop} (e : d.exactFor r) {u v : d.vertex} {k c : Nat}
    (p : Path (d.edge c) u v k) :
    ∃ n, Path (edit r) (d.project e u) (d.project e v) n ∧ n ≤ k := by
  induction p with
  | stay => exact ⟨0,.stay _,Nat.le_refl _⟩
  | @more a b _ _ _ h _ ih =>
    obtain ⟨n,q,bnd⟩ := ih
    rcases h with ⟨_,s,rfl⟩|⟨s,rfl⟩
    · exact ⟨_,.more (y := d.project e b) (m := 1) ⟨s,rfl⟩ q,Nat.add_le_add_left bnd _⟩
    · refine ⟨n,?_,by omega⟩
      rw [show d.project e a = d.project e b from Subtype.ext s]; exact q

theorem lift {r : A × B → Prop} (e : d.exactFor r) (h : d.supports r)
    (c : Nat) {u v : d.vertex} {k : Nat}
    (p : Path (edit r) (d.project e u) (d.project e v) k) :
    ∃ n, Path (d.edge c) u v n ∧ n ≤ (c+1)*k+c := by
  suffices aux : ∀ {x y : Base r} {k}, Path (edit r) x y k →
      ∀ a b : d.vertex, d.point a = x.val → d.point b = y.val →
      ∃ n, Path (d.edge c) a b n ∧ n ≤ (c+1)*k+c from aux p u v rfl rfl
  intro x y k z
  induction z with
  | stay =>
    intro a b i j
    exact ⟨c,Path.one (.inr ⟨i.trans j.symm,rfl⟩),by simp⟩
  | @more x t y m n first _ ih =>
    intro a b i j
    obtain ⟨s,rfl⟩ := first
    obtain ⟨mode,hx,ht⟩ := h x.val t.val x.property t.property s
    let l : d.vertex := ⟨(mode,x.val),hx⟩
    let w : d.vertex := ⟨(mode,t.val),ht⟩
    obtain ⟨z,q,bound⟩ := ih w b rfl j
    have p1 : d.edge c a l c := .inr ⟨i,rfl⟩
    have p2 : d.edge c l w 1 := .inl ⟨rfl,s,rfl⟩
    exact ⟨_,.more p1 (.more p2 q),by rw [Nat.mul_add,Nat.mul_one]; omega⟩
end Interface
end Yuta.B4

namespace Yuta.B4.Triangle
open Interface
abbrev Tag := Fin 3
abbrev Pair := Tag × Tag
def ok (x : Pair) := x.1 ≠ x.2
def rows : Interface Tag Tag Tag := ⟨fun m a => m = a,fun m b => m ≠ b⟩
def stars : Interface Tag Tag (Bool × Tag) where
  left m a := if m.1 then m.2 = a else m.2 ≠ a
  right m b := if m.1 then m.2 ≠ b else m.2 = b

theorem rowExact : rows.exactFor ok := by
  intro x
  simp [ok,Interface.has,rows]
theorem starExact : stars.exactFor ok := by
  intro x
  constructor
  · exact fun h => ⟨(true,x.1),rfl,h⟩
  · rintro ⟨⟨b,t⟩,l,r⟩
    cases b <;> simp [stars] at l r <;> unfold ok <;> grind
theorem starMoves : stars.supports ok := by
  rintro x y u v (e|e)
  · exact ⟨(true,x.1),⟨rfl,u⟩,⟨e,by change x.1 ≠ y.2; rw [e]; exact v⟩⟩
  · exact ⟨(false,x.2),⟨Ne.symm u,rfl⟩,⟨by change x.2 ≠ y.1; rw [e]; exact Ne.symm v,e⟩⟩

theorem frozen {u v : rows.vertex} {n c : Nat} (p : Path (rows.edge c) u v n) :
    (rows.point u).1 = (rows.point v).1 := by
  apply Path.invariant (fun z => (rows.point z).1) _ p
  rintro a b _ (⟨e,_,_⟩|⟨e,_⟩)
  · exact Eq.trans (Eq.symm a.property.1) (e.trans b.property.1)
  · exact congrArg Prod.fst e

def sample (i : Tag) : Pair := (i,i+1)
def ends : Fin 6 → Pair × Pair
  | 0 => ((0,1),(0,2))
  | 1 => ((1,0),(1,2))
  | 2 => ((2,0),(2,1))
  | 3 => ((1,0),(2,0))
  | 4 => ((0,1),(2,1))
  | 5 => ((0,2),(1,2))
def clash (x y : Pair) := x.1 = y.2 ∨ y.1 = x.2
theorem sampleOK : ∀ i, ok (sample i) := by unfold ok; decide
theorem conflict : ∀ i j, i ≠ j → clash (sample i) (sample j) := by unfold clash; decide
theorem endsOK : ∀ i, ok (ends i).1 ∧ ok (ends i).2 ∧ adjacent (ends i).1 (ends i).2 := by
  unfold ok adjacent; decide
set_option maxRecDepth 4096
theorem edgeConflict : ∀ i j, i ≠ j →
    clash (ends i).1 (ends j).1 ∨ clash (ends i).1 (ends j).2 ∨
    clash (ends i).2 (ends j).1 ∨ clash (ends i).2 (ends j).2 := by
  unfold clash; decide

variable {M : Type} {d : Interface Tag Tag M}
theorem separate (e : d.exactFor ok) {m : M} {x y : Pair}
    (u : d.has m x) (v : d.has m y) : ¬ clash x y := by
  rintro (l|r)
  · exact (e _).mpr ⟨_,d.cross u v⟩ l
  · exact (e _).mpr ⟨_,d.cross v u⟩ r

theorem atLeastThree (e : d.exactFor ok) : ∃ f : Tag → M, ∀ i j, f i = f j → i = j := by
  have h (i : Tag) := (e _).mp (sampleOK i)
  refine ⟨fun i => (h i).choose,?_⟩
  intro i j he
  dsimp only at he
  apply Classical.byContradiction
  intro ne
  have a := (h i).choose_spec
  rw [he] at a
  exact separate e a (h j).choose_spec (conflict i j ne)

theorem atLeastSix (e : d.exactFor ok) (s : d.supports ok) :
    ∃ f : Fin 6 → M, ∀ i j, f i = f j → i = j := by
  have h (i : Fin 6) := s _ _ (endsOK i).1 (endsOK i).2.1 (endsOK i).2.2
  refine ⟨fun i => (h i).choose,?_⟩
  intro i j he
  dsimp only at he
  apply Classical.byContradiction
  intro ne
  have a := (h i).choose_spec
  rw [he] at a
  obtain ⟨u,v⟩ := (h j).choose_spec
  rcases edgeConflict i j ne with z|z|z|z
  · exact separate e a.1 u z
  · exact separate e a.1 v z
  · exact separate e a.2 u z
  · exact separate e a.2 v z
end Yuta.B4.Triangle

namespace Yuta.B4.Triangle
abbrev Mode := Bool × Tag
def start : stars.vertex := ⟨((true,0),0,1),rfl,by simp [stars]⟩
def goal : stars.vertex := ⟨((true,1),1,0),rfl,by simp [stars]⟩
def a : stars.vertex := ⟨((true,0),0,2),rfl,by simp [stars]⟩
def b : stars.vertex := ⟨((false,2),0,2),by simp [stars],rfl⟩
def c : stars.vertex := ⟨((false,2),1,2),by simp [stars],rfl⟩
def d1 : stars.vertex := ⟨((true,1),1,2),rfl,by simp [stars]⟩
theorem route (w : Nat) : Path (stars.edge w) start goal (3+2*w) := by
  have s : stars.edge w start a 1 := .inl ⟨rfl,.inl rfl,rfl⟩
  have t : stars.edge w a b w := .inr ⟨rfl,rfl⟩
  have u : stars.edge w b c 1 := .inl ⟨rfl,.inr rfl,rfl⟩
  have v : stars.edge w c d1 w := .inr ⟨rfl,rfl⟩
  have z : stars.edge w d1 goal 1 := .inl ⟨rfl,.inl rfl,rfl⟩
  rw [show 3+2*w = 1+(w+(1+(w+1))) by omega]
  exact .more s (.more t (.more u (.more v (.one z))))

def dist (x : Pair) : Nat :=
  if x = (0,1) then 3 else if x.1 = 1 ∨ x.2 = 0 then 1 - (if x = (1,0) then 1 else 0) else 2
def phase (m : Mode) : Nat := if m.1 then (if m.2 = 1 then 0 else 2) else 1
theorem small : ∀ x y : Pair, ok x → ok y → Interface.adjacent x y → dist x ≤ 1 + dist y := by
  simp only [ok,Interface.adjacent,dist]; grind
theorem shift : ∀ m n : Mode, ∀ x : Pair, stars.has m x → stars.has n x → phase m ≤ 1 + phase n := by
  rintro ⟨b,i⟩ ⟨c,j⟩ x; cases b <;> cases c <;> simp [Interface.has,stars,phase] <;> grind
def potential (w : Nat) (x : stars.vertex) := dist (stars.point x) + phase x.val.1 * w
theorem optimal {w n : Nat} (p : Path (stars.edge w) start goal n) : 3+2*w ≤ n := by
  have h : ∀ x y k, stars.edge w x y k → potential w x ≤ k + potential w y := by
    rintro x y k (⟨e,s,rfl⟩|⟨e,ke⟩)
    · have t := small _ _ (stars.sound starExact x) (stars.sound starExact y) s
      unfold potential
      rw [e]; omega
    · subst k; have h1 : stars.has x.val.1 (stars.point y) := e ▸ (show stars.has x.val.1 (stars.point x) from x.property)
      have t := Nat.mul_le_mul_right w (shift _ _ _ h1 y.property)
      rw [Nat.add_mul,Nat.one_mul] at t
      unfold potential
      rw [e]; omega
  have z := Path.bound _ h p
  change 3+2*w ≤ n+(0+0*w) at z
  simpa using z
end Yuta.B4.Triangle

namespace Yuta.B4.Deploy
open K11 K11.Composition K11.H Triangle
-- A host routes command 1 and command 2 to the selected destinations.
-- It refuses the second request when both name the same destination.
def host (x : Pair) : World Nat Tag (Option Tag) := fun state cmd =>
  if cmd = 1 then some ([x.1],some x.1)
  else if cmd = 2 && state != some x.2 then some ([x.2],none)
  else none
def good (o : Object) (x : Pair) :=
  replay o 0 (host x) none = some ([x.1,x.2],some none)
theorem behavior {o : Object} (h : Checked o 0) (x : Pair) :
    good o x ↔ ok x := by
  unfold good
  rw [exactReplay h]
  change some (audit (host x) [1,2] none) = _ ↔ _
  by_cases t : x.1 = x.2 <;> simp [ok,audit,cont,one,host,t]
theorem refused {o : Object} (h : Checked o 0) (i : Tag) :
    replay o 0 (host (i,i)) none = some ([i],none) := by
  rw [exactReplay h]
  change some (audit _ [1,2] _) = _
  simp [audit,cont,one,host]

theorem during {o : Object} (h : Checked o 0)
    {M : Type} (d : Interface Tag Tag M) (e : d.exactFor ok)
    (x : d.vertex) : good o (d.point x) :=
  (behavior h _).mpr (d.sound e x)

theorem lower {o : Object} (h : Checked o 0)
    {M : Type} (d : Interface Tag Tag M) (e : d.exactFor (good o)) (s : d.supports (good o)) :
    ∃ f : Fin 6 → M, ∀ i j, f i = f j → i = j := by
  have eq : good o = ok := funext fun x => propext (behavior h x)
  rw [eq] at e s
  exact atLeastSix e s
end Yuta.B4.Deploy
#print axioms Yuta.B4.Interface.lift
#print axioms Yuta.B4.Interface.forget
#print axioms Yuta.B4.Deploy.lower
#print axioms Yuta.B4.Triangle.optimal

namespace Yuta.B4
-- At this boundary the desired future change is any predicate on the final observation.
def can {S O : Type} (g : Graph S) (obs : S → O) (x : S) (budget : Nat) (goal : O → Prop) :=
  ∃ y n, Path g x y n ∧ n ≤ budget ∧ goal (obs y)

theorem compare {S T O : Type} (g : Graph S) (d : Graph T)
    (obs : S → O) (out : T → O) (x : S) (y : T) :
    (∀ b goal, can g obs x b goal → can d out y b goal) ↔
    (∀ z n, Path g x z n → ∃ w k, Path d y w k ∧ k ≤ n ∧ out w = obs z) := by
  constructor
  · intro h z n p
    exact h n (fun v => v = obs z) ⟨z,n,p,Nat.le_refl _,rfl⟩
  · rintro h b goal ⟨z,n,p,u,v⟩
    obtain ⟨w,k,q,hk,e⟩ := h z n p
    exact ⟨w,k,q,Nat.le_trans hk u,e.symm ▸ v⟩

namespace Interface
variable {A B M : Type}
-- Enlarging safe rectangles never invalidates direct changes or old paths.
theorem expand (d f : Interface A B M) {r : A × B → Prop} (ex : d.exactFor r)
    (inc : ∀ m x, d.has m x → f.has m x) (valid : ∀ m x, f.has m x → r x) :
    f.exactFor r ∧ (d.supports r → f.supports r) ∧
    ∃ tr : d.vertex → f.vertex, (∀ u, f.point (tr u) = d.point u) ∧
    ∀ w u v n, Path (d.edge w) u v n → Path (f.edge w) (tr u) (tr v) n := by
  refine ⟨?_,?_,fun u => ⟨u.val,inc _ _ u.property⟩,fun _ => rfl,?_⟩
  · intro x
    rw [ex x]
    exact ⟨fun ⟨m,h⟩ => ⟨m,inc _ _ h⟩,fun ⟨m,h⟩ => (ex _).mp (valid m x h)⟩
  · intro h x y a b e
    obtain ⟨m,l,t⟩ := h x y a b e
    exact ⟨m,inc m _ l,inc m _ t⟩
  · intro w u v n p
    induction p with
    | stay => exact .stay _
    | @more a b _ k _ e _ ih =>
      let tr : d.vertex → f.vertex := fun u => ⟨u.val,inc _ _ u.property⟩
      exact .more (show f.edge w (tr a) (tr b) k from e) ih
end Interface

namespace Triangle
def columns : Interface Tag Tag Tag := ⟨fun m a => m ≠ a,fun m b => m = b⟩
theorem colExact : columns.exactFor ok := by
  intro x
  simp [ok,Interface.has,columns,ne_comm]
def rs : rows.vertex := ⟨(0,0,1),rfl,by simp [rows]⟩
def cs : columns.vertex := ⟨(1,0,1),by simp [columns],rfl⟩
def rt : rows.vertex := ⟨(0,0,2),rfl,by simp [rows]⟩
def ct : columns.vertex := ⟨(1,2,1),by simp [columns],rfl⟩
theorem incomparable (w : Nat) :
    (can (rows.edge w) rows.point rs 1 (· = (0,2)) ∧
      ¬ can (columns.edge w) columns.point cs 1 (· = (0,2))) ∧
    (can (columns.edge w) columns.point cs 1 (· = (2,1)) ∧
      ¬ can (rows.edge w) rows.point rs 1 (· = (2,1))) := by
  refine ⟨⟨⟨rt,1,.one (.inl ⟨rfl,.inl rfl,rfl⟩),by decide,rfl⟩,?_⟩,
    ⟨⟨ct,1,.one (.inl ⟨rfl,.inr rfl,rfl⟩),by decide,rfl⟩,?_⟩⟩
  · rintro ⟨v,k,p,_,e⟩
    have eq : (columns.point cs).2 = (columns.point v).2 := by
      apply Path.invariant (fun z => (columns.point z).2) _ p
      rintro a b _ (⟨h,_,_⟩|⟨h,_⟩)
      · exact Eq.trans (Eq.symm a.property.2) (h.trans b.property.2)
      · exact congrArg Prod.snd h
    rw [e] at eq
    exact (by decide : (1 : Tag) ≠ 2) eq
  · rintro ⟨v,k,p,_,e⟩
    have eq := frozen p
    rw [e] at eq
    exact (by decide : (0 : Tag) ≠ 2) eq
end Triangle
end Yuta.B4
#print axioms Yuta.B4.compare
#print axioms Yuta.B4.Triangle.incomparable

namespace Yuta.B4.Interface
variable {A B M : Type} (d : Interface A B M)
-- A new requirement on the target is additional to the invariant r.
-- Intermediate configurations need only satisfy r.
theorem change {r : A × B → Prop} (e : d.exactFor r) (s : d.supports r)
    (w : Nat) (u : d.vertex) (goal : A × B → Prop) (budget : Nat) :
    (can (edit r) Subtype.val (d.project e u) budget goal →
      can (d.edge w) d.point u ((w+1)*budget+w) goal) ∧
    (can (d.edge w) d.point u budget goal →
      can (edit r) Subtype.val (d.project e u) budget goal) := by
  constructor
  · rintro ⟨v,n,p,hn,g⟩
    obtain ⟨m,hm⟩ := (e v.val).mp v.property
    let t : d.vertex := ⟨(m,v.val),hm⟩
    have eq : d.project e t = v := Subtype.ext rfl
    have pp : Path (edit r) (d.project e u) (d.project e t) n := by rw [eq]; exact p
    obtain ⟨k,q,hk⟩ := d.lift e s w pp
    exact ⟨t,k,q,Nat.le_trans hk (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _),g⟩
  · rintro ⟨v,n,p,hn,g⟩
    obtain ⟨k,q,hk⟩ := d.forget e p
    exact ⟨_,_,q,Nat.le_trans hk hn,g⟩
end Yuta.B4.Interface
#print axioms Yuta.B4.Interface.change
#print axioms Yuta.B4.Interface.expand
