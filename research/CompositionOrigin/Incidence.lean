import research.CompositionOrigin.Context
import research.CompositionOrigin.Compatibility

/-! What survives forgetting the names of successful experiments?
No syntax, resource algebra or transition system in the general results. -/
namespace CompositionOrigin.Incidence

variable {X C Y D Z E : Type} (R : X → C → Prop) (S : Y → D → Prop)

def row (x : X) := R x
def col (c : C) (x : X) := R x c
def le (x y : X) := ∀ c, R x c → R y c
def common (P : X → Prop) (c : C) := ∀ x, P x → R x c
def cl (P : X → Prop) (y : X) := ∀ c, common R P c → R y c
def Closed (P : X → Prop) := ∀ x, cl R P x → P x
def up (P : X → Prop) (y : X) := ∃ x, P x ∧ le R x y

theorem rows (x y : X) : row R x = row R y ↔ le R x y ∧ le R y x := by
  unfold row le
  simp only [funext_iff,eq_iff_iff]
  exact ⟨fun h => ⟨fun c => (h c).mp,fun c => (h c).mpr⟩,
    fun h c => ⟨h.1 c,h.2 c⟩⟩

theorem unit {P : X → Prop} {x : X} (h : P x) : cl R P x := fun _ k => k x h

theorem closed (P : X → Prop) : Closed R (cl R P) :=
  fun _ h c k => h c (fun _ e => e c k)

theorem column (c : C) : Closed R (col R c) := fun _ h => h c (fun _ e => e)

theorem principal (x y : X) : cl R (fun z => z = x) y ↔ le R x y :=
  ⟨fun h c k => h c (by rintro _ rfl; exact k),fun h c k => h c (k x rfl)⟩

theorem lower (P : X → Prop) (x : X) : up R P x → cl R P x :=
  fun ⟨y,h,e⟩ c k => e c (k y h)

/-- Test names as extra reference objects. Each has a singleton
success profile. This changes the carrier of the replacement order. -/
def tagged : Sum X C → C → Prop
  | .inl x => R x
  | .inr c => fun d => c = d

theorem readback (x : X) (c : C) :
    le (tagged R) (.inr c) (.inl x) ↔ R x c :=
  ⟨fun h => h c rfl,fun h d e => (show c = d from e) ▸ h⟩

theorem fullOrder (S : X → C → Prop) :
    le (tagged R) = le (tagged S) ↔ R = S := by
  constructor
  · intro h
    funext x c
    rw [← readback R,← readback S,h]
  · rintro rfl; rfl

/-- Reading membership of a closed contract is itself a test once
arbitrary conjunctions of existing tests are admitted. -/
theorem intersections (Q : X → Prop) :
    Closed R Q ↔ ∃ K : C → Prop, ∀ x, Q x ↔ ∀ c, K c → R x c := by
  constructor
  · exact fun h => ⟨common R Q,fun x => ⟨fun b => unit R b,h x⟩⟩
  · exact fun ⟨K,k⟩ x e => (k x).mpr fun c a => e c fun y b => (k y).mp b c a

/-- Replacement lifted to sets of possible outcomes (universal success)
recovers exactly the missing information. -/
theorem families (U V : X → Prop) :
    le (common R) U V ↔ ∀ x, V x → cl R U x :=
  ⟨fun h x e c k => h c k x e,fun h c k x e => h x e c k⟩

/-- Exact criterion for reconstructing all common consequences from
pointwise replacement by taking upward closure, including empty inputs. -/
theorem exactOrder :
    (∀ P, cl R P = up R P) ↔
    ∀ y, ∃ c, ¬ R y c ∧ ∀ x, ¬ le R x y → R x c := by
  classical
  constructor
  · intro h y
    have bad : ¬ cl R (fun x => ¬ le R x y) y := by
      rw [h]
      exact fun ⟨_,n,e⟩ => n e
    apply Classical.byContradiction; intro no
    exact bad fun c k => Classical.byContradiction fun n => no ⟨c,n,k⟩
  · intro h P
    funext y
    apply propext
    refine ⟨fun e => ?_,lower R P y⟩
    obtain ⟨c,n,k⟩ := h y
    apply Classical.byContradiction; intro no
    exact n (e c fun x a => k x fun b => no ⟨x,a,b⟩)

/-- A preorder always has a presentation with exactly this least closure. -/
theorem presentation (r : X → X → Prop) (refl : ∀ x, r x x)
    (trans : ∀ x y z, r x y → r y z → r x z) :
    let T := fun x y => ¬ r x y
    le T = r ∧ ∀ P, cl T P = up T P := by
  classical
  intro T
  have eq : le T = r := by
    funext x y
    exact propext ⟨fun h => Classical.byContradiction fun n => h y n (refl y),
      fun e z n k => n (trans x y z e k)⟩
  exact ⟨eq,(exactOrder T).mpr fun y => ⟨y,fun n => n (refl y),by rw [eq]; exact fun _ h => h⟩⟩

/-- Adding a test can change the family of common consequences even
when it makes no new distinctions between individual objects. -/
def add (Q : X → Prop) (x : X) : Option C → Prop
  | none => Q x
  | some c => R x c

theorem addOrder (Q : X → Prop) :
    le (add R Q) = le R ↔ ∀ x y, le R x y → Q x → Q y := by
  constructor
  · intro e x y h
    rw [← e] at h
    exact h none
  · intro h
    funext x y
    apply propext
    refine ⟨fun e c => e (some c),fun e c => ?_⟩
    cases c with
    | none => exact h x y e
    | some c => exact e c

theorem addClosure (Q : X → Prop) :
    cl (add R Q) = cl R ↔ Closed R Q := by
  constructor
  · intro e
    have h : Closed (add R Q) Q := column (add R Q) none
    unfold Closed at h
    rwa [e] at h
  · intro h
    funext P y
    apply propext
    refine ⟨fun e c => e (some c),fun e c k => ?_⟩
    cases c with
    | some c => exact e c k
    | none => exact h y (fun d a => e d fun x b => a x (k x b))

/-- Three levels of admissibility for a proposed operation. -/
def Pulls (f : X → Y) := ∀ d, ∃ c, ∀ x, R x c ↔ S (f x) d
def Continuous (f : X → Y) := ∀ P, Closed S P → Closed R (fun x => P (f x))
def Mono (f : X → Y) := ∀ x y, le R x y → le S (f x) (f y)

theorem continuity (f : X → Y) :
    Continuous R S f ↔ ∀ d, Closed R (fun x => S (f x) d) := by
  constructor
  · exact fun h d => h _ (column S d)
  · exact fun h P k x e => k _ fun d t => h d x fun c a =>
      e c fun y b => a y (t _ b)

theorem pullsContinuous {f : X → Y} (h : Pulls R S f) : Continuous R S f := by
  apply (continuity R S f).mpr
  intro d
  obtain ⟨c,k⟩ := h d
  exact fun x e => (k x).mp (e c fun y b => (k y).mpr b)

theorem continuousMono {f : X → Y} (h : Continuous R S f) : Mono R S f :=
  fun x y e d a => (continuity R S f).mp h d y fun c k => e c (k x a)

theorem compose (T : Z → E → Prop) {f : X → Y} {g : Y → Z}
    (h : Pulls R S f) (k : Pulls S T g) : Pulls R T (g ∘ f) := by
  intro e
  obtain ⟨d,a⟩ := k e
  obtain ⟨c,b⟩ := h d
  exact ⟨c,fun x => (b x).trans (a (f x))⟩

/-- A backward test map specifies a forward operation precisely when
the requested profiles occur. Existence here uses choice. -/
theorem realize (back : D → C) :
    (∃ f : X → Y, ∀ x d, S (f x) d ↔ R x (back d)) ↔
    ∀ x, ∃ y, row S y = fun d => R x (back d) := by
  constructor
  · exact fun ⟨f,h⟩ x => ⟨f x,funext fun d => propext (h x d)⟩
  · intro h
    exact ⟨fun x => Classical.choose (h x),fun x d =>
      Iff.of_eq (congrFun (Classical.choose_spec (h x)) d)⟩

theorem determined (f g : X → Y) (back : D → C)
    (a : ∀ x d, S (f x) d ↔ R x (back d)) (b : ∀ x d, S (g x) d ↔ R x (back d)) :
    ∀ x, row S (f x) = row S (g x) :=
  fun x => funext fun d => propext ((a x d).trans (b x d).symm)

theorem principalTests :
    le (fun x a => le R a x) = le R := by
  funext x y
  exact propext ⟨fun h => h x (fun _ a => a),fun e _ b c a => e c (b c a)⟩

/-- No presentation promise whatsoever. The order determines the entire
closure iff each complement of a principal down-set has a least element.
The empty complement counts as failure (empty conjunction of tests). -/
theorem rigid :
    (∀ (D : Type) (S : X → D → Prop), le S = le R → cl S = cl R) ↔
    ∀ y, ∃ a, ¬ le R a y ∧ ∀ x, ¬ le R x y → le R a x := by
  constructor
  · intro h
    let T := fun x a => le R a x
    let U := fun x a => ¬ le R x a
    have u := presentation (le R) (fun _ _ a => a) (fun _ _ _ e k c a => k c (e c a))
    have t : le T = le R := principalTests R
    have e : ∀ P, cl T P = up T P := by
      intro P
      rw [h _ T t,← h _ U u.1,u.2 P]
      unfold up
      rw [t,u.1]
    have a := (exactOrder T).mp e
    rwa [t] at a
  · intro h
    have least {D : Type} (S : X → D → Prop) (e : le S = le R) : cl S = up R := by
      have a : ∀ P, cl S P = up S P := by
        apply (exactOrder S).mpr
        rw [e]
        intro y
        obtain ⟨b,n,k⟩ := h y
        apply Classical.byContradiction
        intro no
        apply n
        rw [← e]
        intro c v
        apply Classical.byContradiction
        exact fun w => no ⟨c,w,fun x z => (e ▸ k x z : le S b x) c v⟩
      funext P
      rw [a]
      unfold up
      rw [e]
    exact fun _ S e => (least S e).trans (least R rfl).symm

/- An actual client is a path together with its final test. -/
variable {I : Type} {A : I → Type} (L : Language I A) {i j : I}
abbrev Client (i : I) := Σ j, L.Path i j × L.Test j
def accepts (x : A i) (c : Client L i) := L.read c.2.2 (L.run c.2.1 x)

theorem clients (x y : A i) : le (accepts L) x y ↔ L.Refines x y :=
  ⟨fun h j p t => h ⟨j,p,t⟩,fun h c => h c.2.1 c.2.2⟩

theorem path (p : L.Path i j) : Pulls (accepts L) (accepts L) (L.run p) := by
  rintro ⟨k,q,t⟩
  exact ⟨⟨k,L.seq p q,t⟩,fun x => by simp only [accepts,Language.run_seq]⟩

/- For a resource policy, the tests are exactly the future frames. -/
open Compatibility
section Frames
variable (P : Policy X)
def fits (x z : List X) := P.ok (x ++ z)

theorem resource (x y : List X) : row (fits P) x = row (fits P) y ↔ P.obs x = P.obs y := by
  rw [P.exactObs]
  exact ⟨fun e z => Iff.of_eq (congrFun e z), fun h => funext fun z => propext (h z)⟩

theorem frame (a : List X) : Pulls (fits P) (fits P) (fun x => x ++ a) :=
  fun z => ⟨a ++ z,fun x => by simp only [fits,List.append_assoc]⟩

/-- Resource contracts can be closed on either input before combining.
The hypothesis is just closure of the target, with no downward policy. -/
theorem combine (U V W : List X → Prop) (h : Closed (fits P) W) :
    (∀ x y, U x → V y → W (x ++ y)) ↔
    ∀ x y, cl (fits P) U x → cl (fits P) V y → W (x ++ y) := by
  constructor
  · intro k x y u v
    have extend (a : List X) (B : List X → Prop) (b : List X)
        (e : cl (fits P) B b) (f : ∀ z, B z → W (z ++ a)) : W (b ++ a) :=
      pullsContinuous _ _ (frame P a) _ h b fun c g => e c fun z l => g z (f z l)
    have swap (a b : List X) (e : W (a ++ b)) : W (b ++ a) :=
      h _ fun c g => (P.permSame List.perm_append_comm c).mp (g _ e)
    exact extend y U x u fun a l => swap y a (extend a V y v fun b m => swap a b (k a b l m))
  · exact fun k x y u v => k x y (unit _ u) (unit _ v)

end Frames

/-- Recover dependent columns from a backward interpretation of tests.
The telescope is supplied. No substitution or action on columns is given. -/
theorem recoverColumns (t : Telescope.Tel Y) (back : D → C)
    (sep : ∀ y z, row S y = row S z → y = z) :
    (∀ x, ∃ y, row S y = fun d => R x (back d)) ↔
    ∃ p : Telescope.Col X t,
      (∀ x d, S (Telescope.read t p x) d ↔ R x (back d)) ∧
      ∀ q : Telescope.Col X t, (∀ x d, S (Telescope.read t q x) d ↔ R x (back d)) → q = p := by
  rw [← realize R S back]
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨p,e⟩ := Telescope.tabulate t f
    subst f
    exact ⟨p,h,fun q k => Telescope.unique t q p
      (funext fun x => sep _ _ (determined R S _ _ back k h x))⟩
  · exact fun ⟨p,h,_⟩ => ⟨Telescope.read t p,h⟩

theorem route (t : Telescope.Tel Y) (u : Telescope.Tel X) {Z E : Type} (T : Z → E → Prop)
    (p : Telescope.Col X t) (q : Telescope.Col Z u)
    (a : D → C) (b : C → E)
    (h : ∀ x d, S (Telescope.read t p x) d ↔ R x (a d))
    (k : ∀ z c, R (Telescope.read u q z) c ↔ T z (b c)) :
    ∀ z d, S (Telescope.read t (Telescope.route t u p q) z) d ↔ T z (b (a d)) := by
  rw [Telescope.readRoute]
  exact fun z d => (h _ d).trans (k z _)


variable {B : Type} (P : Policy B)
def applyCol (t : Telescope.Tel Y) (p : Telescope.Col X t) (cost : X → List B)
    (x : X × List B) := (Telescope.read t p x.1,x.2 ++ cost x.1)

-- A dependent test chooses its frame from the environment.
def test (x : X × List B) (c : C × (X → List B)) := R x.1 c.1 ∧ fits P x.2 (c.2 x.1)

theorem funded (t : Telescope.Tel Y) (p : Telescope.Col X t) (cost : X → List B)
    (h : Pulls R S (Telescope.read t p)) :
    Pulls (test R P) (test S P) (applyCol t p cost) := by
  rintro ⟨d,z⟩
  obtain ⟨c,k⟩ := h d
  refine ⟨(c,fun x => cost x ++ z (Telescope.read t p x)),?_⟩
  rintro ⟨x,b⟩
  simp only [test,applyCol,fits,List.append_assoc,k]

/-- Sequential substitution adds the second demand in the environment
produced by the first. No exchange or copying is needed for this law. -/
theorem fusion (t : Telescope.Tel Y) (u : Telescope.Tel X)
    (p : Telescope.Col X t) (q : Telescope.Col Z u)
    (a : X → List B) (b : Z → List B) :
    applyCol t p a ∘ applyCol u q b =
      applyCol t (Telescope.route t u p q) (fun z => b z ++ a (Telescope.read u q z)) := by
  funext x
  simp only [Function.comp_apply,applyCol,Telescope.readRoute,List.append_assoc]

namespace Limits
def point (x c : Fin 3) := x = c
def pairTest (x : Fin 3) := x ≠ 2

theorem strictOrder :
    le (add point pairTest) = le point ∧ cl (add point pairTest) ≠ cl point := by
  constructor
  · exact (addOrder ..).mpr fun x y h => by rw [h x rfl]; exact id
  · intro e
    apply (addClosure ..).mp e 2
    · intro c k
      exact False.elim ((by decide : (0 : Fin 3) ≠ 1)
        ((k 0 (by unfold pairTest; decide) : (0 : Fin 3) = c).trans (k 1 (by unfold pairTest; decide)).symm))
    · rfl

theorem strictClosure :
    cl (add point (fun _ => False)) = cl point ∧
    ¬ Pulls point (add point (fun _ => False)) id := by
  constructor
  · apply (addClosure ..).mpr
    intro x e
    have f (c : Fin 3) : x = c := e c fun _ h => h.elim
    exact (by decide : (0 : Fin 3) ≠ 1) ((f 0).symm.trans (f 1))
  · intro h
    obtain ⟨c,k⟩ := h none
    exact (k c).mp rfl

theorem strictMaps :
    (Mono point (add point pairTest) id ∧ ¬ Continuous point (add point pairTest) id) ∧
    (Continuous point (add point (fun _ => False)) id ∧
      ¬ Pulls point (add point (fun _ => False)) id) := by
  refine ⟨⟨?_,?_⟩,⟨?_,strictClosure.2⟩⟩
  · unfold Mono; rw [strictOrder.1]; exact fun _ _ h => h
  · intro h
    exact strictOrder.2 ((addClosure ..).mpr ((continuity ..).mp h none))
  · intro Q h
    unfold Closed at h
    rw [strictClosure.1] at h
    exact h

theorem impossible :
    ¬ ∃ f : Fin 3 → Fin 3, ∀ x d, point (f x) d ↔ point x 0 := by
  rintro ⟨f,h⟩
  exact (by decide : (1 : Fin 3) ≠ 0) ((h 1 (f 1)).mp rfl)

/-- Same named objects and tests, even the same truth table. Identity
alone and identity with negation generate different operations. -/
def bits (flip : Bool) : Language Unit (fun _ => Bool) where
  Op _ _ := Unit
  act _ x := if flip then !x else x
  Test _ := Bool
  read i x := x = i

theorem missingOp :
    (∀ (x c : Bool), (bits false).read (i := ()) c x ↔ (bits true).read (i := ()) c x) ∧
    (∃ p : (bits true).Path () (), ∀ x, (bits true).run p x = !x) ∧
    ¬ ∃ p : (bits false).Path () (), ∀ x, (bits false).run p x = !x := by
  refine ⟨fun _ _ => .rfl,⟨.cons () .done,fun _ => rfl⟩,?_⟩
  have fixed {i j : Unit} (p : (bits false).Path i j) :
      ∀ x, (bits false).run p x = x := by
    induction p with
    | done => exact fun _ => rfl
    | cons _ _ ih => exact fun x => ih x
  rintro ⟨p,h⟩
  exact Bool.false_ne_true ((fixed p false).symm.trans (h false))

/-- Compare missingOp. Negation pulls back every primitive equality test. -/
theorem admitsNegation :
    Pulls (fun x c : Bool => x = c) (fun x c : Bool => x = c) Bool.not := by
  intro c
  exact ⟨!c,fun x => by cases x <;> cases c <;> decide⟩

-- One unit of budget. With only a constant frame and a trivial base
-- observation, even the identity environment map may reveal hidden cost.
def flat (x : Bool × List Unit) (z : List Unit) := (x.2 ++ z).length ≤ 1
def charge (x : Bool × List Unit) : Bool × List Unit :=
  (x.1,x.2 ++ if x.1 then [()] else [])

theorem frameGap : ¬ Mono flat flat charge := by
  intro h
  have a : le flat (false,[()]) (true,[()]) := fun _ e => e
  have e := h _ _ a [] (by simp [flat,charge])
  simp [flat,charge] at e

end Limits
end CompositionOrigin.Incidence
