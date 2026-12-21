import research.Requirement

namespace Requirement
variable {C W X Y Z B : Type}

-- CS11. The builder chooses before seeing the world's hidden state.
def contract (C W : Type) (assumeW : W → Prop) (G : C → W → Prop) :=
  law C (fun c => ∀ w, assumeW w → G c w)

theorem strengthen {A A' : W → Prop} {G G' : C → W → Prop}
    (a : ∀ w, A w → A' w) (g : ∀ c w, A w → G' c w → G c w)
    (p : Real (contract C W A' G')) :
    ∀ w, A w → G p.1 w :=
  fun w h => g _ w h (p.2.down w (a w h))

-- One total policy on the observable input. Nonempty output permits
-- arbitrary defaults on unreachable views. This uses classical choice.
theorem policy (v : W → X) (G : W → B → Prop) [Nonempty B] :
    (∃ f : X → B, ∀ w, G w (f (v w))) ↔
    ∀ x, ∃ b, ∀ w, v w = x → G w b := by
  constructor
  · rintro ⟨f,h⟩ x
    exact ⟨f x,fun w e => e ▸ h w⟩
  · intro h
    exact ⟨fun x => Classical.choose (h x),
      fun w => Classical.choose_spec (h (v w)) w rfl⟩

example : (∀ w : Bool, ∃ b : Bool, b = w) ∧
    ¬ ∃ f : Unit → Bool, ∀ w : Bool, f () = w := by
  refine ⟨fun w => ⟨w,rfl⟩,?_⟩
  rintro ⟨f,h⟩; exact Bool.false_ne_true ((h false).symm.trans (h true))

-- CS12. A complete run includes stuttering and cost. Invariance does
-- not imply eventual release. A strict natural rank gives a deadline.
theorem invariant (r : Nat → X) (I : X → Prop) (start : I (r 0))
    (step : ∀ n, I (r n) → I (r (n+1))) : ∀ n, I (r n) := by
  intro n; induction n with
  | zero => exact start
  | succ n ih => exact step n ih

theorem deadline (rank : Nat → Nat) (done : Nat → Prop)
    (drop : ∀ n, ¬ done n → rank (n+1) < rank n) :
    ∃ n, n ≤ rank 0 ∧ done n := by
  apply Classical.byContradiction; intro h
  have aux : ∀ n, n ≤ rank 0 + 1 → rank n + n ≤ rank 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      intro e
      have s := ih (by omega)
      have d := drop n (fun q => h ⟨n,by omega,q⟩)
      omega
  have := aux (rank 0 + 1) (by omega)
  omega

example : ∃ held : Nat → Bool, (∀ n, held n = held (n+1)) ∧ ¬ ∃ n, held n = false :=
  ⟨fun _ => true,fun _ => rfl,by simp⟩

example : ¬ ∃ g : Unit → Prop, ∀ t : Unit × Nat, g t.1 ↔ t.2 ≤ 1 := by
  rintro ⟨g,h⟩
  exact (by decide : ¬ 2 ≤ 1) ((h ((),2)).mp ((h ((),0)).mpr (by decide)))

-- CS13. Universal two-run laws are downward closed. With independent
-- nondeterministic outputs even self-comparison requires uniqueness.
def PairLaw (D : W → B → Prop) (R : W → W → Prop) (Q : B → B → Prop) :=
  ∀ w v x y, R w v → D w x → D v y → Q x y

theorem narrow {D E : W → B → Prop} {R Q} (h : PairLaw D R Q)
    (sub : ∀ w b, E w b → D w b) : PairLaw E R Q :=
  fun w v x y r a b => h w v x y r (sub _ _ a) (sub _ _ b)

theorem composePair {f : X → Y → Prop} {g : Y → Z → Prop} {R S T}
    (a : PairLaw f R S) (b : PairLaw g S T) :
    PairLaw (fun x z => ∃ y, f x y ∧ g y z) R T := by
  rintro x x' z z' r ⟨y,p,q⟩ ⟨y',p',q'⟩
  exact b y y' z z' (a x x' y y' r p p') q q'

def constantOut (b : Bool) : Bool → Bool → Prop := fun _ y => y = b
example : (∀ b, PairLaw (constantOut b) (fun _ _ => True) Eq) ∧
    ¬ PairLaw (fun w y => constantOut w w y) (fun _ _ => True) Eq :=
  ⟨fun _ _ _ _ _ _ h k => h.trans k.symm,
    fun h => Bool.false_ne_true (h false true false true trivial rfl rfl)⟩

-- CS14. A law on specifications can itself require realizability.
def adequate (C : Type) (intent : C → Prop) :=
  law (C → Prop) (fun s => (∃ c, s c) ∧ ∀ c, s c → intent c)

theorem possible (intent : C → Prop) :
    Nonempty (Real (adequate C intent)) ↔ ∃ c, intent c := by
  constructor
  · rintro ⟨⟨s,⟨⟨⟨c,h⟩,k⟩⟩⟩⟩; exact ⟨c,k c h⟩
  · exact fun h => ⟨⟨intent,⟨h,fun _ p => p⟩⟩⟩

example : ∃ s goal : Bool → Prop, s false ∧ goal false ∧ s true ∧ ¬ goal true :=
  ⟨fun _ => True,fun c => c = false,trivial,rfl,trivial,by decide⟩

-- CS15. A transformation must carry evidence indexed by the actual
-- input and output. Observation may include a trace and resource state.
def move (X Y : Type) (D : X → B → Prop) (E : Y → B → Prop) (R : X → Y → Prop) :=
  transform X (fun _ => Y) (fun x y => R x y ∧ ∀ b, E y b → D x b)

def thenMove {D : X → B → Prop} {E : Y → B → Prop} {F : Z → B → Prop}
    {R : X → Y → Prop} {S : Y → Z → Prop}
    (f : Real (move X Y D E R)) (g : Real (move Y Z E F S)) :
    Real (move X Z D F (fun x z => ∃ y, R x y ∧ S y z)) :=
  ⟨fun x => g.1 (f.1 x),⟨fun x =>
    ⟨⟨f.1 x,(f.2.down x).1,(g.2.down (f.1 x)).1⟩,
      fun b e => (f.2.down x).2 b ((g.2.down (f.1 x)).2 b e)⟩⟩⟩

-- Without a productivity obligation a dead target refines anything.
example : Nonempty (Real (move Unit Unit (fun _ b : Unit => b = ())
    (fun _ _ => False) (fun _ _ => True))) :=
  ⟨⟨id,⟨fun _ => ⟨trivial, fun _ h => False.elim h⟩⟩⟩⟩

end Requirement

namespace Requirement
variable {X Y Z B : Type} {D : X → B → Prop} {E : Y → B → Prop} {F : Z → B → Prop}
    {R : X → Y → Prop} {S : Y → Z → Prop}

def Live (f : Real (move X Y D E R)) :=
  ∀ x, (∃ b, D x b) → ∃ b, E (f.1 x) b

theorem thenLive (f : Real (move X Y D E R)) (g : Real (move Y Z E F S))
    (a : Live f) (b : Live g) : Live (thenMove f g) :=
  fun x h => b _ (a x h)

-- Reflexive policy facts alone cannot recover correlation across worlds.
example : ¬ ∃ s : Bool → Bool → Prop, ∀ f : Bool → Bool,
    (∀ x, s x (f x)) ↔ PairLaw (fun w b => b = f w) (fun _ _ => True) Eq := by
  rintro ⟨s,h⟩
  have all (b : Bool) := (h (fun _ => b)).mpr
    (fun _ _ _ _ _ e u => e.trans u.symm)
  exact Bool.false_ne_true ((h id).mp (fun x => all x x) false true false true trivial rfl rfl)
end Requirement
