import research.M1.Component
import research.UKModel.Unification
import research.UK4.Agreement

namespace M1.Observation
open PolicyRefinement
variable {X Y Z A O : Type} {f : Machine X A O} {g : Machine Y A O} {h : Machine Z A O}
  {R : X → Y → Prop} {S : Y → Z → Prop}

def Sim (f : Machine X A O) (g : Machine Y A O) (R : X → Y → Prop) :=
  ∀ x y, R x y → ∀ a, (f x a).1 = (g y a).1 ∧ R (f x a).2 (g y a).2

def chain (R : X → Y → Prop) (S : Y → Z → Prop) (x : X) (z : Z) :=
  ∃ y, R x y ∧ S y z

theorem compose (r : Sim f g R) (s : Sim g h S) : Sim f h (chain R S) := by
  rintro x z ⟨y,u,v⟩ a
  exact ⟨(r x y u a).1.trans (s y z v a).1, (g y a).2,(r x y u a).2,(s y z v a).2⟩

def Same (f : Machine X A O) (g : Machine Y A O) (x : X) (y : Y) :=
  ∀ xs, observe f x xs = observe g y xs

theorem traces (r : Sim f g R) {x y} (u : R x y) : Same f g x y := by
  intro xs
  induction xs generalizing x y with
  | nil => rfl
  | cons a xs ih => simp only [observe,(r x y u a).1,ih (r x y u a).2]

theorem largest (f : Machine X A O) (g : Machine Y A O) : Sim f g (Same f g) := by
  intro x y e a
  have t (xs) := List.cons.inj (e (a::xs))
  exact ⟨(t []).1,fun xs => (t xs).2⟩

theorem iffSim (x : X) (y : Y) : Same f g x y ↔ ∃ r, Sim f g r ∧ r x y :=
  ⟨fun e => ⟨_,largest f g,e⟩,fun ⟨_,s,r⟩ => traces s r⟩

-- Migrating every state is stronger than relating just the start states.
theorem migration (m : Y → Z)
    (comm : ∀ y a, h (m y) a = ((g y a).1,m (g y a).2)) :
    Sim g h (fun y z => m y = z) := by
  rintro y _ rfl a
  rw [comm]; exact ⟨rfl,rfl⟩

theorem exchangeThenMigrate {C D S A O : Type} [DecidableEq C] [DecidableEq D]
    {p : Policy S A O} (det : Functional p)
    {f : Machine C A O} {g : Machine D A O} {v : C → S} {w : D → S}
    {c : C} {d : D} (start : v c = w d)
    {I : C → Prop} {J : D → Prop} [DecidablePred I] [DecidablePred J]
    {cs : List C} {ds : List D} {as bs : List A}
    (left : UK4.Certificate.check f c I cs as = true)
    (right : UK4.Certificate.check g d J ds bs = true)
    (lc : ∀ x ∈ cs, ∀ a, ∃ b ∈ as, (f x a).2 = (f x b).2)
    (rc : ∀ x ∈ ds, ∀ a, ∃ b ∈ bs, (g x a).2 = (g x b).2)
    (lp : ∀ x, I x → Preserves p f v x)
    (rp : ∀ x, J x → Preserves p g w x)
    {T : Type} (target : Machine T A O) (m : D → T)
    (comm : ∀ y a, target (m y) a = ((g y a).1,m (g y a).2)) :
    Same f target c (m d) := by
  have e : Same f g c d := UKModel.Unification.exchange det start left right lc rc lp rp
  exact traces (compose (largest f g) (migration m comm)) ⟨d,e,rfl⟩

-- One complete call per action. No claim about individual VM steps.
open UK4 UK4.Agreement
variable {p : UK35.Bridge.Project}
abbrev Input (a : Program p) := {x : UK2.Expr // ∃ i, Admitted a x i}
def source (a : Program p) (fuel : Input a → Nat) : Machine Unit (Input a) (UK2.E UK25.View) :=
  fun _ x => ((UK2.norm (fuel x) (UK2.expanded p.env (a.source x.val))).bind
    (UK25.payload p.env (fuel x)),())
def compiled (a : Program p) (fuel : Input a → Nat) : Machine Unit (Input a) (UK2.E UK25.View) :=
  fun _ x => (a.execute x.val (fuel x),())

theorem compiler (a : Program p) :
    ∃ threshold : Input a → Nat, ∀ fuel : Input a → Nat, (∀ x, threshold x ≤ fuel x) →
      Sim (source a fuel) (compiled a fuel) Eq := by
  have enough (x : Input a) : ∃ N, ∀ n ≥ N,
      (UK2.norm n (UK2.expanded p.env (a.source x.val))).bind (UK25.payload p.env n) =
        a.execute x.val n := by
    obtain ⟨i,j⟩ := x.property
    obtain ⟨u,v,N,h⟩ := settles a j
    refine ⟨N,fun n le => ?_⟩
    obtain ⟨l,r,k⟩ := h n le
    rw [l,r]; exact k
  refine ⟨fun x => Classical.choose (enough x),?_⟩
  intro fuel ok _ _ _ x
  exact ⟨Classical.choose_spec (enough x) _ (ok x),rfl⟩

-- If machines can choose outputs, one-sided matching gives only inclusion.
theorem nondeterministic :
    (∀ o : Bool, o = false → (o = false ∨ o = true)) ∧
    ¬ (∀ o : Bool, (o = false ∨ o = true) → o = false) :=
  ⟨fun _ e => .inl e,fun h => Bool.noConfusion (h true (.inr rfl))⟩
#print axioms iffSim
#print axioms exchangeThenMigrate
#print axioms compiler
end M1.Observation

namespace M1.Observation
open UK2 UK3 M1.Wiring PolicyRefinement
-- Interpret each wired program by a machine with its own private state type.
structure Behavior (A O : Type) where
  State : Type
  start : State
  step : Machine State A O

theorem connected {A O : Type} {d : Env} {g h : Ctx} (sig : Signature d)
    (eval : ∀ k, Wire d g k → Behavior A O) (a b : Wire d g h) :
    (contextual sig (fun k w => observe (eval k w).step (eval k w).start)).rel a b ↔
    ∀ k (x : Wire d h k),
      let l := eval k (join sig a x)
      let r := eval k (join sig b x)
      ∃ R, Sim l.step r.step R ∧ R l.start r.start := by
  constructor
  · intro e k x
    exact (iffSim _ _).mp (congrFun (e k x))
  · intro e k x
    exact funext ((iffSim _ _).mpr (e k x))
#print axioms connected
end M1.Observation
