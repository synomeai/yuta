import research.M1.ComponentLimits
import research.M1.Simulation
import research.UK3.MorphismLaws

namespace M1.Exchange
open UK2 UK3 Wiring Observation PolicyRefinement
variable {d : Env} {g h k l : Ctx} (sig : Signature d)
  {O : Type} (obs : ∀ g h, Wire d g h → O)

-- Consumers may wrap the result and suppliers may complete outstanding imports.
def Eqv (a b : Wire d g h) :=
  ∀ i j (p : Wire d i g) (q : Wire d h j),
    obs i j (join sig (join sig p a) q) = obs i j (join sig (join sig p b) q)

theorem current {a b : Wire d g h} (e : Eqv sig obs a b) : obs g h a = obs g h b := by
  simpa only [leftId,rightId] using e g h (unit d g) (unit d h)

theorem equiv : Equivalence (Eqv sig obs (g := g) (h := h)) :=
  ⟨fun _ _ _ _ _ => rfl, fun e i j p q => (e i j p q).symm,
    fun e f i j p q => (e i j p q).trans (f i j p q)⟩

theorem both {a b : Wire d g h} {x y : Wire d h k}
    (e : Eqv sig obs a b) (f : Eqv sig obs x y) :
    Eqv sig obs (join sig a x) (join sig b y) := by
  intro i j p q
  have u := e i j p (join sig x q)
  have v := f i j (join sig p b) q
  simp only [assoc] at u v ⊢
  exact u.trans v

theorem largestStable (r : ∀ g h, Wire d g h → Wire d g h → Prop)
    (refl : ∀ i j w, r i j w w)
    (merge : ∀ i j m a b x y, r i j a b → r j m x y →
      r i m (join sig a x) (join sig b y))
    (sound : ∀ i j a b, r i j a b → obs i j a = obs i j b)
    {a b : Wire d g h} (e : r g h a b) : Eqv sig obs a b := by
  intro i j p q
  exact sound _ _ _ _ (merge _ _ _ _ _ _ _ (merge _ _ _ _ _ _ _ (refl _ _ p) e) (refl _ _ q))

-- K4b is precisely the observation for a fixed upstream client.
theorem viaClients (a b : Wire d g h) :
    Eqv sig obs a b ↔ ∀ i (p : Wire d i g),
      (contextual sig (obs i)).rel (join sig p a) (join sig p b) := by
  constructor
  · exact fun e i p j q => e i j p q
  · exact fun e i j p q => e i p j q

theorem simulations {A B : Type} (ev : ∀ i j, Wire d i j → Behavior A B)
    (a b : Wire d g h) :
    Eqv sig (fun i j w => observe (ev i j w).step (ev i j w).start) a b ↔
    ∀ i j (p : Wire d i g) (q : Wire d h j),
      let x := ev i j (join sig (join sig p a) q)
      let y := ev i j (join sig (join sig p b) q)
      ∃ R, Sim x.step y.step R ∧ R x.start y.start := by
  constructor
  · intro e i j p q
    exact (iffSim _ _).mp (congrFun (e i j p q))
  · intro e i j p q
    exact funext ((iffSim _ _).mpr (e i j p q))

-- An actual Wire example: two safe exports, only the first is currently inspected.
namespace Pair
open Wiring.Limits

def ports : Ctx := out ++ out

def supply (v : Expr) (ty : Judges {} [] v (.univ 1)) (use : Spends {} [] v zero) :
    Wire {} ports [] where
  sub := fun i => if i = 0 then .univ 0 else v
  cost := fun _ => zero
  safe := by intro _ _ i; exact Fin.elim0 i
  valid := by
    refine ⟨?_,⟨a.valid.2.1.linear,by intro _ _ e; contradiction,?_⟩,?_⟩
    · intro i b e
      match i with
      | 0 | 1 =>
        simp [ports,out] at e
        subst b
        simp [lift,mapVars]
        first | exact Judges.univ | exact ty
      | _+2 => simp [ports,out] at e
    · intro _ _ i b e; simp [resources] at e
    · intro i _ _
      dsimp only
      split
      · exact Spends.univ
      · exact use

def first := supply (.univ 0) .univ .univ
def second := supply (.pi .many .index (.univ 0) (.univ 0)) (.pi .univ .univ) .pi

def flip : Nat → Nat | 0 => 1 | 1 => 0 | n+2 => n+2

def swap : Wire {} ports ports where
  sub := fun i => .var (flip i)
  cost := fun u i => u (flip i)
  safe := by
    intro u h i
    obtain ⟨i,e⟩ := i
    match i with
    | 0 => exact h ⟨1,by decide⟩
    | 1 => exact h ⟨0,by decide⟩
    | _+2 => simp [resources,ports,out] at e; omega
  valid := by
    have flipOk (i : Nat) (b : Binder) (e : ports[i]? = some b) : ports[flip i]? = some b := by
      match i with
      | 0 | 1 => exact e
      | _+2 => simp [ports,out] at e
    refine ⟨?_,⟨⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun p i => p (flip i)⟩,
      by intro _ _ e; contradiction,?_⟩,?_⟩
    · intro i b e
      have t := Judges.var (d := {}) (flipOk i b e)
      match i with
      | 0 | 1 => simp [ports,out] at e; subst b; simpa [lift,mapVars] using t
      | _+2 => simp [ports,out] at e
    · intro u h i b e
      exact h (flip i) b (flipOk i b e)
    · intro i b e
      have r : (fun j => delta i (flip j)) = delta (flip i) := by
        funext j
        match i,j with
        | 0,0 | 0,1 | 1,0 | 1,1 | 0,_+2 | 1,_+2 | _+2,0 | _+2,1 | _+2,_+2 =>
          simp [flip,delta]
      dsimp only
      rw [r]
      exact Spends.var (flipOk i b e)

def peek (_i _j : Ctx) (w : Wire {} _i _j) := w.sub 0

theorem hidden : (contextual Limits.sig (peek ports)).rel first second ∧
    ¬ Eqv Limits.sig peek first second := by
  constructor
  · intro j x
    rfl
  · intro e
    have h := e ports [] swap (unit {} [])
    rw [rightId,rightId] at h
    simp [peek,join,swap,flip,first,second,supply] at h
end Pair

-- UK-H13: an observation on final terms cannot distinguish staging itself.
theorem stageObs {η θ : SigMap} (cl : η.Closed) (s r : Sub) (t : Expr) (see : Expr → O) :
    see (run r (η.act (run s (θ.act t)))) =
    see (run (run r ∘ η.act ∘ s) ((η.comp θ).act t)) := congrArg see (SigMap.stages cl s r t)

#print axioms both
#print axioms largestStable
#print axioms simulations
#print axioms Pair.hidden
#print axioms stageObs
end M1.Exchange
