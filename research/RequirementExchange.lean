import research.ComponentLimits
import research.PolicyRefinement
import research.DeclarationMorphismLaws

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Decision.Exchange
open Yuta.Term Yuta.Metatheory Wiring PolicyRefinement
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

-- A machine with its own private state type for each wired program.
structure Behavior (A O : Type) where
  State : Type
  start : State
  step : Machine State A O

theorem simulations {A B : Type} (ev : ∀ i j, Wire d i j → Behavior A B)
    (a b : Wire d g h) :
    Eqv sig (fun i j w => observe (ev i j w).step (ev i j w).start) a b ↔
    ∀ i j (p : Wire d i g) (q : Wire d h j),
      let x := ev i j (join sig (join sig p a) q)
      let y := ev i j (join sig (join sig p b) q)
      ∃ R, Sim (graph x.step) (graph y.step) Eq Eq R ∧ R x.start y.start := by
  simp only [← machineSim]
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun p =>
    forall_congr' fun q => ⟨congrFun,funext⟩

-- An actual Wire example: two safe exports, only the first is currently inspected.
namespace Pair
open Wiring.Limits

def ports : Ctx := out ++ out

def supply (v : Expr) (ty : TypesWith Listed (asSig {}) [] v (.univ 1)) (use : Spends {} [] v zero) :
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
        first | exact Yuta.Typing.Derivation.univ (conversion := true) | exact ty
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
    refine ⟨?_,⟨⟨fun _ _ => rfl,fun _ _ => rfl,fun p i => p (flip i)⟩,
      by intro _ _ e; contradiction,?_⟩,?_⟩
    · intro i b e
      have t := Yuta.Typing.Derivation.var (conversion := true) (resolve := Yuta.Typing.Listed) (d := Yuta.Typing.Ordered.asSig {}) (flipOk i b e)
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
end Yuta.Decision.Exchange

/- K8 is the same relation for another system: the state is a component and
   the operations are the connections around it. -/
namespace Yuta.Decision.Exchange
open Yuta.Term Yuta.Metatheory Wiring PolicyRefinement
variable {d : Env} (sig : Signature d) {O : Type} (obs : ∀ g h, Wire d g h → O)

abbrev Part (d : Env) := Σ g h, Wire d g h
abbrev Around (d : Env) := Σ i g h j, Wire d i g × Wire d h j

inductive Connect : Policy (Part d) (Around d) O
  | mk {i g h j} (w : Wire d g h) (p : Wire d i g) (q : Wire d h j) :
    Connect ⟨g,h,w⟩ ⟨i,g,h,j,p,q⟩ (obs i j (join sig (join sig p w) q))
      ⟨i,j,join sig (join sig p w) q⟩

theorem asSystem {g h} (a b : Wire d g h) :
    Eqv sig obs a b ↔ Incl (Connect sig obs) ⟨g,h,a⟩ (Connect sig obs) ⟨g,h,b⟩ := by
  constructor
  · intro e
    refine Sim.included (R := fun x y => ∃ g h, ∃ a b : Wire d g h,
      x = ⟨g,h,a⟩ ∧ y = ⟨g,h,b⟩ ∧ Eqv sig obs a b) ?_ ⟨g,h,a,b,rfl,rfl,e⟩
    rintro _ _ ⟨g,h,a,b,rfl,rfl,e⟩ _ _ rfl _ _ ⟨_,p,q⟩
    refine ⟨_,_,.mk b p q,e _ _ p q,_,_,_,_,rfl,rfl,?_⟩
    intro i j x y
    have k := e i j (join sig x p) (join sig q y)
    simp only [assoc] at k ⊢
    exact k
  · intro inc i j p q
    obtain ⟨_,step,_⟩ := inc [(⟨i,g,h,j,p,q⟩,_)] ⟨_,.mk a p q,trivial⟩
    generalize e : obs i j (join sig (join sig p a) q) = o at step
    cases step
    rfl

#print axioms asSystem
end Yuta.Decision.Exchange
