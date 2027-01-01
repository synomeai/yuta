import Yuta.Kernel_ComponentWiring
import Yuta.Kernel_ResourceConservation
namespace Yuta.Decision.Wiring
open Yuta.Term Yuta.Metatheory
variable {d : Env} {g h k : Ctx} (sig : Signature d)

-- A component supplies g when given an implementation of h in ANY later context.
abbrev Service (d : Env) (g h : Ctx) := ∀ k, Wire d h k → Wire d g k

def Natural (p : Service d g h) : Prop :=
  ∀ k l (x : Wire d h k) (y : Wire d k l),
    p l (join sig x y) = join sig (p k x) y

def Models (p : Service d g h) (a : Wire d g h) :=
  ∀ k (x : Wire d h k), p k x = join sig a x

def extract (p : Service d g h) := p h (unit d h)

theorem recover (p : Service d g h) (n : Natural sig p) : Models sig p (extract p) := by
  intro k x
  simpa only [leftId,extract] using n h k (unit d h) x

theorem unique (p : Service d g h) (a : Wire d g h) (m : Models sig p a) :
    a = extract p := by simpa [extract,rightId] using (m h (unit d h)).symm

theorem characterize (p : Service d g h) :
    Natural sig p ↔ ∃ a, Models sig p a ∧ ∀ b, Models sig p b → b = a := by
  constructor
  · intro n
    exact ⟨extract p,recover sig p n,fun a m => unique sig p a m⟩
  · rintro ⟨a,m,_⟩ k l x y
    rw [m,m,assoc]

theorem pipeline (p : Service d g h) (q : Service d h k)
    (np : Natural sig p) (nq : Natural sig q) :
    Models sig (fun l x => p l (q l x)) (join sig (extract p) (extract q)) := by
  intro l x
  dsimp only
  rw [recover sig p np, recover sig q nq, assoc]

-- Observational version. Post-composition must respect the chosen equivalence.
structure ViewEq (sig : Signature d) (g : Ctx) where
  rel : ∀ {h}, Wire d g h → Wire d g h → Prop
  eqv : ∀ h, Equivalence (rel (h := h))
  stable : ∀ {h k} {a b : Wire d g h}, rel a b → ∀ x : Wire d h k,
    rel (join sig a x) (join sig b x)

variable (v : ViewEq sig g)
def Represents (p : Service d g h) (a : Wire d g h) :=
  ∀ k (x : Wire d h k), v.rel (p k x) (join sig a x)

theorem observed (p : Service d g h) :
    (∀ k l (x : Wire d h k) (y : Wire d k l),
      v.rel (p l (join sig x y)) (join sig (p k x) y)) ↔
    ∃ a, Represents sig v p a := by
  constructor
  · intro n
    exact ⟨extract p,fun k x => by simpa only [leftId,extract] using n h k (unit d h) x⟩
  · rintro ⟨a,m⟩ k l x y
    have t := v.stable (m k x) y
    rw [assoc] at t
    exact (v.eqv l).trans (m l _) ((v.eqv l).symm t)

theorem observableUnique (p : Service d g h) (a b : Wire d g h)
    (ha : Represents sig v p a) (hb : Represents sig v p b) : v.rel a b := by
  have e := (v.eqv h).trans ((v.eqv h).symm (ha h (unit d h))) (hb h (unit d h))
  simpa only [rightId] using e

#print axioms characterize
#print axioms pipeline
#print axioms observed
#print axioms observableUnique
end Yuta.Decision.Wiring

namespace Yuta.Decision.Wiring
open Yuta.Term Yuta.Metatheory
variable {d : Env} {g : Ctx} (sig : Signature d) {O : Type}
  (obs : ∀ h, Wire d g h → O)

-- The largest post-composition-stable equivalence refining a given observation.
def contextual : ViewEq sig g where
  rel := fun {h} a b => ∀ k (x : Wire d h k), obs k (join sig a x) = obs k (join sig b x)
  eqv := fun _ => ⟨fun _ _ _ => rfl,fun e k x => (e k x).symm,
    fun e f k x => (e k x).trans (f k x)⟩
  stable := by
    intro h k a b e x l y
    rw [assoc,assoc]
    exact e l (join sig x y)

theorem now {h} {a b : Wire d g h} (e : (contextual sig obs).rel a b) :
    obs h a = obs h b := by simpa only [rightId] using e h (unit d h)

theorem greatest (v : ViewEq sig g)
    (ok : ∀ h (a b : Wire d g h), v.rel a b → obs h a = obs h b)
    {h} {a b : Wire d g h} (e : v.rel a b) : (contextual sig obs).rel a b :=
  fun k x => ok k _ _ (v.stable e x)

#print axioms greatest
end Yuta.Decision.Wiring
