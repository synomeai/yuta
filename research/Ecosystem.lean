/- A model of continued maintenance. Events represent the obligations chosen
   by a receiver. An action is a whole response strategy committed before
   the external outcome. This model is independent of a particular checker. -/
namespace Yuta.Ecosystem

structure System (W E A : Type) where
  good : W → Prop
  required : W → E → Prop
  authorized : W → E → A → Prop
  outcome : W → E → A → W → Prop

variable {W E A : Type} (s : System W E A)

def Handles (P : W → Prop) (w : W) (e : E) (a : A) :=
  s.authorized w e a ∧ (∃ v, s.outcome w e a v) ∧
    ∀ v, s.outcome w e a v → P v

def Next (P : W → Prop) (w : W) :=
  s.good w ∧ ∀ e, s.required w e → ∃ a, Handles s P w e a

def Invariant (P : W → Prop) := ∀ w, P w → Next s P w

def Viable (w : W) := ∃ P, Invariant s P ∧ P w

theorem mono {P Q : W → Prop} (h : ∀ w, P w → Q w) {w} (hw : Next s P w) :
    Next s Q w := by
  refine ⟨hw.1, fun e req => ?_⟩
  obtain ⟨a,auth,ex,all⟩ := hw.2 e req
  exact ⟨a,auth,ex,fun v r => h v (all v r)⟩

theorem greatest {P : W → Prop} (h : Invariant s P) {w} (hw : P w) :
    Viable s w := ⟨P,h,hw⟩

theorem maintain : Invariant s (Viable s) := by
  rintro w ⟨P,h,p⟩
  exact mono s (fun _ => greatest s h) (h w p)

theorem fixed (w : W) : Viable s w ↔ Next s (Viable s) w :=
  ⟨maintain s w, greatest s (P := Next s (Viable s))
    (fun _ h => mono s (maintain s) h)⟩

-- A successful deployment still needs to preserve the invariant.
-- Existence of a different good response cannot justify the action taken.
inductive History (P : W → Prop) : W → W → Prop where
  | start (w) : History P w w
  | step {w v u e a} : History P w v → Handles s P v e a →
      s.outcome v e a u → History P w u

theorem preserved {P : W → Prop} (inv : Invariant s P) {w v} (p : P w)
    (trace : History s P w v) : s.good v ∧ Viable s v := by
  have hv : P v := by
    cases trace with
    | start => exact p
    | step _ h out => exact h.2.2 _ out
  exact ⟨(inv v hv).1,greatest s inv hv⟩

-- A change of implementation, toolchain or representation. Related states
-- carry the same public obligations. Every permitted old response preserving
-- viability can be implemented with no unmatched new outcome.
variable {V B : Type} (t : System V E B)

structure Replacement (R : W → V → Prop) : Prop where
  good : ∀ w v, R w v → s.good w → t.good v
  events : ∀ w v, R w v → ∀ e, s.required w e ↔ t.required v e
  respond : ∀ w v, R w v → ∀ e, s.required w e → ∀ a,
    Handles s (Viable s) w e a →
    ∃ b, t.authorized v e b ∧ (∃ u, t.outcome v e b u) ∧
      ∀ u, t.outcome v e b u → ∃ x, s.outcome w e a x ∧ R x u

theorem replace {R : W → V → Prop} (sim : Replacement s t R)
    {w v} (rel : R w v) (h : Viable s w) : Viable t v := by
  refine ⟨fun u => ∃ x, Viable s x ∧ R x u,?_,w,h,rel⟩
  rintro u ⟨x,hx,r⟩
  obtain ⟨good,can⟩ := maintain s x hx
  refine ⟨sim.good x u r good,fun e req => ?_⟩
  have old := (sim.events x u r e).mpr req
  obtain ⟨a,ha⟩ := can e old
  obtain ⟨b,auth,ex,all⟩ := sim.respond x u r e old a ha
  refine ⟨b,auth,ex,fun y hy => ?_⟩
  obtain ⟨z,hz,rz⟩ := all y hy
  exact ⟨z,ha.2.2 z hz,rz⟩

-- Both states can run today's program. Only the first retains a way
-- to perform the next required rebuild.
def rebuild : System Bool Unit Bool where
  good _ := True
  required _ _ := True
  authorized w _ _ := w = true
  outcome _ _ keepSource v := v = keepSource

theorem canRebuild : Viable rebuild true := by
  refine ⟨fun w => w = true,?_,rfl⟩
  intro w hw
  exact ⟨trivial,fun _ _ => ⟨true,hw,⟨true,rfl⟩,fun _ h => h⟩⟩

theorem lostSource : ¬ Viable rebuild false := by
  intro h
  obtain ⟨_,bad,_⟩ := (maintain rebuild false h).2 () trivial
  exact Bool.false_ne_true bad

theorem currentSuccessInsufficient :
    Handles rebuild rebuild.good true () false ∧
    ¬ Handles rebuild (Viable rebuild) true () false :=
  ⟨⟨rfl,⟨false,rfl⟩,fun _ _ => trivial⟩,fun h => lostSource (h.2.2 false rfl)⟩

-- A single successful outcome does not cover the environment's choice.
def unreliable : System Bool Unit Unit where
  good w := w = true
  required _ _ := True
  authorized _ _ _ := True
  outcome _ _ _ _ := True

theorem luckyRunInsufficient :
    (∃ v, unreliable.outcome true () () v ∧ unreliable.good v) ∧
    ¬ Viable unreliable true := by
  refine ⟨⟨true,trivial,rfl⟩,fun h => ?_⟩
  obtain ⟨_,_,_,all⟩ := (maintain unreliable true h).2 () trivial
  exact Bool.false_ne_true (maintain unreliable false (all false trivial)).1

#print axioms fixed
#print axioms preserved
#print axioms replace
#print axioms currentSuccessInsufficient
#print axioms luckyRunInsufficient
end Yuta.Ecosystem
