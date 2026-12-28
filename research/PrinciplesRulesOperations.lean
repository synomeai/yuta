import research.PrinciplesRulesLeast
import research.WorldMaintenance
import research.WorldRecoveryAuthority

namespace Yuta.Foundation
variable {W E A C : Type}

structure Policy (E A : Type) where
  good : Prop
  required : E → Prop
  authorized : E → A → Prop

def observe (s : Ecosystem.System W E A) : System W (E × A) (Policy E A) where
  view w := ⟨s.good w,s.required w,s.authorized w⟩
  step w p := s.outcome w p.1 p.2

def interpret (r : System C (E × A) (Policy E A)) : Ecosystem.System C E A where
  good c := (r.view c).good
  required c := (r.view c).required
  authorized c := (r.view c).authorized
  outcome c e a := r.step c (e,a)

variable (s : Ecosystem.System W E A)
variable {code : W → C} {r : System C (E × A) (Policy E A)}

theorem roundTrip : interpret (observe s) = s := rfl

/-- Invariants survive even with adversarial choices and empty outcomes. -/
theorem moveInvariant (p : Exact (observe s) code r) (P : W → Prop)
    (h : Ecosystem.Invariant s P) :
    Ecosystem.Invariant (interpret r) (fun c => ∃ w, P w ∧ code w = c) := by
  rintro _ ⟨w,pw,rfl⟩
  obtain ⟨g,handle⟩ := h w pw
  have obs := p.now w
  refine ⟨?_,?_⟩
  · change (r.view (code w)).good; rw [obs]; exact g
  · intro e req
    change (r.view (code w)).required e at req
    rw [obs] at req
    obtain ⟨a,auth,⟨v,u⟩,all⟩ := handle e req
    refine ⟨a,?_,⟨code v,(p.next w (e,a) _).mpr ⟨v,u,rfl⟩⟩,?_⟩
    · change (r.view (code w)).authorized e a; rw [obs]; exact auth
    · intro c m
      obtain ⟨x,t,l⟩ := (p.next w (e,a) c).mp m
      exact ⟨x,all x t,l⟩

theorem liftInvariant (p : Exact (observe s) code r) (P : C → Prop)
    (h : Ecosystem.Invariant (interpret r) P) :
    Ecosystem.Invariant s (P ∘ code) := by
  intro w pw
  obtain ⟨g,handle⟩ := h (code w) pw
  change (r.view (code w)).good at g
  change ∀ e, (r.view (code w)).required e → _ at handle
  rw [p.now] at g handle
  refine ⟨g,?_⟩
  intro e req
  obtain ⟨a,auth,⟨c,m⟩,all⟩ := handle e req
  change (r.view (code w)).authorized e a at auth
  rw [p.now] at auth
  obtain ⟨v,u,_⟩ := (p.next w (e,a) c).mp m
  exact ⟨a,auth,⟨v,u⟩,fun x t => all _ ((p.next w (e,a) _).mpr ⟨x,t,rfl⟩)⟩

theorem viable (p : Exact (observe s) code r) (x : W) :
    Ecosystem.Viable s x ↔ Ecosystem.Viable (interpret r) (code x) := by
  constructor
  · rintro ⟨P,h,w⟩
    exact ⟨_,moveInvariant s p P h,x,w,rfl⟩
  · rintro ⟨P,h,w⟩
    exact ⟨_,liftInvariant s p P h,w⟩

theorem minimalViable (x : W) :
    Ecosystem.Viable s x ↔
    Ecosystem.Viable (interpret (reduced (observe s))) (save (observe s) x) :=
  viable s (enough _) x

open Recovery.Authority Recovery.Boundary

def authority : System Cell Request (Ticket × Bool) where
  view := visible
  step x a y := move x a.1 a.2 = some y

theorem latent (t : Ticket) :
    authority.view ⟨t,.revoked⟩ = authority.view ⟨t,.committed⟩ ∧
    save authority ⟨t,.revoked⟩ ≠ save authority ⟨t,.committed⟩ := by
  refine ⟨rfl,?_⟩
  intro e
  have enabled : authority.step ⟨t,.revoked⟩ (t,.recover) ⟨next t,.owned⟩ := by
    simp [authority,move,edge,terminal]
  obtain ⟨v,bad,_⟩ := (stable authority).go ((saved _).mp e) _ _ enabled
  simp [authority,move,edge] at bad

end Yuta.Foundation

namespace Yuta.Foundation
open Recovery.Authority Recovery.Boundary

/-- Even without any current display, possible requests recover the entire cell. -/
def silent : System Cell Request Unit := { authority with view := fun _ => () }

theorem recoverCell {x y : Cell} (h : ∀ t a, May x t a ↔ May y t a) : x = y := by
  have et : x.ticket = y.ticket :=
    ((enabled y _ .timeout).mp ((h x.ticket .timeout).mp
      ((enabled x _ .timeout).mpr ⟨rfl,by cases x.phase <;> rfl⟩))).1
  have ep (a : Action) : (edge x.phase a).isSome = true ↔ (edge y.phase a).isSome = true := by
    simpa only [enabled,et,true_and] using h x.ticket a
  have a := ep .submit
  have b := ep .start
  have c := ep .fence
  have d := ep .resume
  have e := ep .recover
  cases x with
  | mk t p =>
    cases y with
    | mk u q =>
      simp only at et a b c d e
      subst u
      cases p <;> cases q <;> simp_all [edge]

theorem noCellLoss : Function.Injective (save silent) := by
  intro x y h
  have p := (saved silent).mp h
  apply recoverCell
  intro t a
  constructor
  · rintro ⟨v,m⟩
    obtain ⟨w,e,_⟩ := (stable silent).go p (t,a) v m
    exact ⟨w,e⟩
  · rintro ⟨v,m⟩
    obtain ⟨w,e,_⟩ := (stable silent).back p (t,a) v m
    exact ⟨w,e⟩

end Yuta.Foundation
