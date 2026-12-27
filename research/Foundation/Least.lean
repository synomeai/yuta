/-! UK-H66. Coarsest exact representation for observations and labelled,
possibly nondeterministic steps. No finiteness or termination assumption. -/
namespace Yuta.Foundation
variable {X A O C D : Type}

structure System (X A O : Type) where
  view : X → O
  step : X → A → X → Prop

variable (s : System X A O)

def Forward (R : X → X → Prop) (x y : X) :=
  ∀ a z, s.step x a z → ∃ w, s.step y a w ∧ R z w

structure Stable (R : X → X → Prop) : Prop where
  see : ∀ {x y}, R x y → s.view x = s.view y
  go : ∀ {x y}, R x y → Forward s R x y
  back : ∀ {x y}, R x y → Forward s (fun v u => R u v) y x

def Same (x y : X) := ∃ R, Stable s R ∧ R x y

theorem stable : Stable s (Same s) where
  see := by rintro x y ⟨_,p,h⟩; exact p.see h
  go := by
    rintro x y ⟨R,p,h⟩ a z e
    obtain ⟨w,f,r⟩ := p.go h a z e
    exact ⟨w,f,R,p,r⟩
  back := by
    rintro x y ⟨R,p,h⟩ a z e
    obtain ⟨w,f,r⟩ := p.back h a z e
    exact ⟨w,f,R,p,r⟩

theorem reflexive (x : X) : Same s x x := by
  refine ⟨Eq,⟨fun e => congrArg _ e,?_,?_⟩,rfl⟩ <;>
    rintro a b rfl i z h <;> exact ⟨_,h,rfl⟩

theorem symmetric {x y : X} (e : Same s x y) : Same s y x :=
  ⟨fun a b => Same s b a,
    ⟨fun h => ((stable s).see h).symm,(stable s).back,(stable s).go⟩,e⟩

theorem transitive {x y z : X} (a : Same s x y) (b : Same s y z) : Same s x z := by
  refine ⟨fun l r => ∃ m, Same s l m ∧ Same s m r,⟨?_,?_,?_⟩,y,a,b⟩
  · rintro _ _ ⟨_,e,f⟩; exact ((stable s).see e).trans ((stable s).see f)
  · rintro _ _ ⟨_,e,f⟩ i v h
    obtain ⟨w,k,p⟩ := (stable s).go e i v h
    obtain ⟨u,l,q⟩ := (stable s).go f i w k
    exact ⟨u,l,w,p,q⟩
  · rintro _ _ ⟨_,e,f⟩ i v h
    obtain ⟨w,k,p⟩ := (stable s).back f i v h
    obtain ⟨u,l,q⟩ := (stable s).back e i w k
    exact ⟨u,l,w,q,p⟩

def classes : Setoid X := ⟨Same s,reflexive s,symmetric s,transitive s⟩
abbrev Small := Quotient (classes s)
def save (x : X) : Small s := Quotient.mk _ x

theorem saved {x y : X} : save s x = save s y ↔ Same s x y :=
  ⟨Quotient.exact,Quotient.sound (s := classes s)⟩

def reduced : System (Small s) A O where
  view := Quotient.lift s.view (fun _ _ h => (stable s).see h)
  step p a q := ∃ x y, save s x = p ∧ s.step x a y ∧ save s y = q

/-- The entire set of possible outcomes must be represented exactly. -/
structure Exact (code : X → C) (r : System C A O) : Prop where
  now : ∀ x, r.view (code x) = s.view x
  next : ∀ x a c, r.step (code x) a c ↔ ∃ y, s.step x a y ∧ code y = c

theorem enough : Exact s (save s) (reduced s) where
  now _ := rfl
  next x a c := by
    constructor
    · rintro ⟨u,v,h,e,k⟩
      obtain ⟨y,f,p⟩ := (stable s).go ((saved s).mp h) a v e
      exact ⟨y,f,((saved s).mpr p).symm.trans k⟩
    · rintro ⟨y,f,rfl⟩; exact ⟨x,y,rfl,f,rfl⟩

theorem lower {code : X → C} {r : System C A O} (p : Exact s code r)
    {x y} (h : code x = code y) : save s x = save s y := by
  have move : ∀ {u v}, code u = code v → Forward s (fun a b => code a = code b) u v := by
    intro u v k a z e
    have n := (p.next u a (code z)).mpr ⟨z,e,rfl⟩
    rw [k] at n
    obtain ⟨w,f,q⟩ := (p.next v a _).mp n
    exact ⟨w,f,q.symm⟩
  apply (saved s).mpr
  refine ⟨fun u v => code u = code v,⟨?_,move,?_⟩,h⟩
  · intro u v e; rw [← p.now,← p.now,e]
  · intro u v e a z f
    obtain ⟨w,n,q⟩ := move e.symm a z f
    exact ⟨w,n,q.symm⟩

/-- Compressing the quotient a second time cannot merge any two states. -/
theorem irreducible {code : Small s → D} {r : System D A O}
    (p : Exact (reduced s) code r) : Function.Injective code := by
  have q : Exact s (code ∘ save s) r := by
    refine ⟨fun x => p.now _,?_⟩
    intro x a c
    rw [Function.comp_apply,p.next]
    constructor
    · rintro ⟨v,f,k⟩
      obtain ⟨y,e,rfl⟩ := ((enough s).next x a v).mp f
      exact ⟨y,e,k⟩
    · rintro ⟨y,e,rfl⟩
      exact ⟨_,((enough s).next x a _).mpr ⟨y,e,rfl⟩,rfl⟩
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  exact fun _ _ h => lower s q h

end Yuta.Foundation
