import Yuta.Kernel_Information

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

/-- Symmetry alone suffices for the reverse simulation. -/
theorem Stable.of_forward {R : X → X → Prop}
    (symm : ∀ {x y}, R x y → R y x)
    (see : ∀ {x y}, R x y → s.view x = s.view y)
    (go : ∀ {x y}, R x y → Forward s R x y) : Stable s R := by
  refine ⟨see, go, ?_⟩
  intro x y h a z f
  obtain ⟨w,n,p⟩ := go (symm h) a z f
  exact ⟨w,n,symm p⟩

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
  refine ⟨Eq,Stable.of_forward s Eq.symm (fun e => congrArg _ e) ?_,rfl⟩
  rintro a b rfl i z h
  exact ⟨_,h,rfl⟩

theorem symmetric {x y : X} (e : Same s x y) : Same s y x :=
  ⟨fun a b => Same s b a,
    ⟨fun h => ((stable s).see h).symm,(stable s).back,(stable s).go⟩,e⟩

theorem transitive {x y z : X} (a : Same s x y) (b : Same s y z) : Same s x z := by
  refine ⟨fun l r => ∃ m, Same s l m ∧ Same s m r,Stable.of_forward s ?_ ?_ ?_,y,a,b⟩
  · rintro _ _ ⟨m,e,f⟩; exact ⟨m,symmetric s f,symmetric s e⟩
  · rintro _ _ ⟨_,e,f⟩; exact ((stable s).see e).trans ((stable s).see f)
  · rintro _ _ ⟨_,e,f⟩ i v h
    obtain ⟨w,k,p⟩ := (stable s).go e i v h
    obtain ⟨u,l,q⟩ := (stable s).go f i w k
    exact ⟨u,l,w,p,q⟩

def classes : Setoid X := ⟨Same s,reflexive s,symmetric s,transitive s⟩
abbrev Small := Quotient (classes s)
def save (x : X) : Small s := Quotient.mk _ x

theorem saved {x y : X} : save s x = save s y ↔ Same s x y :=
  Information.mk_iff (classes s)

def quotient (e : Setoid X) (h : Stable s e.r) : System (Quotient e) A O where
  view := Quotient.lift s.view (fun _ _ r => h.see r)
  step p a q := ∃ x y, Quotient.mk e x = p ∧ s.step x a y ∧ Quotient.mk e y = q

def reduced := quotient s (classes s) (stable s)

/-- The entire set of possible outcomes must be represented exactly. -/
structure Exact (code : X → C) (r : System C A O) : Prop where
  now : ∀ x, r.view (code x) = s.view x
  next : ∀ x a c, r.step (code x) a c ↔ ∃ y, s.step x a y ∧ code y = c

theorem quotient_exact (e : Setoid X) (h : Stable s e.r) :
    Exact s (Quotient.mk e) (quotient s e h) where
  now _ := rfl
  next x a c := by
    constructor
    · rintro ⟨u,v,k,f,l⟩
      obtain ⟨y,g,p⟩ := h.go (Quotient.exact k) a v f
      exact ⟨y,g,(Quotient.sound (s := e) p).symm.trans l⟩
    · rintro ⟨y,f,rfl⟩; exact ⟨x,y,rfl,f,rfl⟩

/-- Both fields are forced on every class, even for nondeterministic steps. -/
theorem quotient_unique {e : Setoid X} {r t : System (Quotient e) A O}
    (p : Exact s (Quotient.mk e) r) (q : Exact s (Quotient.mk e) t) : r = t := by
  have v : r.view = t.view := Information.unique fun x => (p.now x).trans (q.now x).symm
  have f : r.step = t.step := Information.unique fun x => funext fun a => funext fun c =>
    propext ((p.next x a c).trans (q.next x a c).symm)
  cases r; cases t; congr

theorem enough : Exact s (save s) (reduced s) :=
  quotient_exact s _ (stable s)

/-- Equal codes admit the same successor codes, even with branching. -/
theorem Exact.successors {code : X → C} {r : System C A O} (p : Exact s code r)
    {x y : X} (h : code x = code y) (a : A) (c : C) :
    (∃ z, s.step x a z ∧ code z = c) ↔ ∃ z, s.step y a z ∧ code z = c :=
  (p.next x a c).symm.trans ((Iff.of_eq (congrArg (fun u => r.step u a c) h)).trans (p.next y a c))

/-- Exact codes induce stable equivalences, including when steps branch. -/
theorem Exact.stable {code : X → C} {r : System C A O} (p : Exact s code r) :
    Stable s (Information.indist code).r := by
  apply Stable.of_forward s Eq.symm
  · intro x y h
    rw [← p.now, ← p.now, show code x = code y from h]
  · intro x y h a z f
    obtain ⟨w,g,q⟩ := (p.successors s h a (code z)).mp ⟨z,f,rfl⟩
    exact ⟨w,g,q.symm⟩

theorem quotient_iff (e : Setoid X) :
    (∃ r, Exact s (Quotient.mk e) r) ↔ Stable s e.r :=
  ⟨fun ⟨_,p⟩ => by
    have h := p.stable s
    rwa [← Information.indist_eq e (Quotient.mk e) (fun _ _ => (Information.mk_iff e).symm)] at h,
   fun h => ⟨_, quotient_exact s e h⟩⟩

theorem lower {code : X → C} {r : System C A O} (p : Exact s code r)
    {x y} (h : code x = code y) : save s x = save s y :=
  (saved s).mpr ⟨_,p.stable s,h⟩

/-- An observation computed from saved states is complete precisely when
its own equality relation is stable. No assumption on branching is needed. -/
theorem keeps_iff_stable (observe : X → C) (known : Information.Keeps (save s) observe) :
    Information.Keeps observe (save s) ↔ Stable s (Information.indist observe).r := by
  constructor
  · intro h
    have e := Information.indist_eq (classes s) observe (fun x y =>
      ⟨fun r => known x y ((saved s).mpr r),fun r => (saved s).mp (h x y r)⟩)
    rw [← e]
    exact stable s
  · exact fun h _ _ e => (saved s).mpr ⟨_,h,e⟩

theorem view_iff : Information.Keeps s.view (save s) ↔ Stable s (Information.indist s.view).r :=
  keeps_iff_stable s s.view (fun _ _ e => (stable s).see ((saved s).mp e))

/-- Exact encodings compose even when there are unreachable target codes. -/
theorem Exact.comp {code : X → C} {r : System C A O} {f : C → D} {t : System D A O}
    (p : Exact s code r) (q : Exact r f t) : Exact s (f ∘ code) t := by
  refine ⟨fun x => (q.now _).trans (p.now x),?_⟩
  intro x a c
  refine (q.next (code x) a c).trans ?_
  constructor
  · rintro ⟨v,h,k⟩
    obtain ⟨y,e,rfl⟩ := (p.next x a v).mp h
    exact ⟨y,e,k⟩
  · rintro ⟨y,e,rfl⟩
    exact ⟨_,(p.next x a _).mpr ⟨y,e,rfl⟩,rfl⟩

/-- Compressing the quotient a second time cannot merge any two states. -/
theorem irreducible {code : Small s → D} {r : System D A O}
    (p : Exact (reduced s) code r) : Function.Injective code := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  exact fun _ _ h => lower s ((enough s).comp s p) h

end Yuta.Foundation
