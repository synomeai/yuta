import YutaLink.Component

/- CS1–8. Research only. Nothing here assigns operational semantics to an
   arbitrary Yuta term. In particular a structural witness is not a VM proof. -/
namespace ConstructionSpec
open ModuleBoundary YutaCore YutaUsage

-- CS1. A declared factorization retains the intermediate component choices.
-- It proves existence of a decomposition, not provenance of an artifact.
structure Via (I M O : Interface) where
  first : Component I M
  next : Component M O

def Via.link (v : Via I M O) := chain v.first v.next

theorem Via.fill (v : Via I M O) {t A : Term O.n} {p : Plan O.n}
    (h : Accepted O.ctx t A p) :
    Accepted I.ctx (sub v.link.term t) (sub v.link.term A) (p.replace v.link.plan) :=
  v.link.fill h

theorem Via.noDrop (v : Via I M O) (skip : Budget O.ctx (fun _ => 0)) :
    Budget I.ctx (fun _ => 0) := no_hidden_obligation v.link skip

-- Any component factors through its input. "Has an intermediate layer"
-- without constraints does not require a useful cache or a physical audit.
theorem trivialFactor (c : Component I O) : ∃ v : Via I I O, v.link = c :=
  ⟨⟨ident I,c⟩,left_id c⟩

abbrev Rel (W B : Type) := W → B → Prop
abbrev Sem (C W B : Type) := C → Rel W B
variable {C W B V X Y Z : Type}

-- CS2. Shape may depend on the same implementation as the behavioral law.
-- A world is a complete admitted scenario, not a reply chosen by synthesis.
structure Spec (C W B : Type) where
  shape : C → Prop
  law : C → Rel W B → Prop

def Total (r : Rel W B) := ∀ w, ∃ b, r w b
def Meets (d : Sem C W B) (s : Spec C W B) (c : C) :=
  s.shape c ∧ Total (d c) ∧ s.law c (d c)
abbrev Real (d : Sem C W B) (s : Spec C W B) := {c : C // Meets d s c}

def localSpec (P : C → Prop) (Q : C → W → B → Prop) : Spec C W B :=
  ⟨P,fun c r => ∀ w b, r w b → Q c w b⟩

theorem viaReal (v : Via I M O) (d : Sem (Component I O) W B)
    (q : Component I O → Rel W B → Prop) (t : Total (d v.link))
    (h : q v.link (d v.link)) :
    Meets d ⟨fun c => ∃ u : Via I M O, u.link = c,q⟩ v.link :=
  ⟨⟨v,rfl⟩,t,h⟩

-- No independently chosen implementation/evidence witnesses.
example : (∃ c : Bool, c = true) ∧ (∃ c : Bool, c = false) ∧
    ¬ ∃ c : Bool, c = true ∧ c = false := by decide
example : ¬ Meets (fun (_ : Unit) (_ : Unit) (_ : Bool) => False)
    (localSpec (fun _ => True) (fun _ _ _ => True)) () := by
  rintro ⟨_,t,_⟩
  exact (t ()).choose_spec

-- CS3. The same world and the same intermediate value are threaded.
abbrev Step (W X Y : Type) := W → X → Y → Prop
def pipe (p : Step W X Y) (q : Step W Y Z) : Step W X Z :=
  fun w x z => ∃ y, p w x y ∧ q w y z
def SubStep (p q : Step W X Y) := ∀ w x y, p w x y → q w x y

theorem pipeAssoc {T : Type} (f : Step W X Y) (g : Step W Y Z) (h : Step W Z T) :
    pipe (pipe f g) h = pipe f (pipe g h) := by
  funext w x t; apply propext; constructor
  · rintro ⟨z,⟨y,a,b⟩,c⟩; exact ⟨y,a,z,b,c⟩
  · rintro ⟨y,a,z,b,c⟩; exact ⟨z,⟨y,a,b⟩,c⟩

def Runs (p : Step W X Y) := ∀ w x, ∃ y, p w x y
theorem runsPipe {p : Step W X Y} {q : Step W Y Z} (a : Runs p) (b : Runs q) :
    Runs (pipe p q) := by
  intro w x
  obtain ⟨y,h⟩ := a w x
  obtain ⟨z,k⟩ := b w y
  exact ⟨z,y,h,k⟩

def hideWorld (p : Step W X Y) (x : X) (y : Y) := ∃ w, p w x y
def source : Step Bool Unit Bool := fun w _ y => w = y
def sameBit : Step Bool Bool Bool := fun w y z => z = (w == y)
def otherBit : Step Bool Bool Bool := fun w y z => z = (w != y)

-- Even the full marginal relations coincide, but plugging into the same
-- source in a shared world distinguishes the two consumers.
theorem lostCorrelation :
    hideWorld sameBit = hideWorld otherBit ∧
    hideWorld (pipe source sameBit) () true ∧
    ¬ hideWorld (pipe source otherBit) () true := by
  refine ⟨?_,⟨true,true,rfl,rfl⟩,?_⟩
  · funext x y; apply propext
    cases x <;> cases y <;> simp [hideWorld,sameBit,otherBit]
  · rintro ⟨w,y,e,h⟩
    change w = y at e
    simp [otherBit,e] at h

-- CS4: a public structural view denotes all compatible implementations.
def envelope (d : Sem C W B) (view : C → V) (v : V) : Rel W B :=
  fun w b => ∃ c, view c = v ∧ d c w b

theorem leastEnvelope (d : Sem C W B) (view : C → V) (a : Sem V W B) :
    (∀ c w b, d c w b → a (view c) w b) ↔
    ∀ v w b, envelope d view v w b → a v w b := by
  constructor
  · rintro h _ w b ⟨c,rfl,e⟩; exact h c w b e
  · exact fun h c w b e => h _ _ _ ⟨c,rfl,e⟩

theorem exactView (d : Sem C W B) (view : C → V) :
    (∀ c, envelope d view (view c) = d c) ↔
    ∀ c c', view c = view c' → d c = d c' := by
  constructor
  · intro h c c' e; rw [← h c,← h c',e]
  · intro h c
    funext w b; apply propext; constructor
    · rintro ⟨k,e,q⟩; rw [← h k c e]; exact q
    · exact fun e => ⟨c,rfl,e⟩

-- CS5: inverse image is universal over outcomes. Restrict the left
-- domain to productive candidates before making an adjunction claim.
def post (d : Sem C W B) (pool : C → Prop) : Rel W B :=
  fun w b => ∃ c, pool c ∧ d c w b
def pre (d : Sem C W B) (goal : Rel W B) (c : C) := ∀ w b, d c w b → goal w b

theorem adjoint (d : Sem C W B) (pool : C → Prop) (goal : Rel W B) :
    (∀ w b, post d pool w b → goal w b) ↔ ∀ c, pool c → pre d goal c := by
  constructor
  · exact fun h c e w b r => h w b ⟨c,e,r⟩
  · rintro h w b ⟨c,e,r⟩; exact h c e w b r

-- Exactly which structural requirements can be recovered from a
-- universal pointwise law, with a fixed candidate universe?
theorem recover (d : Sem C W B) (P : C → Prop) :
    (∃ goal, ∀ c, P c ↔ pre d goal c) ↔
    ∀ c, pre d (post d P) c → P c := by
  constructor
  · rintro ⟨goal,h⟩ c sub
    apply (h c).mpr
    intro w b e
    obtain ⟨k,pk,r⟩ := sub w b e
    exact (h k).mp pk w b r
  · intro h
    exact ⟨post d P, fun c => ⟨fun pc w b e => ⟨c,pc,e⟩, h c⟩⟩

theorem productive (d : Sem C W B) (pool : C → Prop) (goal : Rel W B)
    (ok : ∀ c, pool c → Total (d c)) :
    (∀ w b, post d pool w b → goal w b) ↔
    ∀ c, pool c → Meets d (localSpec pool (fun _ => goal)) c := by
  rw [adjoint]
  exact ⟨fun h c e => ⟨e,ok c e,h c e⟩,fun h c e => (h c e).2.2⟩

-- A different witness in each world cannot be shipped as a fixed bit.
example : (∀ w : Bool, ∃ c : Bool, c = w) ∧
    ¬ (∃ c : Bool, ∀ w : Bool, c = w) := by decide

-- CS6: preserving all public structural predicates and universal
-- observation laws is equivalent to keeping the visible shape plus
-- refining the observable relation. W can include allowed client contexts.
def publicSpec (view : C → V) (p : V → Prop) (q : V → Rel W B) : Spec C W B :=
  localSpec (p ∘ view) (q ∘ view)

def Exchange (d : Sem C W B) (view : C → V) (new old : C) :=
  view new = view old ∧ Total (d new) ∧ pre d (d old) new

theorem publicIff (d : Sem C W B) (view : C → V) (new old : C) (ok : Total (d old)) :
    Exchange d view new old ↔
    ∀ p q, Meets d (publicSpec view p q) old → Meets d (publicSpec view p q) new := by
  constructor
  · rintro ⟨e,t,k⟩ p q ⟨s,_,h⟩
    change p (view old) at s
    refine ⟨show p (view new) by rwa [e],t,?_⟩
    intro w b r
    change q (view new) w b
    rw [e]; exact h _ _ (k _ _ r)
  · intro h
    exact h (fun v => v = view old) (fun _ => d old) ⟨rfl,ok,fun _ _ e => e⟩

theorem forgetView {d : Sem C W B} {fine : C → V} {new old : C} (hide : V → X)
    (e : Exchange d fine new old) : Exchange d (hide ∘ fine) new old :=
  ⟨congrArg hide e.1,e.2⟩

-- CS7: replacement composes in time and across a pipeline.
theorem trans {d : Sem C W B} {v : C → V} {x y z : C}
    (p : Exchange d v x y) (q : Exchange d v y z) : Exchange d v x z :=
  ⟨p.1.trans q.1,p.2.1,fun w b e => q.2.2 w b (p.2.2 w b e)⟩

theorem horizontal {f f' : Step W X Y} {g g' : Step W Y Z}
    (p : SubStep f' f) (q : SubStep g' g) : SubStep (pipe f' g') (pipe f g) := by
  rintro w x z ⟨y,a,b⟩; exact ⟨y,p _ _ _ a,q _ _ _ b⟩

-- Connecting CS3/6/7 with the real checked open terms. Observe only after
-- an allowed closing context. There is no assumed VM fusion theorem.
def observe (read : Component I P → Rel W B) (f : Component I O) :
    Rel (Component O P × W) B := fun kw => read (chain f kw.1) kw.2

theorem observationChain (read : Component I R → Rel W B)
    (f : Component I O) (g : Component O P) (k : Component P R) (w : W) :
    observe read (chain f g) (k,w) = observe read f (chain g k,w) := by
  simp only [observe,associative]

-- Stronger contextual fact when the semantics supplies an observation
-- for every suffix, and the visible shape respects extension by g.
theorem underClient (read : Component I R → Rel W B) (g : Component O P)
    (v : Component I O → V) (u : Component I P → X)
    (shape : ∀ a b, v a = v b → u (chain a g) = u (chain b g))
    {a b : Component I O} (h : Exchange (observe read) v a b) :
    Exchange (observe read) u (chain a g) (chain b g) := by
  refine ⟨shape a b h.1,?_,?_⟩
  · rintro ⟨k,w⟩
    rw [observationChain]; exact h.2.1 _
  · rintro ⟨k,w⟩ y e
    rw [observationChain] at e ⊢
    exact h.2.2 _ _ e

-- Scope of publicIff: existential guarantees are not downward closed.
def coin : Sem Bool Unit Bool := fun fixed _ v => fixed = false ∨ v = true
example : Exchange coin (fun _ => ()) true false ∧
    coin false () false ∧ ¬ coin true () false := by
  exact ⟨⟨rfl,fun _ => ⟨true,.inr rfl⟩,fun _ _ _ => .inl rfl⟩,.inl rfl,by simp [coin]⟩

-- CS8: the forward description of a pool is the strongest common
-- pointwise law; it can lose which one implementation served all worlds.
def constBit : Sem Bool Bool Bool := fun c _ b => b = c
example : pre (fun (_ : Unit) (w b : Bool) => b = w)
    (post constBit (fun _ => True)) () ∧
    ¬ ∃ c, ∀ w, constBit c w w := by
  refine ⟨fun w b _ => ⟨b,trivial,rfl⟩,?_⟩
  rintro ⟨c,p⟩
  exact Bool.false_ne_true ((p false).trans (p true).symm)

def synth (d : Sem C W B) (s : Spec C W B) [dec : DecidablePred (Meets d s)]
    (pool : List C) : List (Real d s) :=
  pool.filterMap fun c => if h : Meets d s c then some ⟨c,h⟩ else none

theorem synthIff (d : Sem C W B) (s : Spec C W B) [DecidablePred (Meets d s)]
    (pool : List C) (c : C) :
    (∃ v ∈ synth d s pool, v.val = c) ↔ c ∈ pool ∧ Meets d s c := by
  constructor
  · rintro ⟨v,m,rfl⟩
    obtain ⟨k,p,e⟩ := List.mem_filterMap.mp m
    split at e
    · cases e; exact ⟨p,by assumption⟩
    · contradiction
  · rintro ⟨p,h⟩
    exact ⟨⟨c,h⟩,List.mem_filterMap.mpr ⟨c,p,by simp [h]⟩,rfl⟩

namespace Example
inductive Choice | direct | cached | stale | absent deriving DecidableEq, Repr
open Choice
def eval : Sem Choice Bool Bool
  | direct | cached => fun w b => b = w
  | stale => fun _ b => b = false
  | absent => fun _ _ => False
def want (p : Choice → Prop) := localSpec p (fun _ (w b : Bool) => b = w)
def pool := [direct,cached,stale,absent]

def candidates (p : Choice → Prop) [DecidablePred p] : List Choice :=
  letI : DecidablePred (Meets eval (want p)) := fun c => by
    change Decidable (p c ∧ (∀ w, ∃ b, eval c w b) ∧ ∀ w b, eval c w b → b = w)
    cases c <;> simp only [eval] <;> infer_instance
  (synth eval (want p) pool).map Subtype.val

#guard candidates (fun _ => True) == [direct,cached]
#guard candidates (· = cached) == [cached]
#guard candidates (· = stale) == []
#guard candidates (· = absent) == []
end Example
end ConstructionSpec
