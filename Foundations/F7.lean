import Foundations.F6

namespace Yuta.F7

-- The observation type may include abstract data, rights and public history.
-- Only selected stable ports are pinned; physical implementation IDs can change.
structure Machine (C O V : Type) where
  State : Type
  view : State → V
  port : Nat → Nat
  step : State → C → O × State

variable {C O V : Type} {a b c : Machine C O V}

structure Sim (a b : Machine C O V) where
  move : a.State → b.State
  related : a.State → b.State → Prop
  start : ∀ s, related s (move s)
  pins : b.port = a.port
  view : ∀ s t, related s t → a.view s = b.view t
  step : ∀ s t, related s t → ∀ x,
    (a.step s x).1 = (b.step t x).1 ∧ related (a.step s x).2 (b.step t x).2

def Sim.chain (f : Sim a b) (g : Sim b c) : Sim a c where
  move := g.move ∘ f.move
  related s u := ∃ t, f.related s t ∧ g.related t u
  start s := ⟨_,f.start s,g.start _⟩
  pins := g.pins.trans f.pins
  view := by
    rintro s u ⟨t,h,k⟩
    exact (f.view s t h).trans (g.view t u k)
  step := by
    rintro s u ⟨t,h,k⟩ x
    obtain ⟨e,i⟩ := f.step s t h x
    obtain ⟨d,j⟩ := g.step t u k x
    exact ⟨e.trans d,_,i,j⟩

def trace (a : Machine C O V) (s : a.State) : List C → List (O × V)
  | [] => []
  | x::xs => let (o,t) := a.step s x
             (o,a.view t) :: trace a t xs

theorem history (f : Sim a b) (xs : List C) (s t) (h : f.related s t) :
    trace a s xs = trace b t xs := by
  induction xs generalizing s t with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨e,k⟩ := f.step s t h x
    simp only [trace,e,f.view _ _ k,ih _ _ k]

theorem shared (f : Sim a b) (i j : Nat) :
    b.port i = b.port j ↔ a.port i = a.port j := by rw [f.pins]

-- The input index can itself be Real(E). A correspondence constrains
-- which outputs may replace THIS input, not just target validity.
universe u
variable {X Y Z : Type u} {A : X → Machine C O V} {B : Y → Machine C O V}
    {D : Z → Machine C O V} {R : X → Y → Prop} {S : Y → Z → Prop}

structure Assignment (A : X → Machine C O V) (B : Y → Machine C O V)
    (R : X → Y → Prop) where
  impl : X → Y
  corresponds : ∀ x, R x (impl x)
  proof : ∀ x, Sim (A x) (B (impl x))

def Assignment.seq (f : Assignment A B R) (g : Assignment B D S) :
    Assignment A D (fun x z => ∃ y, R x y ∧ S y z) :=
  ⟨g.impl ∘ f.impl, fun x => ⟨_,f.corresponds x,g.corresponds _⟩,
   fun x => (f.proof x).chain (g.proof _)⟩

abbrev Env (A : X → Machine C O V) := Σ x, (A x).State

def assign (f : Assignment A B R) (e : Env A) : Env B :=
  ⟨f.impl e.1,(f.proof e.1).move e.2⟩

def subst (f : Assignment A B R) (P : Env B → Prop) : Env A → Prop :=
  P ∘ assign f

theorem substSeq (f : Assignment A B R) (g : Assignment B D S) (P : Env D → Prop) :
    subst (f.seq g) P = subst f (subst g P) := rfl

theorem preserve (f : Assignment A B R) (xs : List C) (e : Env A) :
    trace (A e.1) e.2 xs = trace (B (assign f e).1) (assign f e).2 xs :=
  history (f.proof _) xs _ _ ((f.proof _).start _)

-- A concrete instantiation with both a live ticket and append-only history.
namespace Example
open K10.Storage K10.Retry
structure Public where
  saved : Records
  held : Bool
  log : List Bool
  deriving DecidableEq

def machine (d : Device) (pin : Nat) : Machine (Request × Bool) (Option Bool) Public where
  State := d.State × Bool × List Bool
  view s := ⟨d.read s.1,s.2.1,s.2.2⟩
  port _ := pin
  step s cmd :=
    if s.2.1 then (some cmd.2,d.step s.1 cmd.1 cmd.2,!cmd.2,s.2.2 ++ [cmd.2])
    else (none,s)

def convert (a b : K10.Storage.Verified) (t : Transfer a.device b.device) (pin : Nat) :
    Sim (machine a.device pin) (machine b.device pin) where
  move s := (t.move s.1,s.2)
  related s u := a.device.read s.1 = b.device.read u.1 ∧ s.2 = u.2
  start s := ⟨(t.preserves _).symm,rfl⟩
  pins := rfl
  view := by
    rintro s u ⟨e,h⟩
    simp [machine,e,h]
  step := by
    rintro ⟨s,held,log⟩ ⟨u,held',log'⟩ ⟨e,h⟩ ⟨x,r⟩
    change (held,log) = (held',log') at h
    cases h
    change a.device.read s = b.device.read u at e
    cases held <;> cases r <;>
      simp [machine,a.law.append,b.law.append,a.law.refused,b.law.refused,e]

def roundTrip :=
  (convert forward reverse (copy forward reverse) 7).chain
    (convert reverse forward (copy reverse forward) 7)

example (xs : List (Request × Bool)) (s : (machine forward.device 7).State) :
    trace (machine forward.device 7) s xs =
    trace (machine forward.device 7) (roundTrip.move s) xs :=
  history roundTrip xs s _ (roundTrip.start s)
end Example
end Yuta.F7

namespace Yuta.F7.Limits
open K10.Storage

-- Boolean packages with a trivial input law are enough for a counterexample.
abbrev Package := F6.Real (fun _ : Bool => Unit)
def constant (_ : Package) : Package := ⟨false,()⟩
def flag (x : Bool) : Machine Unit Bool Unit :=
  ⟨Unit,fun _ => (),fun _ => 0,fun s _ => (x,s)⟩
theorem ignores : ¬Nonempty (Sim (flag true) (flag (constant ⟨true,()⟩).1)) := by
  rintro ⟨f⟩
  have bad := (f.step () _ (f.start ()) ()).1
  contradiction

-- With a weaker observation the constant implementation passes.
def opaqueFlag (_ : Package) := flag false
def weak : Assignment opaqueFlag opaqueFlag (fun _ _ => True) :=
  ⟨constant,fun _ => trivial,fun _ =>
    ⟨id,Eq,fun _ => rfl,rfl,fun _ _ _ => rfl,fun _ _ e _ => ⟨rfl,e⟩⟩⟩

theorem unrelated : ¬ ∀ p : Package, p.1 = (weak.impl p).1 := by
  intro h
  have bad := h ⟨true,()⟩
  contradiction

-- Pinning is stronger than observable equality alone.
theorem repinned : ¬Nonempty (Sim (Example.machine Forward.device 7)
    (Example.machine Forward.device 8)) := by
  rintro ⟨s⟩
  have bad := congrFun s.pins 0
  contradiction

-- Two unrelated intermediates cannot be composed merely because both
-- endpoints admit witnesses of some relation.
theorem differentMiddle :
    (∃ i : Bool, i = true) ∧ (∃ i : Bool, i = false) ∧
    ¬ ∃ i : Bool, i = true ∧ i = false := by decide

-- If ownership is omitted from the view, even retiring a live ticket
-- may be unobservable in the current interface.
def ticket (visible : Bool) : Machine Unit Unit Bool :=
  ⟨Bool,fun s => visible && s,fun _ => 0,fun s _ => ((),s)⟩
def forget : Sim (ticket false) (ticket false) :=
  ⟨fun _ => false,fun _ _ => True,fun _ => trivial,rfl,
   fun _ _ _ => rfl,fun _ _ _ _ => ⟨rfl,trivial⟩⟩
example : forget.move true = false := rfl
theorem cannotForget (s : Sim (ticket true) (ticket true)) :
    s.move true = true := (s.view _ _ (s.start true)).symm
end Yuta.F7.Limits

namespace Yuta.F7
open F5 K7 Mixed
-- Tie the simulation to the selected artifacts, not to an unrelated example.
-- A denotation must be provided by the language/host integration.
variable {C O V : Type} {k : Nat}
abbrev Meaning (k : Nat) (C O V : Type) := ∀ {n : Nat}, Node k n → Machine C O V

structure Certified (sem : Meaning k C O V) (a : Node k n) (b : Node k m) where
  path : F5.Path a b
  simulation : Sim (sem a) (sem b)

variable {sem : Meaning k C O V} {a : Node k n} {b : Node k m} {c : Node k l}

def Certified.seq (f : Certified sem a b) (g : Certified sem b c) : Certified sem a c :=
  ⟨.join f.path g.path,f.simulation.chain g.simulation⟩

theorem together (f : Certified sem a b) {T : Term n} (ht : Has a.ctx a.term T)
    (ok : OK (modes a.ctx) a.cost) (em : (emit (layout a.ctx) a.plan).isSome)
    (s : (sem a).State) (xs : List C) :
    checkWith exactView b.ctx b.term = some (sub (flatten f.path).σ T,b.plan) ∧
    (emit (layout b.ctx) b.plan).isSome ∧ b.origin = a.origin ∧
    trace (sem a) s xs = trace (sem b) (f.simulation.move s) xs := by
  refine ⟨?_,(flatten f.path).runnable em,(flatten f.path).shared,
    history f.simulation xs _ _ (f.simulation.start s)⟩
  rw [checked f.path ht ok,(flatten f.path).projected]
end Yuta.F7

namespace Yuta.F7.Example
open K10.Storage
abbrev Installed := Nat × Verified
def service (x : Installed) := machine x.2.device x.1
def sameOwner (x y : Installed) := x.1 = y.1

def replaceBy (dst : Verified) : Assignment service service sameOwner where
  impl x := (x.1,dst)
  corresponds _ := rfl
  proof x := convert x.2 dst (copy x.2 dst) x.1

-- The schema can be constant while the state and pinned identity cannot.
example (x : Env service) (P : Env service → Prop) :
    subst ((replaceBy reverse).seq (replaceBy forward)) P x =
      subst (replaceBy reverse) (subst (replaceBy forward) P) x := rfl
end Yuta.F7.Example

namespace Yuta.F7.Execution
open K7 F5 F5.Example
abbrev Slots := Value × Value

def evaluate (node : Node 1 n) (s : Slots) : Option Slots := do
  let code ← emit (layout node.ctx) node.plan
  let .pair (some x) (some y) ← K7.run 8 [s.1,s.2] code
    | none
  return (x,y)

def actual : Meaning 1 Unit (Option Slots) Unit := fun node =>
  ⟨Slots,fun _ => (),fun _ => node.origin 0,fun s _ => (evaluate node s,s)⟩

-- Reordering the concrete runtime environment discharges the semantic
-- obligation of the syntactic slot permutation. The view hides slot numbers.
def rearrange (i j : Fin 2) :
    Certified actual (pair i j) (pair (switch i) (switch j)) where
  path := .edge (swap i j)
  simulation := {
    move := Prod.swap
    related := fun s t => Prod.swap s = t
    start := fun _ => rfl
    pins := rfl
    view := fun _ _ _ => rfl
    step := by
      rintro s _ rfl _
      refine ⟨?_,rfl⟩
      revert i j
      simp [Fin.forall_fin_succ]
      repeat' first | constructor | rfl
      all_goals intro; rfl
  }

def back : Certified actual (pair 0 1) (pair 0 1) :=
  (rearrange 0 1).seq (rearrange 1 0)

theorem roundTripRun (s : Slots) (xs : List Unit) :
    trace (actual (pair 0 1)) s xs =
    trace (actual (pair 0 1)) (back.simulation.move s) xs :=
  (together back (T := ty) (sound rfl) (by unfold Mixed.OK; decide) rfl s xs).2.2.2

def first : Value := .closure (.var 0) []
def second : Value := .closure (.var 0) [.atom 1]

theorem noStaticMove : ¬∃ f : Sim (actual (pair 0 1)) (actual (pair 1 0)),
    f.move (first,second) = (first,second) := by
  rintro ⟨f,h⟩
  have rel := f.start (first,second)
  rw [h] at rel
  have e := (f.step _ _ rel ()).1
  change some (first,second) = (some (second,first) : Option Slots) at e
  simp [first,second] at e
end Yuta.F7.Execution

namespace Yuta.F7
variable {C O V : Type} {a b : Machine C O V}

-- For deterministic total steps, observation includes every reply and
-- successor view. The empty trace alone does not expose the initial view.
def SameFuture (a b : Machine C O V) (s : a.State) (t : b.State) :=
  a.view s = b.view t ∧ ∀ xs, trace a s xs = trace b t xs

theorem localIff (move : a.State → b.State) :
    (∃ f : Sim a b, f.move = move) ↔
    b.port = a.port ∧ ∀ s, SameFuture a b s (move s) := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f.pins,fun s => ⟨f.view _ _ (f.start s),fun xs => history f xs _ _ (f.start s)⟩⟩
  · rintro ⟨pins,same⟩
    refine ⟨⟨move,SameFuture a b,same,pins,fun _ _ h => h.1,?_⟩,rfl⟩
    intro s t h x
    have head := (List.cons.inj (h.2 [x])).1
    exact ⟨congrArg Prod.fst head,congrArg Prod.snd head,
      fun xs => (List.cons.inj (h.2 (x::xs))).2⟩

-- A trace-only criterion without the initial view is vacuous for no commands.
def idle : Machine Empty Unit Bool :=
  ⟨Bool,id,fun _ => 0,fun _ x => nomatch x⟩

theorem initialMatters :
    (∀ s : idle.State, ∀ xs, trace idle s xs = trace idle false xs) ∧
    ¬ ∃ f : Sim idle idle, f.move = (fun _ => false) := by
  constructor
  · intro s xs; cases xs with
    | nil => rfl
    | cons x _ => cases x
  · rintro ⟨f,h⟩
    have bad := f.view _ _ (f.start true)
    rw [h] at bad
    contradiction
end Yuta.F7
