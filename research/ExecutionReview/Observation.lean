import research.ExecutionReview.Interface
import research.ExecutionReview.Support
import Tests.Ready

namespace ExecutionReview.Observation
-- All legal source instances sharing an encoding must admit ONE implementation.
-- A source instance can itself include a context, world and logical environment.
variable {S R P O : Type}
abbrev Image (view : S → R) := {r : R // ∃ s, view s = r}
def Adequate (view : S → R) (ok : S → P → Prop) :=
  ∃ build : Image view → P, ∀ s, ok s (build ⟨view s,s,rfl⟩)

theorem uniform (view : S → R) (ok : S → P → Prop) :
    Adequate view ok ↔
      ∀ r : Image view, ∃ p, ∀ s, view s = r.val → ok s p := by
  constructor
  · rintro ⟨f,h⟩ r
    refine ⟨f r,fun s e => ?_⟩
    have eq : (⟨view s,s,rfl⟩ : Image view) = r := Subtype.ext e
    rw [← eq]; exact h s
  · intro h
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
    exact ⟨f,fun s => hf _ s rfl⟩

theorem exact (view : S → R) (obs : S → O) :
    Adequate view (fun s p => p = obs s) ↔
      ∀ a b, view a = view b → obs a = obs b := by
  rw [uniform]
  constructor
  · intro h a b he
    obtain ⟨p,hp⟩ := h ⟨view b,b,rfl⟩
    exact (hp a he).symm.trans (hp b rfl)
  · rintro h ⟨_,a,rfl⟩
    exact ⟨obs a,fun b e => h a b e.symm⟩

-- Pairs of obligations can always be satisfied but the whole fiber cannot.
def flexible (s p : Fin 3) := s ≠ p
theorem pairwise : ∀ a b, ∃ p, flexible a p ∧ flexible b p := by
  unfold flexible; decide
theorem incompatible : ¬ Adequate (fun _ : Fin 3 => ()) flexible := by
  rw [uniform]
  intro h
  obtain ⟨p,hp⟩ := h ⟨(),0,rfl⟩
  exact hp p rfl rfl

-- Same returned state can conceal a duplicated action.
inductive Event where | write | ack
def trace (twice : Bool) : List Event :=
  if twice then [.write,.write,.ack] else [.write,.ack]
theorem lostHistory : ¬ Adequate (fun _ : Bool => true) (fun s p => p = trace s) := by
  rw [exact]; intro h
  have := h true false rfl
  simp [trace] at this

namespace Strict
open YutaRun YutaRun.Meaning Tests.Ready
-- Exact side condition for dropping a demanded argument in this context.
def demand (arg : Code) := Code.app (.lam true (.slot 2)) arg
theorem mustProduce (arg : Code) :
    Runs externalInput (demand arg) x ↔ ∃ v, Runs externalInput arg v ∧ live v = true := by
  constructor
  · intro h
    cases h with
    | app f a l _ => cases f; exact ⟨_,a,l⟩
  · rintro ⟨v,r,l⟩
    exact .app .lam r l (.slot rfl rfl)
theorem changes :
    Runs externalInput (.slot 1) x ∧ ¬ Runs externalInput (demand op) x := by
  refine ⟨.slot rfl rfl,fun h => ?_⟩
  obtain ⟨v,hv,_⟩ := (mustProduce op).mp h
  exact stuck ⟨v,hv⟩
end Strict

namespace Source
open B53 B53.Examples
-- Both open bodies are under a reusable external function and a reusable input.
def client (strict : Bool) : Term 0 :=
  .lam .once many N (.lam .once many (.pi .many lin N N)
    (if strict then .app (.lam .once many N (.var 2)) (.app (.var 0) (.var 1)) else .var 1))
def test : E Unit := do
  let a ← checked [natK.decl] (client true)
  let b ← checked [natK.decl] (client false)
  same a.ty b.ty
  same (client true) (client false)
  let .lam (.lam (.app (.lam (.var 2)) (.app (.var 0) (.var 1)))) := a.code | throw "strict"
  let .lam (.lam (.var 1)) := b.code | throw "direct"
#eval test
#guard test.isOk
end Source
end ExecutionReview.Observation

namespace ExecutionReview.Context
-- Fix one typed interface. C ranges over compatible experiments, including
-- a target environment, client, observation and entry when appropriate.
variable {S C O : Type} (observe : C → S → O)

def profile (s : S) := fun c => observe c s

def Stable (wrap : S → S) := ∀ c, ∃ c', ∀ s, observe c (wrap s) = observe c' s

theorem congruent {wrap : S → S} (h : Stable observe wrap)
    {x y : S} (e : profile observe x = profile observe y) :
    profile observe (wrap x) = profile observe (wrap y) := by
  funext c
  obtain ⟨d,w⟩ := h c
  exact (w x).trans ((congrFun e d).trans (w y).symm)

theorem compose {f g : S → S} (hf : Stable observe f) (hg : Stable observe g) :
    Stable observe (f ∘ g) := by
  intro c
  obtain ⟨d,h⟩ := hf c
  obtain ⟨e,k⟩ := hg d
  exact ⟨e,fun x => (h (g x)).trans (k x)⟩

-- Looking at return data alone gives no congruence if a future component
-- can consult a second channel. All four states are ordinary finite data.
def first (_ : Unit) (s : Bool × Bool) := s.1
theorem missingContext : ¬ Stable first Prod.swap := by
  intro h
  have e := congruent first h (x := (false,true)) (y := (false,false)) rfl
  have bad : true = false := congrFun e ()
  contradiction
end ExecutionReview.Context
