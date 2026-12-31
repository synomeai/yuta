import research.Closure.Agreement
import Yuta.Kernel.PlacementPreservation
namespace Yuta.Closure.Cut
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Grant D Rig)

/-- A local argument is a generator; the tail transports the free demand.
A linear extension with these two boundary conditions has no freedom. -/
structure Extends (v : Uses) (F : D → Uses → Uses) : Prop where
  localUnit : F 1 Yuta.Metatheory.zero = v
  outer : ∀ u, F 0 u = u
  add : ∀ a b u w, F (a+b) (plus u w) = plus (F a u) (F b w)
  scale : ∀ b a u, F (b*a) (times b u) = times b (F a u)

/-- Substitution on usage vectors, with the local demand exposed. -/
def chargeArg (v : Uses) (a : D) (u : Uses) := plus (times a v) u

theorem extension (v : Uses) : Extends v (chargeArg v) where
  localUnit := Usage.replaceFirst v
  outer := Usage.replaceInsert v
  add a b u w := (Usage.replaceLinear v).add (push a u) (push b w)
  scale b a u := (Usage.replaceLinear v).scale b (push a u)

theorem forced {v F} (e : Extends v F) : F = chargeArg v := by
  funext a u
  have z : times a Yuta.Metatheory.zero = Yuta.Metatheory.zero := by
    funext i; change a * 0 = (0 : D); rw [Rig.mc,Rig.zm]
  have h := e.scale a 1 Yuta.Metatheory.zero
  rw [Rig.mc a,Rig.om,z,e.localUnit] at h
  have g := e.add a 0 Yuta.Metatheory.zero u
  rw [Rig.ac a,Rig.za,zeroPlus,h,e.outer] at g
  exact g

variable {d : Fams} {s : Scope} {a x t A : Expr} {b : Grant}
  {k : YutaUsage.Calls} {bill : Uses}

def putArg (s : Scope) (b : Grant) (x : Expr) := s.put b (s.at_ x)
def call (k : YutaUsage.Calls) (b : Grant) (a t x : Expr) :=
  Expr.app (.lam k b a t) x

/-- The very same substitution supplies the typed result and the reduct. -/
theorem enters (s : Scope) (k : YutaUsage.Calls) (b : Grant) (a t x : Expr) :
    let body := (putArg s b x).at_ t
    s.at_ (call k b a t x) = body ∧
    Holds (.step (call k b (s.at_ a) (place (up s.sub) t) (s.at_ x)) body) := by
  refine ⟨atRedex,?_⟩
  have plugEq : Yuta.Term.subst [s.at_ x] (place (up s.sub) t) = (putArg s b x).at_ t := by
    rw [← runPlug,runPlace,plugUp]; rfl
  change Holds (.step _ ((putArg s b x).at_ t))
  rw [← plugEq]
  exact build (.step_fire .fn)

/-- By `forced`, every admissible extension charges exactly `chargeArg`. -/
def Requirements (d : Fams) (s : Scope) (b : Grant) (a t x A : Expr) (bill : Uses) :=
  Yuta.Typing.Types d.sig s.ctx ((putArg s b x).at_ t) (s.at_ A) ∧
  Asks d.sig s.ctx ⟨b,s.at_ a⟩ ∧ Yuta.Typing.TypeOf d.sig s.ctx (s.at_ a) ∧
  Yuta.Typing.Types d.sig s.ctx (s.at_ x) (s.at_ a) ∧ Gives d.sig s.ctx b (s.at_ x) ∧
  (∃ w, Admit d s false a w) ∧
  (∃ v u, Admit d s b.consumes x v ∧ Admit d (putArg s b x) true t u ∧
    YutaUsage.Fits b (u 0) ∧ chargeArg v b.weight (tail u) = bill) ∧
  Yuta.Typing.Budget s.frame bill

theorem visible :
    Holds (.ok d s (call k b a t x) A bill) ↔ Requirements d s b a t x A bill := by
  rw [acceptance]
  constructor
  · intro j
    cases j.admit with
    | useApp h => cases h
    | useRedex asks kind typed give ann arg bod fit =>
      exact ⟨atRedex ▸ j.typed,asks,⟨_,kind⟩,typed,give,⟨_,ann⟩,⟨_,_,arg,bod,fit rfl,rfl⟩,j.budget⟩
  · rintro ⟨ty,asks,kind,typed,give,⟨_,ann⟩,⟨v,u,arg,bod,fit,rfl⟩,budget⟩
    exact ⟨(enters s k b a t x).1.symm ▸ ty,.redex asks kind typed give ann arg bod (fun _ => fit),budget⟩
end Yuta.Closure.Cut
