import research.PrinciplesClosureAgreement
import Yuta.Kernel.OneContext.Rules
namespace Yuta.Closure.Cut
open UK2 UK3 OneContext
open YutaUsage (Mode D Rig)

/-- A local argument is a generator; the tail transports the free demand.
A linear extension with these two boundary conditions has no freedom. -/
structure Extends (v : Uses) (F : D → Uses → Uses) : Prop where
  localUnit : F 1 UK3.zero = v
  outer : ∀ u, F 0 u = u
  add : ∀ a b u w, F (a+b) (plus u w) = plus (F a u) (F b w)
  scale : ∀ b a u, F (b*a) (times b u) = times b (F a u)

def chargeArg (v : Uses) (a : D) (u : Uses) := plus (times a v) u

theorem extension (v : Uses) : Extends v (chargeArg v) := by
  constructor
  · funext i; simp only [chargeArg,plus,times,UK3.zero,Rig.om]
    rw [Rig.ac,Rig.za]
  · intro u; funext i; simp only [chargeArg,plus,times,Rig.zm,Rig.za]
  · intro a b u w; funext i; simp only [chargeArg,plus,times]
    rw [Rig.mc (a+b),Rig.dist,Rig.mc (v i) a,Rig.mc (v i) b,
      Rig.aa,Rig.aa,← Rig.aa (b*v i),Rig.ac (b*v i) (u i),Rig.aa]
  · intro b a u; funext i; simp only [chargeArg,plus,times,Rig.dist,Rig.ma]

theorem forced {v F} (e : Extends v F) : F = chargeArg v := by
  funext a u
  have z : times a UK3.zero = UK3.zero := by
    funext i; change a * 0 = (0 : D); rw [Rig.mc,Rig.zm]
  have h := e.scale a 1 UK3.zero
  rw [Rig.mc a,Rig.om,z,e.localUnit] at h
  have g := e.add a 0 UK3.zero u
  have t : plus UK3.zero u = u := by funext i; exact Rig.za _
  rw [Rig.ac a,Rig.za,t,h,e.outer] at g
  exact g

variable {d : Fams} {s : Scope} {a x t A : Expr} {b : Mode}
  {k : YutaUsage.Calls} {bill : Uses}

def putArg (s : Scope) (b : Mode) (x : Expr) := s.put b (s.at_ x)
def call (k : YutaUsage.Calls) (b : Mode) (a t x : Expr) :=
  Expr.app (.lam k b a t) x

/-- The very same substitution supplies the typed result and the reduct. -/
theorem enters (s : Scope) (k : YutaUsage.Calls) (b : Mode) (a t x : Expr) :
    let body := (putArg s b x).at_ t
    s.at_ (call k b a t x) = body ∧
    Holds (.step (call k b (s.at_ a) (place (up s.sub) t) (s.at_ x)) body) := by
  refine ⟨atRedex,?_⟩
  have plugEq : UK2.subst [s.at_ x] (place (up s.sub) t) = (putArg s b x).at_ t := by
    rw [← runPlug,runPlace]
    unfold putArg Scope.at_ Scope.put
    congr 1
    funext i
    cases i with
    | zero => rw [Function.comp_apply,up,runVar]; rfl
    | succ i => rw [Function.comp_apply,up,runPlug]; exact Param.dropOne _ _
  change Holds (.step _ ((putArg s b x).at_ t))
  rw [← plugEq]
  exact build (.step_fire .fn)

def Requirements (d : Fams) (s : Scope) (b : Mode) (a t x A : Expr) (bill : Uses) :=
  Param.Types d.sig s.ctx ((putArg s b x).at_ t) (s.at_ A) ∧
  Asks d.sig s.ctx ⟨b,s.at_ a⟩ ∧ Param.TypeOf d.sig s.ctx (s.at_ a) ∧
  Param.Types d.sig s.ctx (s.at_ x) (s.at_ a) ∧ Gives d.sig s.ctx b (s.at_ x) ∧
  (∃ w, Admit d s false a w) ∧
  (∃ v u F, Admit d s b.consumes x v ∧ Admit d (putArg s b x) true t u ∧
    YutaUsage.Fits b (u 0) ∧ Extends v F ∧ F b.weight (tail u) = bill) ∧
  Param.Budget s.frame bill

theorem visible :
    Holds (.ok d s (call k b a t x) A bill) ↔ Requirements d s b a t x A bill := by
  rw [acceptance]
  constructor
  · intro j
    have ty := j.typed
    rw [(enters s k b a t x).1] at ty
    have u := j.admit
    unfold call at u
    cases u with
    | app h => cases h
    | redex asks kind typed give ann arg bod fit =>
      exact ⟨ty,asks,kind,typed,give,⟨_,ann⟩,⟨_,_,_,arg,bod,fit rfl,extension _,rfl⟩,j.budget⟩
  · rintro ⟨ty,asks,kind,typed,give,⟨_,ann⟩,⟨v,u,F,arg,bod,fit,ext,rfl⟩,budget⟩
    rw [forced ext] at budget ⊢
    refine ⟨?_,.redex asks kind typed give ann arg bod (fun _ => fit),budget⟩
    rw [(enters s k b a t x).1]
    exact ty
end Yuta.Closure.Cut
