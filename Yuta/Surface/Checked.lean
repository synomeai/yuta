import Yuta.Surface.Calls
import Yuta.Kernel.Principal

/-! The reader keeps the source signature for interpretation and the
current case's declarations for typing. -/
namespace Surface.Reread
open Yuta.Term Yuta.Metatheory
open _root_.Yuta.Typing (Sig Types)
open _root_.Yuta.Typing.Ordered (asSig)

variable {s : Sig} {L : String → Prop} {v : View} {c : Case}
variable {t a : Expr}

theorem Is.sub {Q t a} (h : Is s Q L t a) {k m x b} (cl : Closes Q) (f : Is s Q L k (.pi m x a b)) : Is s Q L (.app k t) (Yuta.Term.subst [t] b) :=
  ⟨⟨f.live,h.live⟩,liveSub (seen := [t]) f.type.2 ⟨h.live,trivial⟩,fun θ q => by
    rw [SigMap.actSub (cl θ q),SigMap.act]
    have := f.mean θ q
    rw [SigMap.act] at this
    exact this.app (h.mean θ q)⟩

/-- A derivation for an intermediate value of the reader. Kernel leaves
    retain their derivations. Only types, never values, are converted by
    case equations. Applications retain both subderivations. -/
inductive InCase (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) :
    Expr → Expr → Prop where
  | kernel : Is s (Now s P L v c) L t' a' → Types (asSig c.env) [] t' a' → InCase s P L v c t' a'
  | conv : InCase s P L v c t' a' → In L 0 b → (∀ θ, Fits θ v c → Agree θ a' b) → InCase s P L v c t' b
  | settle : InCase s P L v c t' a' → Reread.settle a' v c = .ok (b,c) → In L 0 b → InCase s P L v c t' b
  | app : InCase s P L v c f (.pi k b a' B) → InCase s P L v c x a' →
      InCase s P L v c (.app f x) (Yuta.Term.subst [x] B)

theorem InCase.toIs {P} (h : InCase s P L v c t a) : Is s (Now s P L v c) L t a := by
  induction h with
  | kernel h _ => exact h
  | conv _ scope eq ih => exact ih.conv scope fun _ g => eq _ g.2.fits
  | settle _ run scope ih => exact ih.conv scope fun _ g => g.2.settles run
  | app _ _ f x => exact x.sub Now.closes f

#print axioms InCase.toIs
end Surface.Reread
