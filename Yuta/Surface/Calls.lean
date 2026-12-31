import Yuta.Surface.Looks

/-! Domain and environment lemmas for applications. -/
namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig)
open Yuta.Admission.Moves (El)

variable {s : Sig} {P : SigMap → Prop} {L : String → Prop} {v : View} {c : Case}

/-- `x` gives a member of `g` and says so. -/
abbrev AsIs (s : Sig) (P : SigMap → Prop) (L : String → Prop) (v : View) (c : Case) (g : Expr) (x : R (Expr × Expr)) : Prop :=
  Says s P L v c x (fun L r => In L 0 r.1 ∧ r.2 = g) fun θ r => El s.fams (θ.act r.1) (θ.act g)


theorem IsTy.dom {Q b c a t} (cl : Closes Q) (h : IsTy s Q L (.pi b c a t)) : IsTy s Q L a ∧ ∀ x, Is s Q L x a → IsTy s Q L (Yuta.Term.subst [x] t) := by
  have w := fun θ q => by have := h.mean θ q; rw [SigMap.act] at this; exact this.ofPi
  exact ⟨⟨h.live.1,fun θ q => (w θ q).1⟩,fun x j => ⟨liveSub (seen := [x]) h.live.2 ⟨j.live,trivial⟩,fun θ q => by
    rw [SigMap.actSub (cl θ q)]; exact (w θ q).2 _ (j.mean θ q)⟩⟩

theorem oneVar {Q x t a} (h : Is s Q L t a) : Vars s Q L [(x,t,a)] := fun _ i => by cases List.mem_singleton.mp i; exact h


end Surface.Reread
