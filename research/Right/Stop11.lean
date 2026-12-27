import Yuta.Surface.ReadVisits
import research.Right.Reject11

namespace Right.Stop11
open Surface Surface.Reread Surface.Reread.Judgement UK2 UK3 OneContext.Moves
open _root_.Param (Sig Types Declared)

variable {s : Sig} {M : Marks} {L : String → Prop} {θ : Reread.SigMap}
  {v : View} {c : Case} {a t u : Expr}

/-- The observed subject, after reducing a closed typed expression. -/
structure Subject (s : Sig) (L : String → Prop) (θ : Reread.SigMap) (t a : Expr) : Prop where
  live : In L 0 t
  type : In L 0 a
  fromTerm : ∃ r, Types s [] r (θ.act a) ∧ Star r (θ.act t)

theorem Subject.typed (D : Declared s) (h : Subject s L θ t a) :
    Types s [] (θ.act t) (θ.act a) := by
  obtain ⟨_,j,p⟩ := h.fromTerm
  exact Param.multiType D.tidy j p

theorem Subject.member (D : Declared s) (full : s.holes = []) (h : Subject s L θ t a) :
    Is s (Now s (· = θ) L v c) L t a :=
  ⟨h.live,h.type,by rintro _ ⟨rfl,_⟩; exact El.of D full (h.typed D)⟩

theorem Subject.argument {k m b B f x} (D : Declared s) (h : Subject s L θ (.app f x) a)
    (j : Types s [] (θ.act f) (.pi k m (θ.act b) B)) (kb : In L 0 b) :
    Subject s L θ x b := by
  have p := h.typed D
  rw [Reread.SigMap.act] at p
  exact ⟨h.live.2,kb,_,Reject11.argument p j,.refl⟩

theorem Subject.request (D : Declared s) (full : s.holes = []) (h : Subject s L θ t a)
    (H : Here s M L θ v c) : TypedRequest s M v L θ c t a :=
  ⟨c,L,θ,rfl,fun _ i => i,.refl _ _,H,h.live,h.type,El.of D full (h.typed D)⟩

inductive Reason (v : View) (c : Case) : Expr → Prop where
  | empty : v.w.instOf k ix = some i → i.opaque_ = false →
      c.env.families.lookup k = some (b,f) → f.rows.isEmpty = true → Reason v c (.fam k ix)
  | clash : c.env.families.lookup k = some (b,f) → isEq k = true → (i == j) ≠ true →
      Reason v c (.fam k (ix ++ [.intro l i xs,.intro r j ys]))

theorem dead (D : Declared s) (full : s.holes = []) (h : Subject s L θ t a)
    (H : Here s M L θ v c) (stop : Reason v c a) : DeadEnd s v := by
  cases stop with
  | empty m o g r => exact .empty H.made H.good (h.member D full) m o g r
  | clash g e ne => exact .clash H.made H.good (h.member D full) g e ne

theorem visitBlocked : ¬ Subject Kept3.s Kept3.live Kept3.θ Visit10.h Visit10.H := by
  intro h
  have j := h.typed Kept3.declared
  rw [show Kept3.θ.act Visit10.h = Visit10.h by cbv] at j
  exact Reject11.noHidden rfl j

#print axioms visitBlocked
#print axioms Subject.argument
#print axioms Subject.request
#print axioms dead
end Right.Stop11
