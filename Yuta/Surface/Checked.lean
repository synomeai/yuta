import Yuta.Surface.Calls
import Yuta.Kernel.UK3.Principal

/-! Inverting the typing derivation at a call, before interpreting the whole
    application. A conversion at the root can only change the result type. -/
namespace Surface.Reread
open UK2 UK3
open _root_.Param (Sig)

variable {s : Sig} {Q : SigMap → Prop} {L : String → Prop} {v : View} {c : Case}
variable {d : UK2.Env} {Γ : Ctx} {t a : Expr}

theorem appJudgment {f x : Expr} (j : Judges d Γ (.app f x) a) :
    ∃ k b A B, Judges d Γ f (.pi k b A B) ∧ Judges d Γ x A ∧ Join (UK2.subst [x] B) a := by
  generalize eq : Expr.app f x = u at j
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | app jf ty inst _ _ =>
    cases eq
    cases inst with
    | cons jx _ =>
      rw [runEmpty] at jx
      exact ⟨_,_,_,_,jf.cast ty.meaning,jx,.refl _⟩
  | conv _ cast ih =>
    obtain ⟨k,b,A,B,h,x,j⟩ := ih eq
    exact ⟨k,b,A,B,h,x,j.trans cast.meaning⟩
  | _ => first | trivial | cases eq

theorem appliedAt {f x k b A B} (unique : UniqueNames d.globals)
    (fn : Judges d Γ f (.pi k b A B)) (app : Judges d Γ (.app f x) a) :
    Judges d Γ x A ∧ Join (UK2.subst [x] B) a := by
  obtain ⟨_,_,_,_,jf,jx,out⟩ := appJudgment app
  obtain ⟨_,_,dom,cod⟩ := (uniqueByNames unique jf fn).pi
  exact ⟨jx.cast dom,(cod.symm.plugBoth _).trans out⟩

theorem registeredType {f : Waiting} (m : Made L v c) (i : f ∈ c.waiting) :
    Judges c.env [] (.global f.name) f.type := by
  obtain ⟨n,at_⟩ := List.getElem?_of_mem (m.reserved.table f i).2
  exact .global (List.mem_zipIdx_iff_getElem?.mpr at_) rfl

/-- Evidence kept for each term supplied by the caller. -/
structure Checked (s : Sig) (Q : SigMap → Prop) (L : String → Prop) (c : Case)
    (t a : Expr) : Prop extends Is s Q L t a where
  deriv : Judges c.env [] t a

def DerivedVars (c : Case) (v : View) : Prop :=
  ∀ u ∈ v.vars, Judges c.env [] u.2.1 u.2.2

structure CheckedState (L : String → Prop) (v : View) (c : Case) : Prop extends Made L v c where
  unique : UniqueNames c.env.globals
  locals : DerivedVars c v
  captures : ∀ f ∈ c.waiting, DerivedVars c f.view
  equations : ∀ p ∈ c.facts, ∃ a, Judges c.env [] p.1 a ∧ Judges c.env [] p.2 a

theorem Checked.argument {f : Waiting} {x k b A B} (m : CheckedState L v c)
    (i : f ∈ c.waiting) (ty : f.type = .pi k b A B)
    (j : Checked s Q L c (.app (.global f.name) x) a) :
    Judges c.env [] x A ∧ Join (UK2.subst [x] B) a :=
  appliedAt m.unique (ty ▸ registeredType m.toMade i) j.deriv

theorem Is.sub {Q t a} (h : Is s Q L t a) {k m x b} (cl : Closes Q) (f : Is s Q L k (.pi m x a b)) : Is s Q L (.app k t) (UK2.subst [t] b) :=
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
  | kernel : Checked s (Now s P L v c) L c t' a' → InCase s P L v c t' a'
  | conv : InCase s P L v c t' a' → In L 0 b → WaitingProof.Common v c a' b → InCase s P L v c t' b
  | settle : InCase s P L v c t' a' → Reread.settle a' v c = .ok (b,c) → In L 0 b → InCase s P L v c t' b
  | app : InCase s P L v c f (.pi k b a' B) → InCase s P L v c x a' →
      InCase s P L v c (.app f x) (UK2.subst [x] B)

theorem InCase.toIs {P} (h : InCase s P L v c t a) : Is s (Now s P L v c) L t a := by
  induction h with
  | kernel j => exact j.toIs
  | conv _ scope eq ih => exact ih.conv scope fun _ g => eq.agree g.2.fits
  | settle _ run scope ih => exact ih.conv scope fun _ g => g.2.settles run
  | app _ _ f x => exact x.sub Now.closes f

theorem InCase.call {P} {f : Waiting} {x k b A B}
    (m : Made L v c) (i : f ∈ c.waiting)
    (q : Reread.settle f.type v c = .ok (.pi k b A B,c))
    (j : InCase s P L v c x A) :
    InCase s P L v c (.app (.global f.name) x) (UK2.subst [x] B) := by
  have fn := waitingIs (s := s) (P := P) m i
  exact .app (.settle (.kernel ⟨fn,registeredType m i⟩) q (m.settles q fn.type).2) j

#print axioms InCase.toIs
#print axioms InCase.call
#print axioms appJudgment
#print axioms appliedAt
#print axioms Checked.argument
end Surface.Reread
