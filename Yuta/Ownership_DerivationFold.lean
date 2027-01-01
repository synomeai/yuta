import Yuta.Surface_Direct

/-! The well-founded equation of the actual checker. Children are requests,
not a list of premises. This includes changed scopes, failed checks and
short-circuiting. No tree of derivations is materialized. -/
namespace AutoRegion.DerivationFold
open Yuta.Term Yuta.Admission Yuta.Admission.WalkWith Surface.Machine
universe u v w
abbrev Family := Scope → Expr → Type u
variable {D : Fams} {S : Scope} {A : Family.{u}} {B : Family.{v}} {C : Family.{w}}

abbrev Children (D : Fams) (A : Family) (t : Expr) :=
  Requests (M := Known D) (fun {R} _ x => A R x) t

structure Algebra (D : Fams) (A : Family) where
  step : ∀ {R : Scope}, Known D R → ∀ t : Expr, Children D A t → A R t

abbrev SectionOf (D : Fams) (A : Family) := ∀ {R : Scope}, Known D R → ∀ t, A R t

@[inline] def fold (a : Algebra D A) : SectionOf D A :=
  descend (M := Known D) (A := fun {R} _ t => A R t) a.step

def Solves (a : Algebra D A) (f : SectionOf D A) : Prop :=
  ∀ {R : Scope} (m : Known D R) t, f m t = a.step m t (fun p x _ => f p x)

theorem equation (a : Algebra D A) : Solves a (fold a) := by
  intro R m t
  unfold fold
  dsimp only
  rw [descend]

theorem unique (a : Algebra D A) (f : SectionOf D A) (hf : Solves a f)
    (m : Known D S) (t : Expr) : f m t = fold a m t := by
  exact descend.unique (M := Known D) (A := fun {R} _ x => A R x) a.step f hf m t

abbrev Rel (A : Family) (B : Family) := ∀ S t, A S t → B S t → Prop

def Local (a : Algebra D A) (b : Algebra D B) (r : Rel A B) : Prop :=
  ∀ {S} (m : Known D S) t (xs : Children D A t) (ys : Children D B t),
    (∀ {R} (p : Known D R) x h, r R x (xs p x h) (ys p x h)) →
      r S t (a.step m t xs) (b.step m t ys)

theorem simulate {a : Algebra D A} {b : Algebra D B} {r : Rel A B}
    (law : Local a b r) (m : Known D S) (t : Expr) :
    r S t (fold a m t) (fold b m t) := by
  refine descend.induct (M := Known D) (fun R p x => r R x (fold a p x) (fold b p x)) ?_ S m t
  intro R p x ih
  have l := equation a p x
  have k := equation b p x
  dsimp only at l k
  rw [l,k]
  exact law p x _ _ ih

structure Hom (a : Algebra D A) (b : Algebra D B) where
  app : ∀ S t, A S t → B S t
  law : ∀ {S} (m : Known D S) t (xs : Children D A t),
    app S t (a.step m t xs) = b.step m t (fun {R} p x h => app R x (xs p x h))

variable {a : Algebra D A} {b : Algebra D B} {c : Algebra D C}

theorem Hom.fusion (f : Hom a b) (m : Known D S) (t : Expr) :
    f.app S t (fold a m t) = fold b m t := by
  apply unique b (fun {R} p x => f.app R x (fold a p x))
  intro R p x
  exact (congrArg (f.app R x) (equation a p x)).trans (f.law p x _)

def Hom.identity (a : Algebra D A) : Hom a a := ⟨fun _ _ x => x,fun _ _ _ => rfl⟩

def Hom.thenDo (f : Hom a b) (g : Hom b c) : Hom a c where
  app S t x := g.app S t (f.app S t x)
  law m t xs := by rw [f.law,g.law]

def pair (a : Algebra D A) (b : Algebra D B) : Algebra D (fun S t => A S t × B S t) where
  step m t xs := (a.step m t (fun p x h => (xs p x h).1),
                  b.step m t (fun p x h => (xs p x h).2))

theorem paired (a : Algebra D A) (b : Algebra D B) (m : Known D S) (t : Expr) :
    fold (pair a b) m t = (fold a m t,fold b m t) := by
  let l : Hom (pair a b) a := ⟨fun _ _ => Prod.fst,fun _ _ _ => rfl⟩
  let r : Hom (pair a b) b := ⟨fun _ _ => Prod.snd,fun _ _ _ => rfl⟩
  exact Prod.ext (l.fusion m t) (r.fusion m t)

abbrev Answer (D : Fams) (e : Bool) : Family := fun S t => Checked e D S t

def kernel (e : Bool) (ok : Yuta.Typing.Ready D.sig) : Algebra D (Answer D e) where
  step := inferStep e ok

theorem kernel_eq (e : Bool) (ok : Yuta.Typing.Ready D.sig) (m : Known D S) (t : Expr) :
    fold (kernel e ok) m t = project e ok m t := rfl

/-- A local proof on arbitrary children suffices. On the actual recursive
answers the step equation is also necessary. -/
theorem exactCriterion (a : Algebra D A) (f : SectionOf D A) :
    Solves a f ↔ ∀ {R : Scope} (p : Known D R) x, f p x = fold a p x := by
  refine ⟨fun p _ => unique a f p,fun h => ?_⟩
  have e : @f = @fold D A a := by funext R p x; exact h p x
  subst f
  intro R m t; exact equation a m t

/-- Certified interpreters need only preserve the selected observation. -/
structure Certified (ok : Yuta.Typing.Ready D.sig) (A : Family) (r : Rel A (Answer D true)) where
  alg : Algebra D A
  valid : Local alg (kernel true ok) r

theorem Certified.sound {ok : Yuta.Typing.Ready D.sig} {r : Rel A (Answer D true)}
    (i : Certified ok A r) (m : Known D S) (t : Expr) :
    r S t (fold i.alg m t) (project true ok m t) :=
  simulate i.valid m t

/-- Necessary and sufficient for fusion at all inputs. Unlike Hom.law,
the commutation test only uses reachable child responses. -/
theorem fusion_iff (a : Algebra D A) (b : Algebra D B) (f : ∀ R x, A R x → B R x) :
    (∀ {R} (p : Known D R) x, f R x (fold a p x) = fold b p x) ↔
    ∀ {R} (p : Known D R) x,
      f R x (a.step p x (fun q y _ => fold a q y)) =
        b.step p x (fun {P} q y _ => f P y (fold a q y)) := by
  rw [← exactCriterion b (fun {R} p x => f R x (fold a p x))]
  unfold Solves
  dsimp only
  constructor <;> intro h R p x
  · exact (congrArg (f R x) (equation a p x)).symm.trans (h p x)
  · exact (congrArg (f R x) (equation a p x)).trans (h p x)

/-- Arbitrary outputs may retain extra information. A homomorphism back
to the checker certifies the projection that is safe to issue. -/
def decoded {ok : Yuta.Typing.Ready D.sig} (f : Hom a (kernel true ok)) :
    Certified ok A (fun R x v w => f.app R x v = w) where
  alg := a
  valid := by
    intro R p x xs ys ih
    refine (f.law p x xs).trans ?_
    apply congrArg ((kernel true ok).step p x)
    funext P q y h
    exact ih q y h

/-- Feed the actual checker answer to an analysis at every node, and
allow it to query annotated answers under binders. Memoization of
repeated requests is not part of this extensional law. -/
def annotate (ok : Yuta.Typing.Ready D.sig)
    (step : ∀ {R}, Known D R → ∀ x, Checked true D R x →
      Children D (fun P y => Checked true D P y × A P y) x → A R x) :
    Certified ok (fun R x => Checked true D R x × A R x) (fun _ _ v w => v.1 = w) :=
  let alg : Algebra D (fun R x => Checked true D R x × A R x) :=
    ⟨fun p x xs =>
      let w := (kernel true ok).step p x (fun q y h => (xs q y h).1)
      (w,step p x w xs)⟩
  decoded (a := alg) (ok := ok) ⟨fun _ _ => Prod.fst,fun _ _ _ => rfl⟩

abbrev CPS (D : Fams) : Family.{1} :=
  fun S t => ∀ β : Type, (Checked true D S t → β) → β

def answers (D : Fams) : Rel (CPS D) (Answer D true) :=
  fun _ _ k w => ∀ (β : Type) (done : _ → β), k β done = done w

theorem forget_eq (ok : Yuta.Typing.Ready D.sig) (m : Known D S) (t : Expr) :
    (fold (kernel true ok) m t).forget = walk ok m t :=
  forgetWalk ok m t

namespace Counterexample
abbrev Count : Family := fun _ _ => Nat
def zero (D : Fams) : Algebra D Count := ⟨fun _ _ _ => 0⟩
def right (D : Fams) : Algebra D Count where
  step m t xs := match t with
    | .app _ x => xs m x (by simp_wf; omega)
    | _ => 0

theorem same (m : Known D S) (t : Expr) :
    fold (zero D) m t = fold (right D) m t := by
  have l : Solves (zero D) (fun _ _ => 0) := by intro R p x; rfl
  have r : Solves (right D) (fun _ _ => 0) := by intro R p x; cases x <;> rfl
  exact (unique _ _ l m t).symm.trans (unique _ _ r m t)

theorem different (D : Fams) :
    (zero D).step .empty (.app (.var 0) (.var 0)) (fun _ _ _ => 1) ≠
    (right D).step .empty (.app (.var 0) (.var 0)) (fun _ _ _ => 1) := by
  exact Nat.zero_ne_one

end Counterexample
end AutoRegion.DerivationFold
