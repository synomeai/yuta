import Yuta.Surface_Transparency_OpenTransparency

namespace PureYuta
open Yuta.Term Yuta.Metatheory Yuta.Admission.Many

/-- Expanding the right side at function type preserves the relation,
including when the codomain depends on the argument. -/
theorem OpenEq.eta {s g k m A B f h}
    (eq : OpenEq s g (.pi k m A B) f h) :
    OpenEq s g (.pi k m A B) f (.lam k m A (.app (lift 1 h) (.var 0))) := by
  intro θ args
  obtain ⟨P,p,v⟩ := eq θ args
  refine ⟨P,p,?_⟩
  obtain ⟨D,R,_,_,cod,rfl⟩ := p.ofPi good.given (k := k) (b := m)
    (a := image θ A) (e := fun i => run (up (θ i)) B)
    (.eq fun i => runPi ..)
  intro x dx Q q
  refine Means.closed good.given (cod x Q q) (Same.of ?_) (v x dx Q q)
  intro i
  cases i
  · exact .refl _
  · simp only [applyAt,sides,ite_true,runLam,runApp,runVar,up]
    rw [show run (Yuta.Metatheory.up (θ true)) (lift 1 h) = lift 1 (run (θ true) h) from runLift _ 1 _]
    apply Join.symm
    refine ⟨_,.cons (.beta (.same _) (.same _)) .refl,?_⟩
    rw [show Yuta.Term.subst [x true] (.app (lift 1 (run (θ true) h)) (.var 0)) =
      .app (run (θ true) h) (x true) by
        rw [← runPlug,runApp,runVar,runPlug,Yuta.Typing.dropOne]; rfl]
    exact .refl

#print axioms OpenEq.eta

theorem OpenEq.lam {s g k m A B f h}
    (d : Yuta.Typing.Declared s) (closed : s.holes = []) (wf : Yuta.Typing.Formed s g)
    (typed : Yuta.Typing.Types s g (.lam k m A f) (.pi k m A B))
    (eq : OpenEq s (⟨m,A⟩ :: g) B f h) :
    OpenEq s g (.pi k m A B) (.lam k m A f) (.lam k m A h) := by
  intro θ args
  obtain ⟨P,p,_⟩ := fundamentalBody d closed wf typed args
  refine ⟨P,p,?_⟩
  obtain ⟨D,R,dom,_,cod,rfl⟩ := p.ofPi good.given (k := k) (b := m)
    (a := image θ A) (e := fun i => run (up (θ i)) B)
    (.eq fun i => runPi ..)
  intro x dx Q q
  have v : Valid s.fams hidden.reading hidden.reading θ g := args
  obtain ⟨U,u,r⟩ := eq _ (v.bind dom dx)
  rw [bindOpen] at u
  have w := cod x Q q
  cases u.unique good.given w
  refine Means.closed good.given w (Same.of ?_) r
  intro i
  have beta (t : Expr) : Join (run (Yuta.Admission.Many.bind θ x i) t)
      (.app (run (θ i) (.lam k m A t)) (x i)) := by
    change Join (image (Yuta.Admission.Many.bind θ x) t i) _
    rw [bindOpen,runLam]
    exact (Par.join (.beta (.same _) (.same _))).symm
  cases i
  · exact beta f
  · exact beta h

#print axioms OpenEq.lam

/-- Closed, well-typed normal forms separated even after annotation erasure. -/
theorem etaSeparation :
    let U := Expr.univ 0
    let F := Expr.pi .once .index U U
    let T := Expr.pi .once .index F F
    let l := Expr.lam .once .index F (.var 0)
    let r := Expr.lam .once .index F (.lam .once .index U (.app (.var 1) (.var 0)))
    Yuta.Typing.Types {} [] l T ∧ Yuta.Typing.Types {} [] r T ∧ OpenEq {} [] T l r ∧
      ¬ Join l r ∧ ¬ Join (erase l) (erase r) := by
  intro U F T l r
  have ty : Yuta.Typing.Types {} [] F (.univ 1) := .pi .univ .univ
  have w : Yuta.Typing.Formed {} [⟨.index,F⟩] := .cons .nil ty
  have v : Yuta.Typing.Types {} [⟨.index,F⟩] (.var 0) F := by
    simpa [F,U,lift,mapVars] using
      (Yuta.Typing.Derivation.var (d := {}) (g := [⟨.index,F⟩]) (i := 0) (b := ⟨.index,F⟩) rfl)
  have left : Yuta.Typing.Types {} [] l T := .lam ty v
  refine ⟨left,.lam ty (.lam .univ ?_),?_,?_⟩
  · let g : Ctx := [⟨.index,U⟩,⟨.index,F⟩]
    have fn : Yuta.Typing.Types {} g (.var 1) F := by
      simpa [F,U,lift,mapVars] using
        (Yuta.Typing.Derivation.var (d := {}) (g := g) (i := 1) (b := ⟨.index,F⟩) rfl)
    have arg : Yuta.Typing.Types {} g (.var 0) U := by
      simpa [U,lift,mapVars] using
        (Yuta.Typing.Derivation.var (d := {}) (g := g) (i := 0) (b := ⟨.index,U⟩) rfl)
    simpa [Yuta.Term.subst,mapVars,U] using
      (Yuta.Typing.Derivation.app fn (Join.refl F) (.cons (by rw [runEmpty]; exact arg) .nil))
  · have e := (Yuta.Admission.Many.OpenTransparency.selfRelated .nil rfl w v).eta
    simpa [l,r,lift,mapVars] using OpenEq.lam .nil rfl .nil left e
  · have apart : ¬ Join (erase l) (erase r) := by
      intro j
      have bad := Compute.unique j (by simp [l,F,U,erase,Compute.settled])
        (by simp [r,F,U,erase,Compute.settled,step])
      simp [l,r,erase] at bad
    exact ⟨fun j => apart (eraseJoin j),apart⟩

#print axioms etaSeparation
end PureYuta
