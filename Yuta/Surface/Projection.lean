import Yuta.Kernel.Projection
import Yuta.Surface.Dependencies

namespace Surface.Kernel
open Yuta.Term Yuta.Metatheory Yuta.Admission

/-- Substitutions are indexed by the original open context, not by visible names. -/
def Projection.instantiate (z : Projection) (s : Sub) : Expr × Expr :=
  let r := Yuta.Typing.gather z.positions s
  (run r z.term,run r z.annotation)

variable {d : Kernel} {t a : Expr} {z : Projection}

theorem project_instantiate (hit : d.project? t a = some z) (s : Sub) :
    z.instantiate s =
      (run s (d.module.scope.at_ (d.entry t)),run s (d.module.scope.at_ (d.entry a))) := by
  obtain ⟨_,j,e⟩ := (d.withChecked_iff t a _).mp hit
  cases e
  obtain ⟨⟨_,ty⟩,_,_,body⟩ := j
  let m := d.module.scope.roots (d.entry t) (d.entry a)
  exact Prod.ext (body.typed.factor (m := m) s (fun i bit => by
    simp [m,Scope.roots,Nat.testBit_or,bit]))
    (ty.factor (m := m) s (fun i bit => by simp [m,Scope.roots,Nat.testBit_or,bit]))

theorem project_compute (hit : d.project? t a = some z) (s : Sub) (fuel : Nat) :
    computeAt fuel (z.instantiate s).1 =
      computeAt fuel (run s (d.module.scope.at_ (d.entry t))) := by
  rw [project_instantiate hit]

/-- A client can supply just the projected arguments. No extension to
discarded types or inhabitants is needed to use the projected derivation. -/
theorem project_apply (hit : d.project? t a = some z) {r h}
    (μ : Yuta.Typing.Maps d.fams.sig r z.context h) :
    Yuta.Typing.Types d.fams.sig h (run r z.term) (run r z.annotation) := by
  cases z
  exact Yuta.Typing.substitution d.log.tabled.table.2.ready.tidy (project_ok hit).2.2.2.1 μ

/-- A property of the placed judgment, including one depending on its type,
can be proved or refuted directly on the two restricted instantiations. -/
theorem project_preserves_iff (hit : d.project? t a = some z)
    (P : (Expr × Expr) → (Expr × Expr) → Prop) (s r : Sub) :
    P (z.instantiate s) (z.instantiate r) ↔
      P (run s (d.module.scope.at_ (d.entry t)),run s (d.module.scope.at_ (d.entry a)))
        (run r (d.module.scope.at_ (d.entry t)),run r (d.module.scope.at_ (d.entry a))) := by
  rw [project_instantiate hit,project_instantiate hit]

theorem project_typed (hit : d.project? t a = some z) {s h}
    (μ : Yuta.Typing.Maps d.fams.sig s d.module.scope.ctx h) :
    Yuta.Typing.Maps d.fams.sig (Yuta.Typing.gather z.positions s) z.context h ∧
    Yuta.Typing.Types d.fams.sig h (z.instantiate s).1 (z.instantiate s).2 := by
  obtain ⟨_,j,e⟩ := (d.withChecked_iff t a _).mp hit
  cases e
  have r := μ.restrict d.module.known.formed (d.module.scope.roots (d.entry t) (d.entry a))
  exact ⟨r,project_apply hit r⟩

/-- Retain the original name frame and use vector for the linear check.
Only the placed term and type need the restricted substitution. -/
theorem project_moved (hit : d.project? t a = some z) {s h}
    (μ : Moved d.fams s d.module.scope.ctx h) :
    Moved d.fams (Yuta.Typing.gather z.positions s) z.context h ∧
    ∃ u, TermOK d.fams d.module.scope (d.entry t) (d.entry a) u ∧
      TermOK d.fams (d.module.scope.map s h) (d.entry t) (d.entry a) u ∧
      z.instantiate s = ((d.module.scope.map s h).at_ (d.entry t),
        (d.module.scope.map s h).at_ (d.entry a)) := by
  have same := project_instantiate hit s
  obtain ⟨_,j,e⟩ := (d.withChecked_iff t a _).mp hit
  cases e
  obtain ⟨_,_,u,body⟩ := j
  exact ⟨μ.restrict d.module.known.formed (d.module.scope.roots (d.entry t) (d.entry a)),
    u,body,Follows.term d.log.tabled.table.2.ready (.mk μ) body,by rw [atMap,atMap]; exact same⟩

end Surface.Kernel
