import Yuta.Kernel_DependentObservation

/-! A separate instance using the actual Yuta syntax and accounting.
No assumptions about the concrete token machine in Execution. -/
namespace Binding.Kernel
open Yuta Yuta.Term Yuta.Typing Yuta.Metatheory Yuta.Admission
open Yuta.DependentObservation
variable {D : Fams} {g h : Ctx} {s : Metatheory.Sub} {F : Uses → Uses}
variable (ok : Ready D.sig)

/-- Before choosing the open term we require an action on types
and a compatible action on uses. -/
structure Action (D : Fams) (h g : Ctx) (s : Metatheory.Sub) (F : Uses → Uses) : Prop where
  move : Moved D s h g
  cost : Partial (flat D.sig) s h g F

theorem argument {b : Binder} {x : Expr} {u : Uses}
    (formed : Typing.Formed D.sig g) (ty : Types D.sig g x b.ty)
    (give : Gives D.sig g b.mode x) (sh : Shown D g x)
    (paid : b.mode.consumes = true → Spends (flat D.sig) g x u)
    (hi : Usage.Upper (frame D.sig g) (times b.mode.weight u)) :
    Action D (b::g) g (plug [x]) (Usage.replaceTop u) :=
  ⟨plugMoved formed ty give sh,plugOne ty paid hi⟩

include ok in
theorem under (a : Action D h g s F) (b : Binder) (ty : TypeOf D.sig g (run s b.ty)) :
    Action D (b::h) (onBinder s b::g) (up s) (extend F) := by
  refine ⟨a.move.next ok b ty,?_⟩
  have p := a.cost.next ok.tidy (flatClosed _) b
  have e : (flat D.sig).view.act ∘ s = s := funext fun i => flatAct _ _
  rwa [e] at p

include ok in
/-- Typed substitution, placement of syntax, static resource
composition and dependent observations on every permitted closed input.
The input budget is explicit: a valid substitution can alias two uses. -/
theorem fundamental {v : Uses} (a : Action D h g s F) (q : Test D h v)
    (funded : Budget (frame D.sig g) (F v)) :
    let t := run s (place q.sub q.body)
    let A := run s (place q.sub q.result)
    Types D.sig g t A ∧ Spends (flat D.sig) g t (F v) ∧
    ∃ r : Test D g (F v),
      place r.sub r.body = t ∧ place r.sub r.result = A ∧ r.bill = q.bill ∧
      ∀ x : Input D g,
        Types D.sig [] (valueAt r x) (resultAt r x) ∧
        ∀ (P : Quotient conversion → Type)
          (obs : ∀ T : Expr, Expr → P (typeCode T)),
          dependent obs (resultAt r x) (valueAt r x) =
          dependent obs (resultAt q (push ok a.move x)) (valueAt q (push ok a.move x)) := by
  let op := fromPartial ok a.move a.cost funded q.budget
  refine ⟨Typing.substitution ok.tidy q.checked.1 a.move.typed,
    op.pay q.spent,pull ok op q,(runPlace ..).symm,(runPlace ..).symm,rfl,?_⟩
  intro x
  refine ⟨typed ok _ x,?_⟩
  intro P obs
  have m := DependentObservation.fusion ok op q x
  rw [m.1,m.2.1]
  rfl

/-- The fresh variable is charged to itself, never to the term being
substituted under the binder. -/
theorem fresh (F : Uses → Uses) (u : Uses) :
    extend F u 0 = u 0 ∧ ∀ i, extend F u (i+1) = F (tail u) i :=
  ⟨rfl,fun _ => rfl⟩

namespace Witness
abbrev typeSlot : Binder := ⟨.index,.univ 2⟩
abbrev valueSlot : Binder := ⟨.linear,.var 0⟩
abbrev replaceType := plug [Expr.univ 1]
abbrev target : Ctx := [onBinder replaceType valueSlot]
abbrev bill := extend (Usage.replaceTop Metatheory.zero) (delta 0)

include ok in
/-- Replace the type parameter by Type 1 beneath y : A. The new bound
y is still variable zero. Its type and its budget are now concrete. -/
theorem lifted (closed : D.sig.holes = []) :
    Action D Example.telescope target (up replaceType)
      (extend (Usage.replaceTop Metatheory.zero)) := by
  have a : Action D [typeSlot] [] replaceType (Usage.replaceTop Metatheory.zero) :=
    argument .nil .univ (by intro e; cases e) .univ (by intro e; cases e)
      (by simp [Usage.Upper,frame,resources,flat,closed])
  apply under ok a valueSlot
  simp only [runVar,replaceType,plug,List.getElem?_cons_zero,Option.getD_some]
  exact ⟨_,.univ⟩

theorem funded (closed : D.sig.holes = []) : Budget (frame D.sig target) bill := by
  simp only [frame,resources,flat,closed,List.map_nil,List.append_nil]
  rintro (_|i) b e
  · simp [target] at e
    subst b
    change YutaUsage.Fits .linear (delta 0 0)
    decide
  · simp [target] at e

include ok in
theorem concrete (closed : D.sig.holes = []) :
    Types D.sig target (.var 0) (.univ 1) ∧
    Spends (flat D.sig) target (.var 0) bill :=
  by
    have z := fundamental ok (lifted ok closed) (Example.query closed) (funded closed)
    simpa [Example.query,place,runVar,up,replaceType,plug,lift,mapVars] using And.intro z.1 z.2.1
end Witness
end Binding.Kernel
