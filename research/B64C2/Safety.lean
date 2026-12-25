import YutaLang.Induction
import research.UK3.Judgment

namespace B64C2
open UK2 UK25 YutaLang.InductionTerm

-- The erased member can hold an arbitrarily large proof, but the active
-- member is paid for exactly once. No proof evaluation is required.
theorem projection {c : Certificate} (e : Erased c) :
    UK3.Judges {} frame (attached c) (attachedType c.type) ∧
    (∀ i : Fin 2, (e.uses.val 0).get i = 1) ∧ (e.uses.val 1).get 1 = 0 := by
  refine ⟨UK3.checkedType (q := ⟨frame,attachedType c.type⟩) ?_,e.once,e.silent⟩
  simp [Request.check,Request.inspect,e.checked,discard,Functor.discard,
    Functor.mapConst,Except.map]

-- Whatever value stands beside it, the proof never reaches the observation.
theorem preserve (d : Env) (n : Nat) (a t x proof : Expr) {v : View}
    (value : payload d n x = .ok v) :
    payload d (n+1) (.pack (.sigma liveMode erasedMode a t) x proof) = .ok (.pair [v]) := by
  simp [payload,visible,YutaUsage.Mode.live,value,Functor.map,Except.map,Bind.bind,
    Except.bind,Pure.pure,Except.pure]

-- Filling a scoped term hole must preserve its original type and budget.
theorem fillSafe {h : Hole} {t : Expr} {p : Solution {} h.request}
    (_ : h.fill t = .ok p) :
    UK3.Judges {} h.request.ctx p.val h.request.expected ∧
      ∃ u, h.request.measure {} p.val true = .ok u ∧
        ∀ i : Fin (resources {} h.request.ctx).length,
          YutaUsage.Fits ((resources {} h.request.ctx).get i).mode (u i.val) :=
  ⟨UK3.checkedType p.property,UK3.inventory p.property⟩

end B64C2
