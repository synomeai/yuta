import YutaLang.Induction
import research.B64Derive.Boundary

namespace B64C2
open YutaCore YutaUsage YutaRun YutaLang.InductionTerm B64Derive

-- The erased member can hold an arbitrarily large proof, but the active
-- member is paid for exactly once. No full proof evaluation is required.
theorem projection {c : Certificate} (e : Erased c) :
    e.checked.val.noLeak ∧ e.checked.val.demand 0 = (Mode.pass .linear).weight ∧
    e.checked.val.reads 1 = false ∧ emit e.checked.val = some runtime :=
  ⟨e.checked.property.usage.noLeak,e.checked.property.exact 0 rfl,
    e.checked.property.silent 1 rfl,e.projection⟩

theorem preserve {c : Certificate} (e : Erased c) {v : Value} {x : Full}
    (sim : Sim true x v) (proof : Full) {μ : Measure} {w : Nat} (ov : Own μ v w)
    (k : Nat) (h : List Value) :
    ∃ code, emit e.checked.val = some code ∧
      eval (k+2) (v::h) code = .ok (.pair v .absent) ∧
      Sim true (.pair liveMode erasedMode x proof) (.pair v .absent) ∧
      Own μ (.pair v .absent) w := by
  refine ⟨runtime,e.projection,?_,.pair sim .off,?_⟩
  · cases sim <;> rfl
  · exact Own.pair ov .absent

-- Filling a scoped term hole must preserve its original type and budget.
theorem fillSafe {h : Hole} {t : Term h.n} {p : h.request.Solution t}
    (_ : h.fill t = .ok p) :
    HasType h.request.ctx t h.request.expected ∧ Budget h.request.ctx p.val.demand ∧
      p.val.noLeak :=
  ⟨p.property.typed,p.property.budget,p.property.usage.noLeak⟩

end B64C2
