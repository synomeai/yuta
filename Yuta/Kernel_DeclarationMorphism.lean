import Yuta.Kernel_ClosedEvaluation
import Yuta.Kernel_ResourceReduction

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

/-! Signature morphisms carry every typing derivation to the target. -/
namespace Yuta.Metatheory
open Yuta.Term

/-- `θ : e ⊢ d`. A family listed in `abs` is a type hole: it has no
constructors in `d`, and any family with the same indices may fill it. -/
structure Morphism (d e : Env) (abs : String → Bool) (θ : SigMap) : Prop where
  closed : θ.Closed
  globals : ∀ a ∈ d.globals, TypesWith Listed (asSig e) [] (θ.glob a.name) (θ.act a.binding.ty)
  families : ∀ key f, family d key = .ok f → ∃ f', family e (θ.fam key) = .ok f' ∧
    f'.indices = f.indices.map θ.act ∧
    (if abs key then f.rows = [] else f'.rows = f.rows.map θ.row)

namespace Morphism
variable {d e : Env} {abs : String → Bool} {θ : SigMap}

theorem row (w : Morphism d e abs θ) {key} {f : Family} {j : Nat} {r : Row} (found : family d key = .ok f)
    (tag : f.rows[j]? = some r) : ∃ f', family e (θ.fam key) = .ok f' ∧
      f'.rows[j]? = some (θ.row r) := by
  obtain ⟨f',found',_,rows⟩ := w.families key f found
  refine ⟨f',found',?_⟩
  split at rows
  · simp [rows] at tag
  · simp [rows,tag]

theorem sends (w : Morphism d e abs θ) (sig : Signature e) : Sends d e abs θ := by
  refine ⟨w.closed,?_,w.families⟩
  intro a i mem s h
  have j := w.globals a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
  have k := substitution sig j (s := s) (h := h) (by intro i b v; simp at v)
  rwa [w.closed] at k

/-- The action preserves typing: definitions, holes and linked parts at once. -/
theorem typed (w : Morphism d e abs θ) (sig : Signature e) {g t a} (j : TypesWith Listed (asSig d) g t a)
    (ok : avoids abs t = true) : TypesWith Listed (asSig e) (g.map θ.binder) (θ.act t) (θ.act a) :=
  (w.sends sig).typed sig j ok

#print axioms typed
end Morphism
end Yuta.Metatheory
