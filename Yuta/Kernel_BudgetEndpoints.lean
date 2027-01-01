import Yuta.Kernel_ResourceConservation

open Yuta.Typing.Ordered (asSig)
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D)

variable {h : Ctx}

theorem column {n} (M : Nat → Fin n → D) (i : Fin n) :
    matrix M (delta i.val) = fun j => M j i := by
  unfold matrix
  rw [show (fun j : Fin n => delta i.val j.val) = YutaUsage.basis i by
    funext j
    simp only [delta,YutaUsage.basis,beq_iff_eq,Fin.ext_iff,eq_comm (a := i.val)]]
  exact YutaUsage.act_basis M i

-- Each local column is the actual demand of its image. Global references
-- remain global references, with their slot adjusted by the new local depth.
structure Admissible (d : Env) (s : Sub) (g h : Ctx)
    (M : Nat → Fin (resources d g).length → D) : Prop where
  typed : Maps d s g h
  localUse : ∀ i b, g[i]? = some b → Spends d h (s i) (matrix M (delta i))
  globalUse : ∀ e i, (e,i) ∈ d.globals.zipIdx →
    matrix M (delta (g.length+i)) = delta (h.length+i)
  budget : InBudget (resources d h) (matrix M (ceiling (resources d g)))

theorem preservation {d : Env} {q : Request} {t s}
    {A : Nat → Fin (resources d q.ctx).length → D}
    (ok : q.check d t = .ok ()) (w : Admissible d s q.ctx h A) :
    Yuta.Typing.Types (asSig d) h (run s t) (run s q.expected) ∧
    ∃ u, q.measure d t true = .ok u ∧ Spends d h (run s t) (matrix A u) ∧
      InBudget (resources d h) (matrix A u) :=
  let safe := ((matrixLinear A).add.budget_iff _ _).mpr w.budget
  conservation ok ⟨w.typed,⟨matrixLinear A,w.globalUse,
    (matrixLinear A).capture_of_budget safe⟩,w.localUse⟩ safe

#print axioms preservation
end Yuta.Metatheory
