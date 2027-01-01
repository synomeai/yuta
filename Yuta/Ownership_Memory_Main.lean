import Yuta.Ownership_Memory_Frontend
import Yuta.Ownership_Memory_Marks
import Yuta.Ownership_Memory_Readback

/-! Public results for the expanded term, before normalization. -/
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission Model

/-- At least one program is generated, and every generated program satisfies P. -/
def AllResults (s : Yuta.Typing.Sig) (t : Expr) (P : Program → Prop) :=
  (∃ p, Compiles s t p) ∧ ∀ p, Compiles s t p → P p

theorem AllResults.map {s t P Q} (all : AllResults s t P) (f : ∀ p, P p → Q p) :
    AllResults s t Q :=
  ⟨all.1,fun p h => f p (all.2 p h)⟩

variable {D : Fams} {is : List Item} {t a : Expr} {u : Uses}
  (tab : Tabled D) (built : Built D is) (full : Whole is) (ok : TermOK D (scope is) t a u)
include tab built full ok

theorem guarantees : AllResults D.sig ((scope is).at_ t) (Guarantees D.sig ((scope is).at_ t)) := by
  obtain ⟨p,gen,g⟩ := checkedAll tab built full ok
  exact ⟨⟨p,gen⟩,fun q h => compiled_unique tab.table.2.ready.tidy gen h ▸ g⟩

theorem safe : AllResults D.sig ((scope is).at_ t) (fun p => ∀ n e, run n (init p) ≠ .failed e) :=
  (guarantees tab built full ok).map fun _ g => g.1

theorem agrees : AllResults D.sig ((scope is).at_ t) (fun p =>
    ∃ n h v w nf, run n (init p) = .done h v ∧ Represents D.sig p h v w ∧
      Star ((scope is).at_ t) w ∧ Star w nf ∧ ∃ k, ∀ m ≥ k, computeAt m ((scope is).at_ t) = .ok nf) :=
  (guarantees tab built full ok).map fun _ g => g.2.2.1

theorem noLeaks : AllResults D.sig ((scope is).at_ t) (fun p =>
    ∀ n h v, run n (init p) = .done h v → ∀ i, (∃ b, cell h i = some b) ↔ Reach h [v] i) :=
  (guarantees tab built full ok).map fun _ g => g.2.1

theorem owned : AllResults D.sig ((scope is).at_ t) (Owned D.sig ((scope is).at_ t)) :=
  (guarantees tab built full ok).map fun _ g => g.2.2.2.2

/-- The tagged machine skips the count on every non-copyable box.
Its state agrees with the counting machine at every step. -/
theorem directAgreementOfTerm : AllResults D.sig ((scope is).at_ t) (fun p =>
    ∃ names ty, ∀ n, HeapTyped D.sig p (heapOf (run n (init p))) names ty ∧
      (tagged p n).1 = run n (init p) ∧
      ∀ i, ¬ shareAt D.sig ty i → updateTags (tagged p n).2 (tagged p n).1 i = false) :=
  (guarantees tab built full ok).map fun _ g => by
    obtain ⟨names,ty,_,steps⟩ := g.direct
    exact ⟨names,ty,steps⟩

end Yuta.Memory
