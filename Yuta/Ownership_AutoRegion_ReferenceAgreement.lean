import Yuta.Ownership_IssuedRun
import Yuta.Ownership_Memory_Main

/-! Compare observations of closed terms. Reachability is a property of the
reference heap only. No reference machine is called by the closure driver. -/
namespace AutoRegion.Joint.Closure
open Yuta.Term Yuta.Metatheory Yuta.Observation Surface.Machine Yuta.Admission Yuta.Memory Yuta.Memory.Model

theorem referenceAgreement (d : Surface.Kernel) {t a u}
    (ok : TermOK d.fams {} t a u) :
    ∃ (q : Issued d.fams {} t), ∃ r, ∃ s : Store, ∃ x nf,
      Depth.check d t = .ok q ∧ q.cost.den = u ∧ IssuedRun.checkRun d t = .ok r ∧ Safe q r ∧
      r.2 = s.map pack ∧ Rep s x r.1 ∧
      (∀ l b, viewAt (families d.fams.sig) l x = .ok b ↔
        Yuta.Observation.payload (families d.fams.sig) l nf = .ok b) ∧
      AllResults d.fams.sig (({} : Scope).at_ t) (fun p =>
        ∃ n h v w, Yuta.Memory.run n (init p) = .done h v ∧ Represents d.fams.sig p h v w ∧
          Star w nf ∧ ∀ i, (∃ b, cell h i = some b) ↔ Yuta.Memory.Model.Reach h [v] i) := by
  have ready := d.log.tabled.table.2.ready
  let walk := Yuta.Admission.walk ready (Known.empty (D := d.fams)) t
  obtain ⟨q,hit,cost⟩ := (CheckedEmission.issueBill ready walk).mp
    (walk.bill_iff.mpr ⟨⟨_,ok.typed⟩,ok.admit⟩)
  obtain ⟨r,s,x,_,nf,runOk,safe,heap,rep,_,_,phys,view,i,common⟩ := projections d q hit
  refine ⟨q,r,s,x,nf,hit,cost,runOk,safe,heap,rep,fun l b => (phys l b).trans (view l b),?_⟩
  apply (guarantees (is := []) d.log.tabled .nil (by simp [Whole]) ok).map
  intro p g
  obtain ⟨n,h,v,w,y,done,represents,_,steps,k,large⟩ := g.2.2.1
  have eq := Compute.agrees (large k (Nat.le_refl k)) (common i (Nat.le_refl i)).2
  exact ⟨n,h,v,w,done,represents,eq ▸ steps,g.2.1 n h v done⟩

#print axioms referenceAgreement
end AutoRegion.Joint.Closure
