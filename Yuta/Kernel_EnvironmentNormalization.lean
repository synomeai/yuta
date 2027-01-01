import Yuta.Kernel_Conversion
import Yuta.Kernel_RelationalConversion
import Yuta.Kernel_ComputeEnds
import Yuta.Kernel_FreshDeclarations
import Yuta.Kernel_EnvironmentCanonical
import Yuta.Kernel_SharingEvidence

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

-- Strong normalization of every checked term, and consistency.
namespace Yuta.Metatheory
open Yuta.Term Expr

-- Any term typed over an audited environment, once definitions are expanded.
theorem strongNormalization {d : Env} {g t a} (ok : d.audit true = .ok ())
    (w : Formed {d with globals := []} g) (j : TypesWith Listed (asSig {d with globals := []}) g t a) : SN t :=
  Yuta.Typing.Ordered.strongRegistered (d := {d with globals := []}) rfl (auditRegistered (d := d) ok)
    (Bool.and_eq_true _ _ |>.mp (Env.auditScoped (d := d) ok)).2 w j

theorem Formed.expand {d : Env} {g} (ok : d.audit true = .ok ()) (w : Formed d g) :
    Formed {d with globals := []} (g.map (Delta.onBinding (definitions d))) :=
  w.map fun j => by simpa only [expanded,Yuta.Term.expand] using! Delta.auditedExpansion ok j

/-- A successful request header supplies typing and sharing evidence together. -/
theorem formEvidence {q : Request} {d} (form : q.form d true = .ok ()) :
    d.audit true = .ok () ∧ Formed d q.ctx ∧
    (∀ b ∈ q.ctx, Share d.data b ∧ Evident (Share d.data) b.ty) ∧
    (∃ l, TypesWith Listed (asSig d) q.ctx q.expected (.univ l)) ∧ Evident (Share d.data) q.expected := by
  unfold Request.form at form
  simp only [bindOK] at form
  obtain ⟨_,audit,g,loop,last⟩ := form
  obtain ⟨eq,wf,marks⟩ := formLoop (P := fun g => Formed d g ∧ ∀ b ∈ g, Share d.data b ∧ Evident (Share d.data) b.ty)
    (bs := q.ctx.reverse) (by
      intro b g r z old
      simp only [bindOK,pureOK,discardOK] at z
      obtain ⟨_,i,_,⟨_,s⟩,_,v,rfl⟩ := z
      exact ⟨⟨.cons old.1 (.conv (sound d _ i) (level s)),
        List.forall_mem_cons.mpr ⟨⟨validated v,inferEvident d _ i⟩,old.2⟩⟩,rfl⟩) ⟨.nil,by simp⟩ loop
  rw [List.append_nil,List.reverse_reverse] at eq
  subst g
  simp only [discardOK] at last
  obtain ⟨_,goal,_,sort⟩ := last
  exact ⟨audit,wf,marks,⟨_,.conv (sound d _ goal) (level sort)⟩,inferEvident d _ goal⟩

-- Expanding definitions never removes a reduction step.
theorem Red.expand {ds : Delta.Table} (cl : Delta.Closed ds) {t u} (h : Red t u) :
    Red (Yuta.Term.expand ds t) (Yuta.Term.expand ds u) := by
  simpa only [SigMap.table_eq] using Red.act (Delta.closedTable cl) h

end Yuta.Metatheory

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory Yuta.Metatheory.Compute

theorem typedSN {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Yuta.Typing.Types (asSig d) g t a) : SN (expanded d t) :=
  strongNormalization ok (w.expand ok) (Delta.auditedExpansion ok (Yuta.Typing.Ordered.listed j))

def expandedNF {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Yuta.Typing.Types (asSig d) g t a) := nf (expanded d t) (typedSN ok w j)

-- One normal form with both pieces of evidence for canonical inversion.
theorem expandedForm {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Yuta.Typing.Types (asSig d) g t a) :
    TypesWith Listed (asSig {d with globals := []}) (g.map (Delta.onBinding (definitions d)))
      (expandedNF ok w j) (expanded d a) ∧ normal (expandedNF ok w j) = true := by
  obtain ⟨red,p⟩ := reaches (typedSN ok w j)
  have ty := multiType (scopedWithoutGlobals (Env.auditScoped ok)) (Delta.auditedExpansion ok (Yuta.Typing.Ordered.listed j)) red
  exact ⟨ty,resolvedNormal p (Delta.noGlobals ty rfl)⟩

theorem expandedNormal {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Yuta.Typing.Types (asSig d) g t a) : normal (expandedNF ok w j) = true := (expandedForm ok w j).2

#print axioms expandedNormal
end Yuta.Decision.Total

namespace Yuta.Metatheory
open Yuta.Term Expr
open Yuta.Decision.Total (typedSN expandedForm)

theorem typedStrong {d g t a} (ok : Env.audit d true = .ok ()) (w : Formed d g)
    (j : Yuta.Typing.Types (asSig d) g t a) : SN t ∧ SN (expanded d t) :=
  let sn := typedSN ok w j
  ⟨sn.reflect _ (Red.expand (Delta.audit ok)),sn⟩

-- Every accepted term, open or closed, before and after expansion.
theorem checkedStrong {q : Request} {d t} (h : q.check d t = .ok ()) :
    SN t ∧ SN (expanded d t) := by
  obtain ⟨ok,w,_⟩ := formEvidence (accepted h).1
  exact typedStrong ok w (checkedType h)

theorem checkedHalts {q : Request} {d t} (h : q.check d t = .ok ()) :
    ∃ b u, normal u = true ∧ ∀ n ≥ b, computeAt n (expanded d t) = .ok u := by
  obtain ⟨b,u,p⟩ := Compute.ends (checkedStrong h).2
  exact ⟨b,u,checkedNormal h (p b (Nat.le_refl _)),p⟩

-- The checker compares types with `computeAt`. It answers on every accepted
-- term, open or closed, once its bound is large enough.
theorem checkedComputes {q : Request} {d t} (h : q.check d t = .ok ()) :
    ∃ b u, Star t u ∧ Compute.settled u = true ∧ ∀ n ≥ b, computeAt n t = .ok u := by
  obtain ⟨b,u,p⟩ := Compute.ends (checkedStrong h).1
  obtain ⟨s,n⟩ := Compute.correct (p b (Nat.le_refl _))
  exact ⟨b,u,s,n,p⟩

-- Every closed accepted term computes to a value of the shape of its type.
theorem canonicity {q : Request} {d t} (closed : q.ctx = []) (h : q.check d t = .ok ()) :
    ∃ b u, Canonical.Value {d with globals := []} (expanded d q.expected) u ∧
      ∀ n ≥ b, computeAt n (expanded d t) = .ok u := by
  obtain ⟨b,u,_,p⟩ := checkedHalts h
  exact ⟨b,u,Canonical.checkedValue closed h (p b (Nat.le_refl _)),p⟩

-- No closed term has the type of a family without constructors.
theorem uninhabited {d : Env} {key ix t} {f : Family} (ok : d.audit true = .ok ())
    (found : family d key = .ok f) (empty : f.rows = []) (h : TypesWith Listed (asSig d) [] t (.fam key ix)) :
    False := by
  rw [auditTyping ok] at h
  obtain ⟨j,n⟩ := expandedForm ok .nil h
  simp only [expanded,Yuta.Term.expand] at j
  exact Bool.noConfusion (n.symm.trans (Canonical.noNormal (d := {d with globals := []}) found empty j))

-- The checker that counts nothing accepts no proof of a false law.
theorem unspentConsistency {d : Env} {n key ix t p} {f : Family} (ok : d.audit true = .ok ())
    (found : family d key = .ok f) (empty : f.rows = [])
    (h : infer d n false [] t = .ok p) (e : Yuta.Term.same p.ty (.fam key ix) = .ok ()) : False :=
  uninhabited ok found empty (convert (sound d n h) e)

#print axioms unspentConsistency

-- Equal constructor applications have the same family and tag.
theorem apart {d : Env} {key A t k i xs k' j ys} (ok : d.audit true = .ok ())
    (found : family d key = .ok ⟨[A,lift 1 A],[⟨[.stored (.index A)],[.var 0,.var 0]⟩]⟩)
    (h : TypesWith Listed (asSig d) [] t (.fam key [.intro k i xs,.intro k' j ys])) : k = k' ∧ i = j := by
  rw [auditTyping ok] at h
  obtain ⟨j,n⟩ := expandedForm ok .nil h
  simp only [expanded,Yuta.Term.expand,List.map_cons,List.map_nil] at j
  have eq := Canonical.equalityValue (d := {d with globals := []}) found j n
  obtain ⟨familyEq,tagEq,_⟩ := Yuta.Admission.Many.meetIntro eq
  exact ⟨familyEq,tagEq⟩

#print axioms apart

-- No closed term is accepted at a family without constructors.
theorem consistency {d : Env} {key ix t} {f : Family} (found : family d key = .ok f)
    (empty : f.rows = []) : Request.check ⟨[],.fam key ix⟩ d t ≠ .ok () := by
  exact fun h => uninhabited (checkedAudit h) found empty (Yuta.Typing.Ordered.listed (checkedType h))

#print axioms strongNormalization
#print axioms checkedStrong
#print axioms checkedHalts
#print axioms checkedComputes
#print axioms canonicity
#print axioms consistency
end Yuta.Metatheory
