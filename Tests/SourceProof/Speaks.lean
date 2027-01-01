import Tests.SourceProof.Here
import Yuta.Surface_Keeps

/-! **What is read is what the source says.** Every successful reading agrees with source evaluation. -/
namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl)
open Yuta.Admission.Many (erase)
open Yuta.Admission.Moves (Even El Ty Vals Shut Ev Tells)
open Meaning (evalAt applyAt)

variable {hs : Hints} {s : Sig} {M : Marks} {all : List Spec} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case}

variable (D : Declared s) (full : s.holes = []) {n : Nat} (h : Speaks s M all home hs n)

include D full h in
theorem speakApply {p f a xs t b} (H : Here s M L θ v c) (i : Is s (One θ) L f a) (q : apply hs (n+1) p f a xs v c = .ok ((t,b),d)) {N m K ρ g ws w}
    (S : Sees s M all home (K+m*(cost m+1)+cost N) θ v ρ) (j : At s M all (K+m*(cost m+1)) g (θ.act f) (θ.act a))
    (es : xs.mapM (evalAt all N home ρ) = some ws) (ap : applyAt all m g ws = some w) : At s M all K w (θ.act t) (θ.act b) := by
  unfold Reread.apply at q
  split at q
  · cases q; cases es
    rw [List.reverse_nil,applyNil] at ap; cases ap
    exact j.down (Nat.le_add_right _ _)
  · rename_i x xs
    obtain ⟨a',ka,ea,q⟩ := settleAt_ H i.type q
    split at q
    · rename_i k u y B
      have i' := i.one ka ea
      obtain ⟨kd,_⟩ := i'.ty.dom H.closed
      obtain ⟨⟨r,b'⟩,e₁,p₁,q⟩ := runBind.mp q
      have H₁ := H.on ((keep hs n).term _ _ _ _ _ _ p₁)
      have ir := TermIs.at ((reads D full hs n).term _ _ H.made (kd.want.on toNow)) H p₁
      dsimp only at q
      obtain ⟨_,_,e₂,q⟩ := settleAt_ H₁ ir.type q
      obtain ⟨_,_,e₃,q⟩ := settleAt_ H₁ kd.live q
      split at q
      · rename_i e'; cases eq_of_beq e'
        rw [List.mapM_cons] at es
        obtain ⟨wx,ex,es₁⟩ := Option.bind_eq_some_iff.mp es
        obtain ⟨ws',es',e⟩ := Option.bind_eq_some_iff.mp es₁
        cases e
        have ir' := ir.one kd.live (e₂.trans e₃.symm)
        have jx := (h.term H kd.want p₁ S ex).conv (.refl _) (e₃.trans e₂.symm)
        have next := ir'.sub H.closed i'
        have ty : θ.act (Yuta.Term.subst [r] B) = Yuta.Term.subst [θ.act r] (θ.act B) := SigMap.actSub (H.closed θ rfl) ..
        have j' : At s M all (K+m*(cost m+1)) g (θ.act f) (.pi k u (θ.act y) (θ.act B)) := j.conv (.refl _) (by have := ea.symm; unfold Agree at this; rwa [SigMap.act] at this)
        rcases j'.ofPi with ⟨rfl,pr⟩ | ⟨h',ρ',ps,bd,rfl⟩
        · refine h.apply H₁ next q S ?_ es' (g := .proof) (by rw [applyProof] at ap ⊢; exact ap)
          rw [ty]; exact .proof (pr.ofPi (H.good.shut ir.live) (ir'.mean θ rfl))
        · obtain ⟨m,g,rfl,a₁,a₂⟩ := applySplit ap
          have le : cost m ≤ cost (m+1) := costMono (Nat.le_succ m)
          have big : K+m*(cost m+1)+cost (m+1) < K+(m+1)*(cost (m+1)+1) := by
            have : m*(cost m+1) ≤ m*(cost (m+1)+1) := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.add_mul]; omega
          have := j'.app big (H.good.shut ir.live) (ir'.mean θ rfl) (jx.down (by omega)) a₁
          refine h.apply H₁ next q (N := N) (S.down (by omega)) ?_ es' a₂
          rw [ty,SigMap.act]; exact this
      · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p
    · cases q

include D full h in
theorem speakCheck {e a t} (H : Here s M L θ v c) (k : IsTy s (One θ) L a) (q : check hs (n+1) e a v c = .ok (t,d)) {N K ρ w}
    (S : Sees s M all home (K+cost N) θ v ρ) (ev : evalAt all N home ρ e = some w) : At s M all K w (θ.act t) (θ.act a) := by
  unfold Reread.check at q
  obtain ⟨⟨u,b⟩,e₁,p,q⟩ := runBind.mp q
  have H₁ := H.on ((keep hs n).term _ _ _ _ _ _ p)
  have j := h.term H k.want p S ev
  have i := TermIs.at ((reads D full hs n).term _ _ H.made (k.want.on toNow)) H p
  dsimp only at q
  split at q
  · rename_i e'; cases eq_of_beq e'; cases q; exact j
  · obtain ⟨b',_,e₂,q⟩ := settleAt_ H₁ i.type q
    obtain ⟨a',_,e₃,q⟩ := settleAt_ H₁ k.live q
    split at q
    · rename_i e'; cases eq_of_beq e'; cases q
      exact j.conv (.refl _) (e₃.trans e₂.symm)
    · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p

end Surface.Reread
