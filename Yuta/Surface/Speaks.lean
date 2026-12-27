import Yuta.Surface.Keeps
import Yuta.Surface.Compared
import Yuta.Surface.Here

/-! **What is read is what the source says.** Where the reading of a source
term ends without a function that waits, every value that the source gives is
what the term that was read says. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Many (erase)
open OneContext.Moves (Even El Ty Vals Shut Ev Tells)
open Meaning (evalAt applyAt)

variable {s : Sig} {M : Marks} {all : List Module} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case}

variable (D : Declared s) (full : s.holes = []) {n : Nat} (h : Speaks s M all home n)

include D full h in
theorem speakApply {p f a xs t b} (H : Here s M L θ v c) (i : Is s (One θ) L f a) (q : apply (n+1) p f a xs v c = .ok ((t,b),d)) (z : d.waiting = []) {N m K ρ g ws w}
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
      obtain ⟨⟨r,b'⟩,e₁,p₁,q,z₁⟩ := steps q z fun _ => by follows n
      have H₁ := H.on ((keep n).term _ _ _ _ _ _ p₁) z₁
      have ir := TermIs.at ((reads D full n).term _ _ H.made (kd.want.on toNow)) H p₁ z₁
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
        have jx := (h.term H kd.want p₁ z₁ S ex).conv (.refl _) (e₃.trans e₂.symm)
        have next := ir'.sub H.closed i'
        have ty : θ.act (UK2.subst [r] B) = UK2.subst [θ.act r] (θ.act B) := SigMap.actSub (H.closed θ rfl) ..
        have j' : At s M all (K+m*(cost m+1)) g (θ.act f) (.pi k u (θ.act y) (θ.act B)) := j.conv (.refl _) (by have := ea.symm; unfold Agree at this; rwa [SigMap.act] at this)
        rcases j'.ofPi with ⟨rfl,pr⟩ | ⟨h',ρ',ps,bd,rfl⟩
        · refine h.apply H₁ next q z S ?_ es' (g := .proof) (by rw [applyProof] at ap ⊢; exact ap)
          rw [ty]; exact .proof (pr.ofPi (H.good.shut ir.live) (ir'.mean θ rfl))
        · obtain ⟨m,g,rfl,a₁,a₂⟩ := applySplit ap
          have le : cost m ≤ cost (m+1) := costMono (Nat.le_succ m)
          have big : K+m*(cost m+1)+cost (m+1) < K+(m+1)*(cost (m+1)+1) := by
            have : m*(cost m+1) ≤ m*(cost (m+1)+1) := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.add_mul]; omega
          have := j'.app big (H.good.shut ir.live) (ir'.mean θ rfl) (jx.down (by omega)) a₁
          refine h.apply H₁ next q z (N := N) (S.down (by omega)) ?_ es' a₂
          rw [ty,SigMap.act]; exact this
      · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p
    · cases q

include D full h in
theorem speakCheck {e a t} (H : Here s M L θ v c) (k : IsTy s (One θ) L a) (q : check (n+1) e a v c = .ok (t,d)) (z : d.waiting = []) {N K ρ w}
    (S : Sees s M all home (K+cost N) θ v ρ) (ev : evalAt all N home ρ e = some w) : At s M all K w (θ.act t) (θ.act a) := by
  unfold Reread.check at q
  obtain ⟨⟨u,b⟩,e₁,p,q,z₁⟩ := steps q z fun _ => by follows n
  have H₁ := H.on ((keep n).term _ _ _ _ _ _ p) z₁
  have j := h.term H k.want p z₁ S ev
  have i := TermIs.at ((reads D full n).term _ _ H.made (k.want.on toNow)) H p z₁
  dsimp only at q
  split at q
  · rename_i e'; cases eq_of_beq e'; cases q; exact j
  · obtain ⟨b',_,e₂,q⟩ := settleAt_ H₁ i.type q
    obtain ⟨a',_,e₃,q⟩ := settleAt_ H₁ k.live q
    split at q
    · rename_i e'; cases eq_of_beq e'; cases q
      exact j.conv (.refl _) (e₃.trans e₂.symm)
    · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p

include D full h in
theorem speakLambda {p ps body g t a} (H : Here s M L θ v c) (k : IsTy s (One θ) L g) (q : lambda (n+1) p ps body g v c = .ok ((t,a),d)) (z : d.waiting = []) :
    (ps = [] → ∀ {N K ρ w}, Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ body = some w → At s M all K w (θ.act t) (θ.act g)) ∧
    (ps ≠ [] → ∀ {K ρ}, Sees s M all home K θ v ρ → At s M all K (.fn home ρ (ps.map Meaning.paramName) body) (θ.act t) (θ.act g)) := by
  refine speakLambdaWithClear h ?_ H k q z
  intro L' η u e out p' ps' b g' t' a' Hu kg ok clear
  obtain ⟨J,ξ,gr,_,_,kt,_⟩ := Says.atWithTable
    ((reads D full n).lambda _ _ _ _ Hu.made (kg.on toNow)) Hu ok
  refine ⟨(inStill kt.1 clear).mono (fun _ l => (gr.new _ l.1).resolve_right l.2),?_⟩
  by_cases empty : out.waiting = []
  · exact h.lambda Hu kg ok empty
  · -- The body may register a function which its result does not mention.
    unfold Clear at clear
end Surface.Reread
