import Yuta.Surface_SpokenLambda
import Tests.SourceProof.Here

namespace Surface.Reread
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Sig Declared)
open Yuta.Admission.Moves (El Ev Shut)
open Meaning (evalAt applyAt)

variable {s : Sig} {M : Marks} {L : String → Prop} {θ : SigMap} {v : View} {c d : Case}
  {readBody : Expr → R Expr} {p : Pos} {a t : Expr} {ps : List Param}

variable (D : Declared s) (full : s.holes = [])
include D full
variable {hs : Hints} {n : Nat} {all : List Spec} {home : String} (h : Speaks s M all home hs n)
include h

theorem speakRepresented {body g} (H : Here s M L θ v c) (k : IsTy s (One θ) L g)
    (kt : In L 0 t) (rep : Represents (check hs n body) p v c ps g t) :
    (ps = [] → ∀ {N K ρ w}, Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ body = some w → At s M all K w (θ.act t) (θ.act g)) ∧
    (ps ≠ [] → ∀ {K ρ}, Sees s M all home K θ v ρ → At s M all K (.fn home ρ (ps.map Surface.Param.name) body) (θ.act t) (θ.act g)) := by
  have checks : ChecksBody s (check hs n body) := fun m j => (reads D full hs n).check _ _ m j
  induction ps generalizing L θ v c g t with
  | nil =>
    refine ⟨?_,fun ne => (ne rfl).elim⟩
    intro _ N K ρ w S ev
    obtain ⟨e,r,d,J,η,H',sub,ext,q,meets⟩ := rep.result D full checks H k kt
    have k' : IsTy s (One η) J g :=
      ⟨k.live.mono sub,fun _ eq => by cases eq; rw [ext.act k.live]; exact k.mean θ rfl⟩
    have j := h.check H' k' q (S.on H ext) ev
    rw [ext.act k.live] at j
    exact j.meets meets
  | cons x xs inner =>
    refine ⟨fun eq => (by cases eq),?_⟩
    intro _ K ρ S
    obtain ⟨k₁,m₁,X,B,b,run,child,act⟩ := rep.step checks H kt
    have i : TypedSub s L θ v c := ⟨H.made,H.good⟩
    obtain ⟨eg,step⟩ := i.domain k.live run
    have kp := settleIn' (fun k t j => (H.made.known.defs k t j).2.mono H.made.plain) H.made.prepared.scoped run k.live
    refine At.conv ?_ (.refl _) eg
    rw [At.eq]
    refine .fn (.refl _) fun {k' m' X' B'} e J N lt w u r sh j wj ap => ?_
    obtain ⟨eX,eB⟩ := e.ofPi
    have j' := j.conv eX.symm
    have wj' := wj.conv (.refl _) eX
    obtain ⟨i',kb,tB⟩ := step x.name u sh j'
    obtain ⟨live,beta⟩ := act u sh i'.made kb
    have ext := extSet H.made θ u
    have at_ : (SigMap.set θ (freshName c.next) u).act (.global (freshName c.next)) = u := by rw [SigMap.act,setHere]
    have H' := (H.more kp.1 sh j').bind x.name (u := .global (freshName c.next)) (a := X)
      (.inr rfl) (kp.1.mono fun _ => .inl) (by rw [at_,ext.act kp.1]; exact j')
    have S' := ((S.down (Nat.le_of_lt lt)).on H ext).within (ρ' := [(x.name,w)])
      (vars := [(x.name,.global (freshName c.next),X)]) (.cons (by rw [at_,ext.act kp.1]; exact wj') .nil)
    have ih := inner H' ⟨kb,fun _ eq => by cases eq; rw [tB]; exact ((k.mean θ rfl).conv eg).ofPi.2 _ j'⟩ live child
    have done : At s M all J r ((SigMap.set θ (freshName c.next) u).act b) ((SigMap.set θ (freshName c.next) u).act (Yuta.Term.subst [.global (freshName c.next)] B)) := by
      cases N with
      | zero => simp [applyAt] at ap
      | succ N =>
        have le : cost N ≤ cost (N+1) := costMono (Nat.le_succ N)
        rw [applyAt.eq_def] at ap
        dsimp only at ap
        split at ap
        · rename_i e; cases e
        · rename_i e
          obtain ⟨g₂,p,q⟩ := Option.bind_eq_some_iff.mp ap
          rw [applyNil] at q; cases q
          rw [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at e
          obtain ⟨e',e₀⟩ := e
          rw [← e'] at p
          exact ih.1 e₀ (N := N) (S'.down (by omega)) p
        · rename_i e
          rename_i no
          rw [List.map_cons,List.cons.injEq] at e
          obtain ⟨e',e₀⟩ := e
          rw [applyNil] at ap; cases ap
          rw [← e',← e₀]
          exact ih.2 (fun e₁ => no (by rw [← e₀,e₁]; rfl)) (S'.down (by omega : J ≤ _))
    refine done.conv beta ?_
    rw [tB]; exact (eB.inst (.refl _)).symm

theorem speakLambda {body g b} (H : Here s M L θ v c) (k : IsTy s (One θ) L g)
    (q : Hints.lambda hs p ps body g (check hs n body) v c = .ok ((t,b),d)) :
    (ps = [] → ∀ {N K ρ w}, Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ body = some w → At s M all K w (θ.act t) (θ.act g)) ∧
    (ps ≠ [] → ∀ {K ρ}, Sees s M all home K θ v ρ → At s M all K (.fn home ρ (ps.map Surface.Param.name) body) (θ.act t) (θ.act g)) := by
  obtain ⟨kt,rep⟩ := represents (s := s) (fun m j => (reads D full hs n).check _ _ m j) H k.live q
  exact speakRepresented D full h H k kt rep

#print axioms speakLambda
end Surface.Reread
