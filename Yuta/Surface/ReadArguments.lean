import Yuta.Surface.ReadHead

namespace Surface.Reread.Judgement
open UK2 UK3
open OneContext.Moves (Ev)

variable {S : Scope} {L J : String → Prop} {θ η : SigMap} {v : View} {c d : Case}
  {n : Nat} {Γ : Context} {u b a : Expr} {e : Syn}

theorem Value.atType (h : Value S Γ e L θ (u,b))
    (live : In L 0 a) (eq : Agree θ b a) : CheckedBody S Γ e a L θ u :=
  ⟨h.1.conv live (fun _ r => by cases r; exact eq),.conv h.2 (.compute eq)⟩

theorem checkAt (h : Begin S L θ v c) (ty : IsTy S.D.sig (One θ) L a)
    (ih : Run S L θ v c (term n e (some a)) (Value S (inputs θ v.vars) e)) :
    Run S L θ v c (check (n+1) e a) (CheckedBody S (inputs θ v.vars) e a) := by
  rw [check]
  refine ih.bind fun r d J η adv val => ?_
  obtain ⟨u,b⟩ := r
  dsimp only
  have live := ty.live.mono adv.grow.sub
  split
  · rename_i eq
    cases eq_of_beq eq
    exact .pure adv.stage val
  · refine Run.quiet (Quiet.settle _) fun x q => Run.quiet (Quiet.settle _) fun y p => ?_
    split
    · rename_i eq
      cases eq_of_beq eq
      have same : WaitingProof.Common v d b a := ⟨_,q,p⟩
      exact .pure adv.stage (val.atType live (same.agree (adv.begin_ h).localHere.good.fits))
    · exact .failBind

theorem fundamentalCheck (ih : TermRule S n) : CheckRule S (n+1) := by
  intro L θ v c h e a ty
  exact checkAt h ty (ih h e (some a) ty.want)

theorem fundamentalApply (read : TermRule S n) (ih : ApplyRule S n) : ApplyRule S (n+1) := by
  intro L θ v c h p f a xs fn
  rw [Reread.apply.eq_def]
  dsimp only
  cases xs with
  | nil => exact .pure h.toStage ⟨fn,.nil⟩
  | cons x xs =>
    refine Run.quiet (Quiet.settle _) fun r q => ?_
    split
    · rename_i k m X B
      have H := h.localHere
      have eq := settleSame H.good.right.names.closed H.good.right.defs H.good.facts q
      have live := settleIn' (fun k t e => (H.made.known.defs k t e).2.mono H.made.plain)
        H.made.facts q fn.type
      have pi := fn.conv live (fun _ e => by cases e; exact eq)
      have dom := (pi.ty.dom H.closed).1
      refine (read h x (some X) dom.want).bind fun r d J η adv val => ?_
      obtain ⟨u,b⟩ := r
      dsimp only
      refine Run.quiet (Quiet.settle _) fun r₁ q₁ => Run.quiet (Quiet.settle _) fun r₂ q₂ => ?_
      split
      · rename_i same
        cases eq_of_beq same
        have common : WaitingProof.Common v d b X := ⟨_,q₁,q₂⟩
        have start := adv.begin_ h
        have g := start.localHere.good
        obtain ⟨arg,src⟩ := val.atType (dom.live.mono adv.grow.sub) (common.agree g.fits)
        have app := arg.sub start.localHere.closed (pi.on adv.stays)
        have rest := ih start p _ _ xs app
        rw [inputsExt adv.ext H.made.vars,SigMap.actSub g.right.names.closed,List.map_cons,
          List.map_nil,SigMap.act,adv.ext.act fn.live,adv.ext.act live.2] at rest
        unfold Agree at eq
        rw [SigMap.act] at eq
        have j := arg.mean η rfl
        rw [adv.ext.act dom.live] at j src
        refine rest.weaken fun K ξ r pair => ⟨pair.1,?_⟩
        exact .cons (.compute eq) src (fun _ => ⟨g.shut arg.live,j⟩) pair.2
      · exact .failBind
    · exact .wrong

#print axioms checkAt
#print axioms fundamentalCheck
#print axioms fundamentalApply
end Surface.Reread.Judgement
