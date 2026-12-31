import Yuta.Surface.Transparency.Reading.Names

namespace Surface.Reread.Reduce
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Declared)
variable {D : Language} {θ : SigMap} {v : View} {L : String → Prop} {hs : Hints}
  (decl : Declared D.sig) (full : D.sig.holes = [])
include decl full

theorem extractArms {n c d p same x a split want arms t b}
    (scope : Resolves D θ v) (H : Here D.sig D.marks L θ v c)
    (vs : Vars D.sig (One θ) L same) (j : Is D.sig (One θ) L x a)
    (w : Wants D.sig (One θ) L want)
    (q : armsOf hs n p same x a split want arms v c = .ok ((t,b),d))
    (child : ∀ arm ∈ arms, Broad D hs arm.2) :
    ∃ Δ e, Arm D [] (θ.act x) (θ.act a) arms Δ e ∧
      Reads D [] (Δ ++ inputs θ same ++ inputs θ v.vars) e (θ.act t) (θ.act b) := by
  induction n generalizing c arms with
  | zero => cases q
  | succ n ih =>
    unfold Reread.armsOf at q
    dsimp only at q
    split at q
    · rename_i q₀ body arms
      obtain ⟨r,e₁,p₁,q₁⟩ := runBind.mp q
      have H₁ := H.on ((keep hs n).bindPat _ _ _ _ _ _ _ p₁)
      have first := (extractPatterns decl full n).one H j p₁
      cases r with
      | none =>
        obtain ⟨Δ,e,k,r⟩ := ih H₁ q₁ (fun a i => child a (.tail _ i))
        exact ⟨Δ,e,.skip first k,r⟩
      | some vars =>
        refine ⟨_,body,.hit first,?_⟩
        have go : Reread.within (vars ++ same) (term hs n body want) v e₁ = .ok ((t,b),d) →
            Reads D [] (inputs θ vars ++ inputs θ same ++ inputs θ v.vars) body (θ.act t) (θ.act b) := by
          intro ok
          have typed := H.pattern decl full j p₁
          have step := H₁.within (typed.append vs)
          have rule := child _ (.head _) (v := {v with vars := (vars ++ same) ++ v.vars})
            (θ := θ) (L := L) scope step w ok
          simpa only [Judgement.inputs,List.map_append] using rule
        dsimp only at q₁
        rcases iteRun q₁ with q₁ | q₁
        · obtain ⟨a',ka,ea,q₂⟩ := settleAt_ H₁ j.type q₁
          split at q₂
          · obtain ⟨x',kx,ex,q₃⟩ := settleAt_ H₁ j.live q₂
            rcases iteRun q₃ with q₃ | q₃
            · obtain ⟨_,_,p,_⟩ := runBind.mp q₃; exact (openNot p).elim
            · exact go q₃
          · exact go q₂
        · exact go q₁
    · obtain ⟨a',ka,ea,q⟩ := settleAt_ H j.type q
      exfalso
      split at q
      · obtain ⟨_,_,_,q⟩ := runBind.mp (readAt q)
        rcases iteRun q with q | q
        · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p
        · cases q
      · cases q

theorem allCases {p x eq arms}
    (scrut : Broad D hs x) (children : ∀ arm ∈ arms, Broad D hs arm.2) :
    Broad D hs (.cases p x eq arms) := by
  intro v θ L scope n c d want t a H w q
  obtain _|n := n
  · cases q
  unfold term at q
  dsimp only at q
  obtain ⟨⟨t₁,a₁⟩,e₁,p₁,q₁⟩ := runBind.mp q
  have H₁ := H.on ((keep hs n).term _ _ _ _ _ _ p₁)
  have j := typedTerm decl full H .none p₁
  have J := scrut scope H .none p₁
  dsimp only at q₁
  split at q₁
  · rename_i e'
    cases eq_of_beq e'
    obtain ⟨Δ,e,k,r⟩ := extractArms decl full scope H₁ (fun _ i => by cases i) j w q₁ children
    exact .cases J k .none r
  · rename_i e'
    obtain ⟨t₂,kt,et,q₂⟩ := settleAt_ H₁ j.live q₁
    obtain ⟨a₂,ka,ea,q₃⟩ := settleAt_ H₁ j.type q₂
    obtain ⟨⟨k,ix⟩,p₂,_,q₄⟩ := looksAt (equalityLooks _ _) q₃
    have j' := (j.even kt fun _ e => e ▸ et).one ka ea
    obtain ⟨_,ek,⟨⟨b,f⟩,at_⟩,k'⟩ := equalityIs decl full (P := One θ) H₁.made (j'.ty.on toNow) p₂
    have rr := (eqRefl decl full H₁.made at_ ek (k' _ _ (j'.on toNow) (j'.on toNow))).on H₁.toOne
    obtain ⟨Δ,e,arm,r⟩ := extractArms decl full scope H₁ (oneVar rr) j w q₄ children
    simp only [Judgement.inputs,List.map_cons,List.map_nil,actIntro,actFam,List.map_append,← List.append_assoc] at r
    exact .cases J arm (.named (by simpa using e') (H₁.marked.eq k _ ek at_).1) r

#print axioms allCases
end Surface.Reread.Reduce
