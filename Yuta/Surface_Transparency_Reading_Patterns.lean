import Yuta.Surface_Transparency_Reading_Data

namespace Surface.Reread.Reduce
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Declared)
open Yuta.Admission.Moves (Ev SameTypes)
variable {D : Language} {θ : SigMap} {v : View} {L : String → Prop} {hs : Hints}

theorem retypePatterns {ps xs seen bs cs out} (h : Patterns D [] ps xs seen bs out)
    (e : SameTypes cs bs) : Patterns D [] ps xs seen cs out := by
  induction ps generalizing xs seen bs cs out with
  | nil => cases h; cases cs <;> cases e; exact .nil
  | cons p ps ih =>
    cases h with
    | cons a b =>
      cases cs with
      | nil => cases e
      | cons =>
        cases e with
        | cons eq rest => exact .cons (.conv (.compute (.refl _)) (.compute (eq.at_ _)) a) (ih b rest)
    | missHead a =>
      cases cs with
      | nil => cases e
      | cons =>
        cases e with
        | cons eq _ => exact .missHead (.conv (.compute (.refl _)) (.compute (eq.at_ _)) a)

structure PatternsAt (D : Language) (hs : Hints) (n : Nat) : Prop where
  one : ∀ {θ v L c d q₀ x a r}, Here D.sig D.marks L θ v c → Is D.sig (One θ) L x a →
    bindPat hs n q₀ x a v c = .ok (r,d) →
    Pattern D [] q₀ (θ.act x) (θ.act a) (r.map (inputs θ))
  many : ∀ {θ v L c d k qs xs fs seen r}, Here D.sig D.marks L θ v c →
    IsTele D.sig (One θ) L seen (fs.map (Field.binding k)) →
    AreVals D.sig (One θ) L seen (fs.map (Field.binding k)) xs → qs.length = xs.length →
    bindAll hs n k qs xs fs seen v c = .ok (r,d) →
    Patterns D [] qs (xs.map θ.act) (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder)
      (r.map (inputs θ))

variable {c d : Case} {n : Nat} (h : PatternsAt D hs n)
include h

theorem extractMany {k qs xs fs seen r} (H : Here D.sig D.marks L θ v c)
    (t : IsTele D.sig (One θ) L seen (fs.map (Field.binding k)))
    (a : AreVals D.sig (One θ) L seen (fs.map (Field.binding k)) xs)
    (len : qs.length = xs.length) (q : bindAll hs (n+1) k qs xs fs seen v c = .ok (r,d)) :
    Patterns D [] qs (xs.map θ.act) (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder)
      (r.map (inputs θ)) := by
  unfold Reread.bindAll at q
  split at q
  · rename_i p qs x xs f fs
    rw [List.map_cons] at t a
    have j := a.head H.closed t
    obtain ⟨r₁,e₁,p₁,q₁⟩ := runBind.mp q
    have H₁ := H.on ((keep hs n).bindPat _ _ _ _ _ _ _ p₁)
    have first := h.one H j p₁
    rw [actHead (H.closed θ rfl)] at first
    cases r₁ with
    | none => cases q₁; exact .missHead first
    | some here =>
      obtain ⟨r₂,e₂,p₂,q₂⟩ := runBind.mp q₁
      have rest := h.many H₁ (t.tail H.closed j) a.tail (by simpa using len) p₂
      cases r₂ with
      | none => cases q₂; exact .cons first rest
      | some more =>
        cases q₂
        simp only [Option.map_some,Judgement.inputs,List.map_append]
        exact .cons first rest
  · rename_i no
    cases q
    have len' := a.length (θ := θ) rfl
    simp only [List.length_map] at len'
    cases qs with
    | nil =>
      obtain rfl : xs = [] := List.length_eq_zero_iff.mp len.symm
      obtain rfl : fs = [] := List.length_eq_zero_iff.mp len'.symm
      exact .nil
    | cons p qs =>
      cases xs with
      | nil => cases len
      | cons x xs =>
        cases fs with
        | nil => cases len'
        | cons f fs => exact (no _ _ _ _ _ _ rfl rfl rfl).elim

theorem extractPattern (decl : Declared D.sig) (full : D.sig.holes = [])
    {q₀ x a r} (H : Here D.sig D.marks L θ v c) (j : Is D.sig (One θ) L x a)
    (q : bindPat hs (n+1) q₀ x a v c = .ok (r,d)) :
    Pattern D [] q₀ (θ.act x) (θ.act a) (r.map (inputs θ)) := by
  unfold Reread.bindPat at q
  split at q
  · cases q; exact .wild
  · cases q; exact .var
  · rename_i p l r₀
    obtain ⟨a',ka,ea,q⟩ := settleAt_ H j.type q
    have j' := j.one ka ea
    split at q
    · rename_i m₁ m₂ A B
      obtain ⟨x',kx,ex,q⟩ := settleAt_ H j.live q
      split at q
      · rename_i S x₁ x₂
        have jx := j'.even kx fun _ e => e ▸ ex
        obtain ⟨j₁,j₂⟩ := jx.parts H.closed
        rw [agreeEv,SigMap.act.eq_def θ (.pack ..)] at ex
        rw [agreeEv,SigMap.act.eq_def θ (.sigma ..)] at ea
        refine .conv (.compute ex) (.compute ea) ?_
        obtain ⟨r₁,e₁,p₁,q₁⟩ := runBind.mp q
        have H₁ := H.on ((keep hs n).bindPat _ _ _ _ _ _ _ p₁)
        have first := h.one H j₁ p₁
        cases r₁ with
        | none => cases q₁; exact .pairMiss first
        | some here =>
          obtain ⟨r₂,e₂,p₂,q₂⟩ := runBind.mp q₁
          have rest := h.one H₁ j₂ p₂
          rw [SigMap.actSub (H.closed θ rfl)] at rest
          have mem : Member D [] (θ.act x₁) (θ.act A) := fun _ => ⟨H.good.shut j₁.live,j₁.mean θ rfl⟩
          cases r₂ with
          | none => cases q₂; exact .pair mem first rest
          | some more =>
            cases q₂
            simp only [Option.map_some,Judgement.inputs,List.map_append]
            exact .pair mem first rest
      · obtain ⟨_,_,_,q⟩ := runBind.mp q; cases q
    · cases q
  · rename_i p cn args
    obtain ⟨a',ka,ea,q⟩ := settleAt_ H j.type q
    have j' := j.one ka ea
    split at q
    · rename_i k ix
      split at q
      · rename_i eq
        split at q
        · rename_i tag
          simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at tag
          obtain ⟨rfl,rfl⟩ := tag
          obtain ⟨_,_,fam,q⟩ := looksAt (Quiet.ofE _) (getAt q)
          obtain ⟨b,lookup⟩ := familyOf fam
          obtain ⟨u,_,_,q⟩ := settleAt_ H j.live q
          split at q
          · have res : some [] = r := congrArg Prod.fst (Except.ok.inj q)
            subst r
            rw [agreeEv,actFam] at ea
            have mark := H.marked.eq k _ eq lookup
            exact .conv (.compute (.refl _)) (.compute ea) (.refl mark.1 mark.2)
          · cases q
        · cases q
      have q := readAt q
      cases hi : v.w.instOf k ix with
      | none => rw [show World.instOf v.w k ix = none from hi] at q; cases q
      | some inst =>
        rw [show World.instOf v.w k ix = some inst from hi] at q
        dsimp only at q
        obtain ⟨mi,rfl⟩ := instAt hi
        cases tag : inst.ctors.find? (·.1 == cn) with
        | none => rw [tag] at q; cases q
        | some p₀ =>
          obtain ⟨x₁,t₁⟩ := p₀
          rw [tag] at q
          dsimp only at q
          have shown := tagShown H.made mi tag
          have mine : (cn,t₁) ∈ inst.ctors := by
            have := List.find?_some tag
            cases eq_of_beq this; exact List.mem_of_find?_eq_some tag
          obtain ⟨x',kx,ex,q⟩ := settleAt_ H j.live q
          split at q
          · rename_i k' i xs
            have jx := j'.even kx fun _ e => e ▸ ex
            obtain ⟨⟨b,f⟩,at_⟩ : ∃ p, c.env.families.lookup inst.family = some p := H.marked.known _ mi
            obtain ⟨key,x₀,m₀⟩ := tagInfo decl full H jx hi shown at_
            rw [agreeEv,actIntro,key] at ex
            rw [agreeEv,actFam] at ea
            refine .conv (.compute ex) (.compute ea) ?_
            obtain ⟨g',S⟩ := H.good.right.tables _ _ _ at_
            split at q
            · rename_i ne
              cases q
              refine .miss (H.marked.data _ mi) ?_
              intro d mc e
              cases H.marked.same _ mi _ _ _ m₀ mc
              subst e
              simp [H.marked.once _ mi _ _ _ m₀ mine] at ne
            · rename_i ne
              have q₉ := getAt q
              simp only [bne_iff_ne,ne_eq,Decidable.not_not] at ne
              subst ne
              obtain ⟨f',_,qf,q⟩ := looksAt (Quiet.ofE _) q₉
              obtain ⟨b',at'⟩ := familyOf qf
              cases at_.symm.trans at'
              cases hr : f.rows[i]? with
              | none => rw [hr] at q; cases q
              | some row' =>
                rw [hr] at q
                dsimp only at q
                split at q
                · rename_i len
                  simp only [Bool.and_eq_true,beq_iff_eq] at len
                  obtain ⟨_,rg,fe,_⟩ := S.tag shown hr
                  have t := rowTele decl full (P := One θ) H.made at_ shown hr
                  have ps := h.many H (t.on H.toOne)
                    (AreVals.on t (fieldsOf decl full at_ shown hr (jx.on toNow)) H.toOne) len.1 q
                  exact .con S.found rg (S.size shown)
                    ((H.good.right.names.closed.alike _ _ key).trans (S.size shown))
                    (H.marked.data _ mi) (fun _ => H.marked.same _ mi _ _ _ mine)
                    (retypePatterns ps fe)
                · obtain ⟨_,_,p,_⟩ := runBind.mp q; cases p
          · cases q
    · cases q

omit h in
theorem extractPatterns (decl : Declared D.sig) (full : D.sig.holes = []) :
    ∀ n, PatternsAt D hs n
  | 0 => ⟨by intros; contradiction,by intros; contradiction⟩
  | n+1 => ⟨extractPattern (extractPatterns decl full n) decl full,
    extractMany (extractPatterns decl full n)⟩

#print axioms extractPatterns
end Surface.Reread.Reduce
