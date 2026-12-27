import Yuta.Surface.ReadClosures

namespace Surface.Reread.Judgement
open UK2 UK3
open Derivation (atSplit)

variable {S : Scope} {L J : String → Prop} {θ η : SigMap} {v : View} {c d : Case}
  {n : Nat} {α β : Type} {P : Post α} {Q : Post β} {x : R α}

theorem Advance.pull (a : Advance S L θ c J η d) {out : Except Stop (α × Case)}
    (h : Outcome S J η d P out) : Outcome S L θ c P out := by
  cases out with
  | ok r =>
    obtain ⟨r,e⟩ := r
    obtain ⟨K,ξ,b,res⟩ := h
    exact ⟨_,_,a.trans b,res⟩
  | error e =>
    cases e with
    | open_ =>
      obtain ⟨f,K,ξ,same,sub,ext,rest⟩ := h
      have eq : atSplit d = atSplit c := by
        unfold atSplit; rw [a.grow.fams,a.grow.parts,a.grow.facts]
      exact ⟨f,K,ξ,same.trans eq,fun _ i => sub _ (a.grow.sub _ i),a.ext.trans ext a.grow.sub,rest⟩
    | _ => exact h

theorem Run.bindRun {α β : Type} {x : R α} {f : α → R β} {P Q}
    (h : Run S L θ v c x P)
    (next : ∀ r {d J η}, x v c = .ok (r,d) → Advance S L θ c J η d →
      P J η r → Run S J η v d (f r) Q) :
    Run S L θ v c (x >>= f) Q := by
  change Outcome _ _ _ _ _ (Except.bind (x v c) fun p => f p.1 v p.2)
  unfold Run at h
  cases q : x v c with
  | error e => rw [q] at h; cases e <;> exact h
  | ok p =>
    obtain ⟨r,d⟩ := p
    rw [q] at h
    obtain ⟨_,_,a,k⟩ := h
    exact a.pull (next r q a k)

theorem Run.bind {f : α → R β} (h : Run S L θ v c x P)
    (next : ∀ r {d J η}, Advance S L θ c J η d → P J η r → Run S J η v d (f r) Q) :
    Run S L θ v c (x >>= f) Q :=
  h.bindRun fun r _ _ _ _ adv p => next r adv p

theorem Run.quiet {f : α → R β} {A} (h : Quiet x A)
    (next : ∀ r, A v c r → Run S L θ v c (f r) Q) : Run S L θ v c (x >>= f) Q := by
  change Outcome _ _ _ _ _ (Except.bind (x v c) fun p => f p.1 v p.2)
  cases q : x v c with
  | error e => obtain ⟨_,rfl⟩ := (h v c).2 _ q; exact True.intro
  | ok p =>
    obtain ⟨r,d⟩ := p
    obtain ⟨rfl,k⟩ := (h v c).1 _ _ q
    exact next r k

theorem Run.pure (h : Stage S L θ c) {r} (k : P L θ r) :
    Run S L θ v c (pure r) P := ⟨_,_,.refl h,k⟩
theorem Run.wrong {p msg} : Run S L θ v c (Reread.wrong p msg) P := True.intro
theorem Run.failBind {p msg} {f : α → R β} :
    Run S L θ v c (Reread.wrong p msg >>= f) Q := True.intro

theorem Run.weaken {T : Post α} (h : Run S L θ v c x P)
    (k : ∀ J η r, P J η r → T J η r) : Run S L θ v c x T := by
  unfold Run at *
  cases q : x v c with
  | error e => rw [q] at h; cases e <;> exact h
  | ok p =>
    obtain ⟨r,d⟩ := p
    rw [q] at h
    obtain ⟨J,η,a,b⟩ := h
    exact ⟨J,η,a,k J η r b⟩

theorem Run.attempt (b : Stage S L θ c) (h : Run S L θ v c x P) :
    Run S L θ v c (Reread.attempt x) (fun J η r => ∀ t ∈ r.toList, P J η t) := by
  unfold Run at *
  rw [runAttempt]
  cases q : x v c <;> rw [q] at h
  · rename_i e
    cases e with
    | wrong => exact ⟨_,_,.refl b,fun _ i => by cases i⟩
    | _ => exact h
  · rename_i p
    obtain ⟨r,d⟩ := p
    obtain ⟨J,η,a,m⟩ := h
    exact ⟨_,_,a,fun _ i => by cases List.mem_singleton.mp i; exact m⟩

theorem Run.fitting {f : α → R β} (stable : ∀ {L θ c J η d r},
    Advance S L θ c J η d → Q L θ r → Q J η r) :
    ∀ {xs : List α} {L θ c}, Begin S L θ v c →
      (∀ a ∈ xs, ∀ {J η d}, Advance S L θ c J η d → Run S J η v d (f a) Q) →
      Run S L θ v c (Reread.fitting xs f) (fun J η rs => ∀ r ∈ rs, Q J η r)
  | [],_,_,_,h,_ => by rw [Reread.fitting]; exact .pure h.toStage (fun _ i => by cases i)
  | a::xs,_,_,_,h,each => by
    rw [Reread.fitting]
    refine (Run.attempt h.toStage (each a (.head _) (.refl h.toStage))).bind fun r _ _ _ adv p => ?_
    refine (Run.fitting (xs := xs) stable (adv.begin_ h)
      (fun _ i {_ _ _} adv' => each _ (.tail _ i) (adv.trans adv'))).bind fun rs _ _ _ more ps => ?_
    exact .pure more.stage fun t i => (List.mem_append.mp i).elim
      (fun j => stable more (p t j)) (ps t)

theorem Selected.stable {Γ name xs r} (a : Advance S L θ c J η d)
    (m : Selected S Γ name xs L θ r) : Selected S Γ name xs J η r := by
  obtain ⟨t,A,nm,j,args⟩ := m
  refine ⟨t,A,nm,j.on a.stays,?_⟩
  rw [a.ext.act j.live,a.ext.act j.type]; exact args


theorem fundamentalFunction (h : Begin S L θ v c) (p x ts xs want)
    (ih : ∀ {f J η d}, Names v x f → Advance S L θ c J η d → Begin S J η v d →
      Is S.D.sig (One η) J (.global f.key) f.ty →
      Run S J η v d (apply n p (.global f.key) f.ty xs)
        (Spine S (inputs η v.vars) (η.act (.global f.key)) (η.act f.ty) xs)) :
    Run S L θ v c (function (n+1) p x ts xs want) (Selected S (inputs θ v.vars) x xs) := by
  have call : ∀ {f J η d}, Names v x f → Advance S L θ c J η d →
      Run S J η v d (apply n p (.global f.key) f.ty xs) (Selected S (inputs θ v.vars) x xs) := by
    intro f J η d nm adv
    have hv := adv.begin_ h
    have root : Names S.root x f := by rw [h.view] at nm; exact nm
    have named := nm
    obtain ⟨_,_,key,e,_,i,st,_⟩ := nm
    obtain ⟨plain,live⟩ := hv.localHere.made.known.fns key e f i st
    have arg : Is S.D.sig (One η) J (.global f.key) f.ty :=
      ⟨hv.localHere.made.plain _ plain,live.mono hv.localHere.made.plain,fun _ q => by
        cases q; rw [SigMap.act]; exact hv.localHere.good.right.fns key e f i st⟩
    have read := ih named adv hv arg
    rw [inputsExt adv.ext h.localHere.made.vars] at read
    exact read.weaken (fun _ _ _ val => ⟨_,_,(adv.stage.names x f root).2,val⟩)
  unfold Reread.function
  split
  · exact .wrong
  refine Run.quiet Quiet.read fun w e => ?_
  subst w
  dsimp only
  split
  · rename_i m decl own
    split
    · rename_i mono
      split
      · rename_i f done
        obtain ⟨_,entry,rfl,i,st⟩ := doneIn done
        exact call ⟨m,decl,_,entry,own,i,st,by rw [ite_eq_left mono]⟩ (.refl h.toStage)
      · exact .failBind
    · rename_i poly
      refine Run.quiet (Looks.mapM (fun t => (refOfLooks _ _).bind fun _ => ?_) _)
        fun given _ => ?_
      · split
        · exact .pure _
        · exact .wrong
      refine (Run.fitting (Q := Selected S (inputs θ v.vars) x xs)
        (fun a => Selected.stable a) h ?_).bind fun fits _ _ _ a vals => ?_
      · intro f i J η d adv
        obtain ⟨key,mem,done⟩ := List.mem_filterMap.mp i
        obtain ⟨⟨k,e⟩,_,which⟩ := List.mem_filterMap.mp mem
        obtain ⟨_,entry,rfl,mi,st⟩ := doneIn done
        dsimp only at which
        split at which
        · rename_i cond
          cases which
          have nm : Names v x f := ⟨m,decl,_,entry,own,mi,st,by
            rw [ite_eq_right poly]; exact (Bool.and_eq_true _ _ ▸ cond).1⟩
          refine (call nm adv).bind fun r _ _ _ step arg => ?_
          cases r
          dsimp only
          split
          · refine Run.quiet (Quiet.settle _) fun _ _ =>
              Run.quiet (Quiet.settle _) fun _ _ => ?_
            split
            · exact .pure step.stage arg
            · exact .failBind
          · exact .pure step.stage arg
        · contradiction
      · refine Run.quiet (distinctIn _ _) fun rs sub => ?_
        split
        · exact .pure a.stage (vals _ ((sub _ (.head _)).resolve_right (by simp)))
        · exact .wrong
        · exact .wrong
  · exact .wrong

#print axioms fundamentalFunction

end Surface.Reread.Judgement
