import Yuta.Surface.Selected

namespace Surface.Reread
open UK2 UK3 Judgement
open _root_.Param (Sig Declared)
open OneContext.Moves (El Ev Shut)
open Meaning (evalAt applyAt)

variable {s : Sig} {M : Marks} {L : String → Prop} {θ : SigMap} {v : View} {c d : Case}
  {readBody : Expr → R Expr} {p : Pos} {a t : Expr} {ps : List Param}

/-- At every binder, either a direct reading remains or a checked
candidate has already been supplied with the preceding arguments. -/
def Represents (readBody : Expr → R Expr) (p : Pos) (v : View) (c : Case)
    (ps : List Param) (a t : Expr) :=
  (∃ d, Hints.direct readBody p ps a v c = .ok (t,d)) ∨
  ∃ base f args, v.w = base.w ∧ v.bodies = base.bodies ∧ t = apps f args.reverse ∧
    Hints.Below base readBody f v c ps a args

theorem represents {hs body b} (h : ChecksBody s readBody)
    (H : Here s M L θ v c) (k : In L 0 a)
    (q : Hints.lambda hs p ps body a readBody v c = .ok ((t,b),d)) :
    In L 0 t ∧ Represents readBody p v c ps a t := by
  obtain ⟨_,_,run⟩ := Hints.lambda_sound hs q
  rcases run with ⟨d,ok⟩ | ⟨j,ls,_,ok,tests⟩
  · exact ⟨directLive h.live H.made k ok,.inl ⟨_,ok⟩⟩
  · exact ⟨j.1 _ H.made,.inr ⟨v,t,[],rfl,rfl,rfl,Hints.under_cover ok tests⟩⟩

theorem Represents.step {x : Param} (h : ChecksBody s readBody)
    (rep : Represents readBody p v c (x::ps) a t) (H : Here s M L θ v c) (kt : In L 0 t) :
    ∃ k m b e y, settleIn v.w.defs c.facts a = .ok (.pi k m b e) ∧
      Represents readBody p {v with vars := (x.name,.global (freshName c.next),b)::v.vars}
        (c.more b) ps (subst [.global (freshName c.next)] e) y ∧
      ∀ u, Shut u → Made (More L c) {v with vars := (x.name,.global (freshName c.next),b)::v.vars} (c.more b) →
        In (More L c) 0 (subst [.global (freshName c.next)] e) →
        In (More L c) 0 y ∧ Ev (.app (θ.act t) u) ((SigMap.set θ (freshName c.next) u).act y) := by
  rcases rep with ⟨d,ok⟩ | ⟨base,f,args,w,bod,rfl,tree⟩
  · obtain ⟨k,m,b,e,y,run,inner,rfl⟩ := directStep ok
    refine ⟨_,_,_,_,_,run,.inl ⟨_,inner⟩,?_⟩
    intro u sh made live
    have ky := directLive h.live made live inner
    refine ⟨ky,?_⟩
    rw [SigMap.act,unlift ky]
    refine Ev.beta.trans ?_
    rw [← runPlug,show UK3.run (plug [u]) (θ.act (replace (.global (freshName c.next)) (.var 0) 0 y)) =
      (SigMap.set θ (freshName c.next) u).act y from boundAct H.good.right.names.closed sh ky]
    exact .refl _
  · cases tree with
    | param run inner =>
      refine ⟨_,_,_,_,.app (apps f args.reverse) (.global (freshName c.next)),run,
        .inr ⟨base,f,_,w,bod,?_,inner⟩,?_⟩
      · simp [apps,List.foldl_append]
      intro u sh _ _
      refine ⟨⟨kt.mono fun _ => .inl,.inr rfl⟩,?_⟩
      rw [SigMap.act,(extSet H.made θ u).act kt,SigMap.act,setHere]
      exact .refl _

variable (D : Declared s) (full : s.holes = [])
include D full

theorem Represents.result (h : ChecksBody s readBody) (rep : Represents readBody p v c [] a t)
    (H : Here s M L θ v c) (k : IsTy s (One θ) L a) (kt : In L 0 t) :
    ∃ e r d J η, Here s M J η v e ∧ (∀ i,L i → J i) ∧ Ext L θ η ∧
      readBody a v e = .ok (r,d) ∧ Meets s (θ.act a) (θ.act t) (η.act r) := by
  rcases rep with ⟨d,ok⟩ | ⟨base,f,args,w,bod,rfl,tree⟩
  · rw [Hints.direct] at ok
    exact ⟨_,_,_,_,_,H,fun _ i => i,.refl _ _,ok,.same (.refl _)⟩
  cases tree with
  | body cov =>
    refine H.pick D full h k kt cov ?_ leafStop
    intro e y ok
    obtain ⟨r,run,cmp⟩ := Hints.atLeaf_ok ok
    unfold Hints.Compared at cmp
    rw [← w,← bod] at cmp
    exact ⟨_,_,run,cmp⟩

variable {hs : Hints} {n : Nat} {all : List Module} {home : String} (h : Speaks s M all home hs n)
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
    have done : At s M all J r ((SigMap.set θ (freshName c.next) u).act b) ((SigMap.set θ (freshName c.next) u).act (UK2.subst [.global (freshName c.next)] B)) := by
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
