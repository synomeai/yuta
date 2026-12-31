import Yuta.Surface.Selected

namespace Surface.Reread
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Sig Declared)
open Yuta.Admission.Moves (El Ev Shut)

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
    rw [← runPlug,show Yuta.Metatheory.run (plug [u]) (θ.act (replace (.global (freshName c.next)) (.var 0) 0 y)) =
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
    refine H.pick D full h k kt cov ?_ Hints.atLeaf_error
    intro e y ok
    obtain ⟨r,run,cmp⟩ := Hints.atLeaf_ok ok
    unfold Hints.Compared at cmp
    rw [← w,← bod] at cmp
    exact ⟨_,_,run,cmp⟩


end Surface.Reread
