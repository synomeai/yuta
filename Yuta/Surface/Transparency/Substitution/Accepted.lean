import Yuta.Surface.Transparency.Substitution.Inline
import Yuta.Surface.Approval
import Yuta.Kernel.RelationalConversion

namespace Surface.Reread.Reduce
open Yuta.Term Yuta.Metatheory Judgement Worlds

private theorem acceptedReading {all written : List Spec} {built : World}
    {θ : SigMap} {c d : Case} {v : View} {home z : String}
    {hs : Hints} {n e want a t b f x nx dx wx}
    (ok : accept all = .ok built) (whole : Whole built.core)
    (source : built.core.written all = .ok written)
    (base : Base built.core.env.kernel (sites written built {})
      (site written built.core built.core.env.kernel {} {}))
    (actual : actualViews written built.core (wholePiece written built.core).map θ c home v)
    (q : term hs n e want {v with vars := (z,.global (freshName c.next),a)::v.vars}
      (c.more a) = .ok ((t,b),d))
    (left : term hs nx f wx v c = .ok ((x,a),dx))
    (lx : Wants built.core.env.kernel.fams.sig (One θ) Plain wx)
    (wx' : Wants built.core.env.kernel.fams.sig
      (One (SigMap.set θ (freshName c.next) (θ.act x))) (More Plain c) want) :
    let s := built.core.env.kernel.fams.sig
    let D := language s (marksOf (pieces (sites written built {}))) v θ
    let plug := fun r => Yuta.Term.subst [θ.act x]
      (θ.act (replace (.global (freshName c.next)) (.var 0) 0 r))
    Reads D [] [] f (θ.act x) (θ.act a) ∧
      Reads D [] [(z,θ.act x,θ.act a)] e (plug t) (plug b) := by
  intro s D plug
  have checked : everything all built = .ok () := by
    unfold accept at ok
    cases made : Surface.certify Surface.build all with
    | error e => rw [made] at ok; cases ok
    | ok r => rw [made] at ok; cases ok; exact r.property.2.2
  obtain ⟨done,h,_⟩ := programOfEverything (Tables.ofWorld built) source checked whole
  have empty : v.vars = [] := by
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := actual
    rfl
  have H : Here s D.marks Plain θ v c := by
    obtain ⟨rfl,rfl,_,_,_,_,_,_,rfl⟩ := actual
    exact base.emptyView rfl rfl rfl
  have scope : Resolves D θ v := by
    intro k fn nm
    refine ⟨?_,fn,nm,rfl,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := actual
    obtain ⟨_,_,_,_,own,_⟩ := nm
    obtain ⟨_,a,b,e⟩ := ownerMem own
    exact (h.names _ (.head _) _ (fnNamed a b e)).1
  have log := built.core.env.kernel.log.tabled.table
  have decl := log.1
  have full := log.2.closed
  have arg := typedTerm decl full H lx left
  have l := allTerms decl full f scope H lx left
  have bl := readUnder decl full H scope arg.type q (H.good.shut arg.live) (arg.mean θ rfl) wx'
  rw [empty] at l bl
  exact ⟨l,bl⟩

/-- Read the body once. Substituting either argument gives a reading at
the corresponding kernel term and dependent type. Both pairs join. -/
theorem acceptedSubstitution {all written : List Spec} {built : World}
    {θ : SigMap} {c d : Case} {v : View} {home z : String}
    {hs : Hints} {n e want a t b f g x y nx ny dx dy wx wy}
    (ok : accept all = .ok built) (whole : Whole built.core)
    (source : built.core.written all = .ok written)
    (base : Base built.core.env.kernel (sites written built {})
      (site written built.core built.core.env.kernel {} {}))
    (actual : actualViews written built.core (wholePiece written built.core).map θ c home v)
    (q : term hs n e want {v with vars := (z,.global (freshName c.next),a)::v.vars}
      (c.more a) = .ok ((t,b),d))
    (left : term hs nx f wx v c = .ok ((x,a),dx))
    (right : term hs ny g wy v c = .ok ((y,a),dy))
    (eq : Join (θ.act x) (θ.act y)) (p pos : Pos) (usage : Option YutaUsage.Grant) :
    let s := built.core.env.kernel.fams.sig
    let D := language s (marksOf (pieces (sites written built {}))) v θ
    let plug := fun u r => Yuta.Term.subst [θ.act u]
      (θ.act (replace (.global (freshName c.next)) (.var 0) 0 r))
    let read := fun arg u => Reads D [] [] (.bind p usage (.var pos z) none arg e) (plug u t) (plug u b)
    Wants s (One θ) Plain wx → Wants s (One θ) Plain wy →
    Wants s (One (SigMap.set θ (freshName c.next) (θ.act x))) (More Plain c) want →
    Wants s (One (SigMap.set θ (freshName c.next) (θ.act y))) (More Plain c) want →
    read f x ∧ read g y ∧ Join (plug x t) (plug y t) ∧ Join (plug x b) (plug y b) := by
  intro s D plug read lx ly wx' wy'
  obtain ⟨l,bl⟩ := acceptedReading ok whole source base actual q left lx wx'
  obtain ⟨r,br⟩ := acceptedReading ok whole source base actual q right ly wy'
  exact ⟨.bind .none l .var bl, .bind .none r .var br,
    Yuta.Admission.Many.joinOpen (.refl _) eq, Yuta.Admission.Many.joinOpen (.refl _) eq⟩


/-- Eliminating the binder preserves the same kernel term and type. -/
theorem acceptedInline {all written : List Spec} {built : World}
    {θ : SigMap} {c d : Case} {v : View} {home z : String}
    {hs : Hints} {n e want a t b f x nx dx wx}
    (ok : accept all = .ok built) (whole : Whole built.core)
    (source : built.core.written all = .ok written)
    (base : Base built.core.env.kernel (sites written built {})
      (site written built.core built.core.env.kernel {} {}))
    (actual : actualViews written built.core (wholePiece written built.core).map θ c home v)
    (q : term hs n e want {v with vars := (z,.global (freshName c.next),a)::v.vars}
      (c.more a) = .ok ((t,b),d))
    (left : term hs nx f wx v c = .ok ((x,a),dx))
    (ordinary : Ordinary [] [] f)
    (fresh : z ∉ f.refs []) (gone : z ∉ (Syn.inlineLocal z f e).refs [])
    (p pos : Pos) (usage : Option YutaUsage.Grant) :
    let s := built.core.env.kernel.fams.sig
    let D := language s (marksOf (pieces (sites written built {}))) v θ
    let plug := fun r => Yuta.Term.subst [θ.act x]
      (θ.act (replace (.global (freshName c.next)) (.var 0) 0 r))
    Wants s (One θ) Plain wx →
    Wants s (One (SigMap.set θ (freshName c.next) (θ.act x))) (More Plain c) want →
    Reads D [] [] (.bind p usage (.var pos z) none f e) (plug t) (plug b) ∧
    Reads D [] [] (Syn.inlineLocal z f e) (plug t) (plug b) := by
  intro s D plug lx wx'
  obtain ⟨arg,body⟩ := acceptedReading ok whole source base actual q left lx wx'
  exact ⟨.bind .none arg .var body,body.eliminateLet arg (by simp [TrueAt]) ordinary
    (fun h => fresh (covers [] f z (by simp) h))
    (fun h => gone (covers [] _ z (by simp) h))⟩

#print axioms acceptedSubstitution
#print axioms acceptedInline
end Surface.Reread.Reduce
