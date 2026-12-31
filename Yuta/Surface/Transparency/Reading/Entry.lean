import Yuta.Surface.Transparency.Reading.All

namespace Surface.Reread.Reduce
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Declared)
variable {D : Language} {θ : SigMap} {v : View} {L : String → Prop} {hs : Hints}
  (decl : Declared D.sig) (full : D.sig.holes = [])
include decl full

theorem comparedBody {c p name b a t y} (scope : Resolves D θ v)
    (H : Here D.sig D.marks L θ v c) (ka : IsTy D.sig (One θ) L a) (kt : In L 0 t)
    (q : everywhere 256 (sameBody hs p name b a t) v c = .ok y) :
    Reads D [] (inputs θ v.vars) b (θ.act t) (θ.act a) := by
  obtain ⟨e,r,d,L',θ',H',w,x,q',meets⟩ := H.compared decl full ka kt q
  have k' : IsTy D.sig (One θ') L' a :=
    ⟨ka.live.mono w,fun _ e => by cases e; rw [x.act ka.live]; exact ka.mean θ rfl⟩
  have j := extractCheck decl full (allTerms decl full b (scope.on H x)) H' k' q'
  rw [x.act ka.live,inputs_ext H.made x] at j
  exact .compare j (.ofMeets meets)

theorem enterReads {p name own b} (ps : List Surface.Param)
    {a t vars u c y} (scope : Resolves D θ own) (Hu : Here D.sig D.marks L θ u c)
    (H : Here D.sig D.marks L θ {own with vars} c)
    (ka : IsTy D.sig (One θ) L a) (kt : In L 0 t)
    (q : enter hs p name own b (ps.map Surface.Param.name) a t vars u c = .ok y) :
    Reads D [] (inputs θ vars) (Closure.resume p ⟨inputs θ vars,ps,b⟩) (θ.act t) (θ.act a) := by
  induction ps generalizing θ L a t vars c with
  | nil =>
    have q : everywhere 256 (sameBody hs p name b a t) {own with vars} c = .ok y := q
    exact comparedBody decl full (v := {own with vars}) scope H ka kt q
  | cons z zs ih =>
    rw [List.map_cons,enter] at q
    obtain ⟨a',d,run,nextRun⟩ := runBind.mp q
    obtain ⟨eq,ka'⟩ := Hu.made.settles run ka.live
    subst d
    have ea := Hu.good.settles run
    split at nextRun
    · rename_i k₁ m₁ X B
      obtain ⟨gk,_,p₁,q₁⟩ := runBind.mp nextRun
      rw [runFresh] at p₁; cases p₁
      have ty := (ka.mean θ rfl).conv ea
      rw [agreeEv,SigMap.act.eq_def θ (.pi ..)] at ea
      rw [SigMap.act.eq_def θ (.pi ..)] at ty
      change Reads D [] _ (.lam p (z::zs) b) _ _
      refine .conv (.fn ?_) (.compute ea.symm)
      intro u' sh j
      have x := extSet H.made θ u'
      let η := SigMap.set θ (freshName c.next) u'
      have at_ : η.act (.global (freshName c.next)) = u' := by unfold η; rw [SigMap.act,setHere]
      have sub : ∀ k, L k → More L c k := fun _ => .inl
      have H₁ := H.more ka'.1 sh j
      have tB : η.act (Yuta.Term.subst [.global (freshName c.next)] B) = Yuta.Term.subst [u'] (θ.act B) := by
        rw [SigMap.actSub H₁.good.right.names.closed,List.map_cons,List.map_nil,at_,x.act ka'.2]
      have added := H₁.bind z.name (u := .global (freshName c.next)) (a := X)
        (.inr rfl) (ka'.1.mono sub) (by rw [at_,x.act ka'.1]; exact j)
      have scope' : Resolves D η own := Resolves.on (v := {own with vars}) scope H x
      have next := ih (θ := η) scope' (Hu.more ka'.1 sh j) added
        ⟨In.subst (xs := [.global (freshName c.next)]) (ka'.2.mono sub) ⟨.inr rfl,trivial⟩,
          fun _ e => by cases e; rw [tB]; exact ty.ofPi.2 _ j⟩
        (show In (More L c) 0 (.app t (.global (freshName c.next))) from ⟨kt.mono sub,.inr rfl⟩) q₁
      have input : inputs η ((z.name,.global (freshName c.next),X)::vars) =
          (z.name,u',θ.act X)::inputs θ vars := by
        change (_,η.act _,η.act _)::inputs η vars = _
        rw [at_,x.act ka'.1,inputs_ext H.made x]
      have app : η.act (.app t (.global (freshName c.next))) = .app (θ.act t) u' := by
        rw [SigMap.act,at_,x.act kt]
      rw [input,tB,app] at next
      exact next
    · cases nextRun

#print axioms comparedBody
#print axioms enterReads
end Surface.Reread.Reduce
