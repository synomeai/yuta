import Yuta.Surface.Here

/-! Specializing the same typed substitution selects an actual successful
reading, for both declarations and lambda candidates. -/
namespace Surface.Reread
open Yuta.Term Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared)

variable {s : Sig} {M : Marks} {L : String → Prop} {θ : SigMap} {v : View} {c : Case}
variable (D : Declared s) (full : s.holes = [])

include D full
theorem Here.pick {a t : Expr} {readBody : Expr → R Expr} {x : R Unit}
    (h : ChecksBody s readBody) (H : Here s M L θ v c) (k : IsTy s (One θ) L a) (kt : In L 0 t)
    (cov : Covered x v c)
    (ok : ∀ {e y}, x v e = .ok y → ∃ r d, readBody a v e = .ok (r,d) ∧
      Comparison v.bodies v.w.defs d.facts d.next a t r)
    (err : ∀ {e z}, x v e = .error z → (∃ m,z = .wrong m) ∨ readBody a v e = .error z) :
    ∃ e r d K η, Here s M K η v e ∧ (∀ i,L i → K i) ∧ Ext L θ η ∧
      readBody a v e = .ok (r,d) ∧ Meets s (θ.act a) (θ.act t) (η.act r) := by
  induction cov generalizing L θ with
  | holds q =>
    obtain ⟨r,d,run,cmp⟩ := ok q
    obtain ⟨J,η,gr,ex,out,kr,_⟩ := (h (P := One θ) H.made (k.on toNow)).extended H run
    have m := cmp.sound rfl rfl out.made out.good (kt.mono gr.sub) kr (k.live.mono gr.sub)
      (by rw [ex.act k.live]; exact k.mean θ rfl)
    rw [ex.act k.live,ex.act kt,ex.act (kr.mono gr.back)] at m
    exact ⟨_,_,_,_,_,H,fun _ i => i,.refl _ _,run,m⟩
  | never q =>
    rcases err q with ⟨_,eq⟩ | run
    · cases eq
    exact ((h (P := One θ) H.made (k.on toNow)).never run θ H.good rfl).elim
  | opened q plan fine _ ih =>
    rcases err q with ⟨_,eq⟩ | run
    · cases eq
    obtain ⟨ku,kb,j⟩ := (h (P := One θ) H.made (k.on toNow)).request H.good rfl run
    obtain ⟨y,i,z,J,η,run,sub,ex,m,g,same⟩ := shapesCover D full H.made H.good ku kb j plan fine
    have marked : Marked M η v z.env.families := by
      rw [shapesSteady plan y i v _ _ _ run]
      exact H.marked.on ex.fam
    obtain ⟨e,r,d,K,ξ,H',inc,f,read,meet⟩ := ih y i z run (L := J) (θ := η)
      (by rw [← same]; exact ⟨m,g,marked⟩)
      ⟨k.live.mono sub,fun _ eq => by cases eq; rw [ex.act k.live]; exact k.mean θ rfl⟩ (kt.mono sub)
    rw [ex.act k.live,ex.act kt] at meet
    exact ⟨_,_,_,_,_,H',fun _ i => inc _ (sub _ i),ex.trans f sub,read,meet⟩

attribute [local irreducible] deep

theorem Here.compared {hs p name b a t y} (H : Here s M L θ v c) (k : IsTy s (One θ) L a)
    (kt : In L 0 t) (q : everywhere 256 (sameBody hs p name b a t) v c = .ok y) :
    ∃ e r d K η, Here s M K η v e ∧ (∀ i,L i → K i) ∧ Ext L θ η ∧
      check hs deep b a v e = .ok (r,d) ∧ Meets s (θ.act a) (θ.act t) (η.act r) := by
  refine H.pick D full (readBody := check hs deep b)
    (fun m j => (reads D full hs deep).check _ _ m j) k kt (everywhereCovers q) ?_ sameBodyError
  intro e out run
  unfold sameBody at run
  obtain ⟨r,d,read,last⟩ := runBind.mp run
  obtain ⟨u,f,cmp,done⟩ := runBind.mp last
  split at done
  · subst u; exact ⟨_,_,read,comparisonOf cmp⟩
  · repeat' obtain ⟨_,_,_,done⟩ := runBind.mp done
    cases done

#print axioms Here.compared
end Surface.Reread
