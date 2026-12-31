import Yuta.Surface.Compared
import Yuta.Surface.HintReads

/-! Use the same three outcomes under a lambda as for a declaration. -/
namespace Surface.Reread.Judgement
open Yuta.Term Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared)

variable {s : Sig} {M : Marks} {base v : View} {first c : Case}
  {L : String → Prop} {θ : SigMap} {body : Syn} {Φ : Equations} {readBody : Expr → R Expr}

private theorem language_ext {η} (home : Here s M L θ base first)
    (names : ∀ x f, Names v x f ↔ Names base x f) (ext : Ext L θ η) :
    language s M v η = language s M base θ := by
  unfold language
  congr 1
  funext x t a
  apply propext
  simp only [names]
  apply exists_congr
  intro f
  apply and_congr_right
  intro n
  obtain ⟨_,_,key,en,_,mi,st,_⟩ := n
  obtain ⟨k,b⟩ := home.made.known.fns key en f mi st
  rw [ext.act (show In L 0 (.global f.key) from home.made.plain _ k),
    ext.act (b.mono home.made.plain)]

private theorem leaf_error {a t args z} {x : R Expr}
    (h : Hints.atLeaf base x t args a v c = .error z) :
    (∃ m, z = .wrong m) ∨ x v c = .error z := by
  unfold Hints.atLeaf at h
  split at h
  · split at h
    · cases h
    · cases h; exact .inl ⟨_,rfl⟩
  · rename_i e q; cases h; exact .inr q

theorem VisitsBody.steps (D : Declared s) (full : s.holes = [])
    (read : VisitsBody s M body readBody)
    (home : Here s M L θ base first) (valid : TrueAt Φ)
    (named : ∀ x f, Names base x f → (x == "refl") = false) (t : Expr) :
    BodySteps (language s M base θ) Φ base readBody body t L θ := by
  intro v start args a J η world bodies names ext h ty live _
  refine ⟨AtRetry s M v J η,⟨valid,J,η,fun _ i => i,.refl _ _,h⟩,?_⟩
  have nm := fun x f n => named x f ((names x f).mp n)
  rw [← language_ext home names ext]
  constructor
  · intro c Ψ out visit ok
    obtain ⟨r,run,cmp⟩ := Hints.atLeaf_ok ok
    obtain ⟨K,ξ,sub,e,m,g,kr,deriv⟩ := (read h ty nm visit).done run
    change Comparison base.bodies base.w.defs out.2.facts out.2.next a (apps t args) r at cmp
    rw [← world,← bodies] at cmp
    have j := cmp.sound rfl rfl m g (live.mono sub) kr (ty.live.mono sub)
      (by rw [e.act ty.live]; exact ty.mean η rfl)
    rw [e.act ty.live,e.act live] at j
    exact ⟨_,deriv,Same.ofMeets j⟩
  · intro c Ψ visit q
    rcases leaf_error q with ⟨_,eq⟩ | err
    · cases eq
    exact (read h ty nm visit).never err
  · intro c Ψ u b ss d visit q plan fine
    rcases leaf_error q with ⟨_,eq⟩ | err
    · cases eq
    exact AtRetry.opened D full ((read h ty nm visit).request err) plan fine

theorem VisitsBody.direct (read : VisitsBody s M body readBody) (live : LiveBody readBody)
    (home : Here s M L θ base first) (valid : TrueAt Φ)
    (named : ∀ x f, Names base x f → (x == "refl") = false) :
    DirectBody (language s M base θ) Φ base readBody body L θ := by
  intro v c a r d J η _ _ names ext h ty ok
  have init : AtRetry s M v J η c Φ := ⟨valid,J,η,fun _ i => i,.refl _ _,h⟩
  obtain ⟨_,_,_,e,_,_,_,deriv⟩ := (read h ty
    (fun x f n => named x f ((names x f).mp n)) init).done ok
  rw [language_ext home names ext,e.act (live h.made ty.live ok)] at deriv
  exact deriv

theorem VisitsBody.lambda (D : Declared s) (full : s.holes = [])
    (read : VisitsBody s M body readBody) (live : LiveBody readBody)
    (home : Here s M L θ base first) (valid : TrueAt Φ)
    (named : ∀ x f, Names base x f → (x == "refl") = false)
    {a p ps r b d} (ty : IsTy s (One θ) L a) (H : Hints)
    (q : Hints.lambda H p ps body a readBody base first = .ok ((r,b),d)) :
    d = first ∧ b = a ∧ In L 0 r ∧ Reads (language s M base θ) Φ (inputs θ base.vars)
      (.lam p ps body) (θ.act r) (θ.act a) :=
  lambdaReads H q home ty live (read.direct live home valid named)
    (fun t _ => read.steps D full home valid named t)

#print axioms VisitsBody.lambda
end Surface.Reread.Judgement
