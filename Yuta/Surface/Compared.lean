import Yuta.Surface.FromRuns
import Yuta.Surface.Branch

/-! Only the body reader needs a mutual induction. Comparison and the
case tree are discharged here for an arbitrary candidate list. -/
namespace Surface.Reread.Judgement
open Yuta.Term Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared)

variable {s : Sig} {M : Marks}

/-- All three exits of one invocation of check. The comparison may
use the additional names introduced by a successful reading. -/
structure CheckAt (s : Sig) (M : Marks) (L : String → Prop) (θ : SigMap)
    (v : View) (c : Case) (Φ : Equations) (e : Syn) (a : Expr) (x : R Expr) : Prop where
  done : ∀ {r d}, x v c = .ok (r,d) →
    ∃ J η, (∀ k, L k → J k) ∧ Ext L θ η ∧ Made J v d ∧ Good J η s v d ∧ In J 0 r ∧
      Reads (language s M v θ) Φ (inputs θ v.vars) e (η.act r) (θ.act a)
  never : x v c = .error .never → ¬ TrueAt Φ
  request : ∀ {u b}, x v c = .error (.open_ u b) → TypedRequest s M v L θ c u b

def VisitsBody (s : Sig) (M : Marks) (body : Syn) (readBody : Expr → R Expr) :=
  ∀ {v first L θ c Φ a}, Here s M L θ v first → IsTy s (One θ) L a →
    (∀ x f, Names v x f → (x == "refl") = false) →
    AtRetry s M v L θ c Φ → CheckAt s M L θ v c Φ body a (readBody a)

def VisitsRead (s : Sig) (M : Marks) : Prop :=
  ∀ (H : Hints) (e : Syn), VisitsBody s M e (check H deep e)

attribute [local irreducible] deep

theorem extractsOfVisits (D : Declared s) (full : s.holes = []) (read : VisitsRead s M) :
    ExtractsNamed s M (fun _ _ _ => True) := by
  intro hs v first L θ p name e a t y home ka kt ok h
  refine fromVisits D full home ok ?_ ?_ ?_
  · intro c Φ out visit q
    unfold sameBody at q
    obtain ⟨r,d,run,last⟩ := runBind.mp q
    obtain ⟨J,η,sub,ext,m,g,kr,deriv⟩ := (read hs e home ka h.1 visit).done run
    obtain ⟨b,f,cmp,done⟩ := runBind.mp last
    split at done
    · subst b
      have j := equalAtSame cmp m g (kt.mono sub) kr (ka.live.mono sub)
        (by rw [ext.act ka.live]; exact ka.mean θ rfl)
      rw [ext.act ka.live,ext.act kt] at j
      exact ⟨_,deriv,Same.ofMeets j⟩
    · repeat' obtain ⟨_,_,_,done⟩ := runBind.mp done
      cases done
  · intro c Φ visit q
    rcases sameBodyError q with ⟨_,eq⟩ | err
    · cases eq
    exact (read hs e home ka h.1 visit).never err
  · intro c Φ u b visit q
    rcases sameBodyError q with ⟨_,eq⟩ | err
    · cases eq
    exact (read hs e home ka h.1 visit).request err

#print axioms extractsOfVisits
end Surface.Reread.Judgement
