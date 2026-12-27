import Yuta.Surface.ReadPatterns
import research.Right.Visit8

/-! A full comparison where the request carries a slot and both
successful visits keep it. No interpretation for that slot is needed. -/
namespace Right.Retry9
open Surface Surface.Reread Surface.Reread.Judgement UK2 UK3 OneContext.Moves
open Surface.Reread.Derivation (tagShape atSplit)
open Waiting3.Example (N z nm)
open Flip5 (yes)
open Kept3 (s)
open Request5 (v frame tag L)
open Retry6 (marks interp atValue src target work kept)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem finishZ : work target v (atValue z) = .ok ((),(atValue z).more N) := by cbv
theorem finishS : work target v (atValue yes) = .ok ((),(atValue yes).more N) := by cbv

theorem states {c} (h : Visit (work target) v frame c) :
    c = frame ∨ c = atValue z ∨ c = atValue yes := by
  induction h with
  | start => exact .inl rfl
  | next _ req plan i run ih =>
    rcases ih with rfl|rfl|rfl
    · cases (Retry6.asks target).symm.trans req
      cases Retry6.plan.symm.trans plan
      rcases List.mem_cons.mp i with rfl|i
      · change Except.ok ((),atValue z) = _ at run
        cases run
        exact .inr (.inl rfl)
      · cases List.mem_singleton.mp i
        change Except.ok ((),atValue yes) = _ at run
        cases run
        exact .inr (.inr rfl)
    · cases finishZ.symm.trans req
    · cases finishS.symm.trans req

variable {u r x : Expr} {Φ : Judgement.Facts}
abbrev lang (u : Expr) := language s marks v (interp u)
abbrev ctx (u : Expr) := Judgement.inputs (interp u) v.vars

theorem learned (h : AtRetry s marks v (work target) frame L (interp u) (atValue x) Φ)
    (live : UK3.In L 0 x) : Agree (interp u) tag x := by
  obtain ⟨e,J,η,proj,_,ext,H,_⟩ := h.frame
  have eq : e.facts = [(tag,x)] := congrArg Derivation.ContextOfSplit.facts proj
  have facts := H.good.facts
  rw [eq] at facts
  exact (ext.agree (show UK3.In L 0 tag from .inr rfl) live).mp (facts _ (.head _))

def choose := Syn.cases {} (nm "tag") ""
  [(.ctor {} "Z" [],nm "S"),(.ctor {} "S" [],nm "Z")]

theorem selected (agree : Agree (interp u) tag x) (out : Retry6.Outcome [(tag,x)] r) :
    Judgement.Reads (lang u) Φ (ctx u) choose ((interp u).act r) ((interp u).act N) := by
  have nEq : (interp u).act N = N := by cbv
  have zEq : (interp u).act z = z := by cbv
  have sEq : (interp u).act yes = yes := by cbv
  rw [nEq]
  have hv : Judgement.Reads (lang u) Φ (ctx u) (nm "tag") ((interp u).act tag) N := by rw [← nEq]; exact .var rfl
  have hz : Judgement.Reads (lang u) Φ (ctx u) (nm "Z") z N :=
    .ctor (k := "N") (j := 0) (g := Kept3.n) (row := ⟨[],[]⟩)
      (as := []) (us := []) (ix := []) (ys := []) (.bare rfl rfl rfl)
      ⟨rfl,.inl ⟨rfl,rfl⟩⟩ rfl rfl rfl rfl .noFields
  have hs : Judgement.Reads (lang u) Φ (ctx u) (nm "S") yes N :=
    .ctor (k := "N") (j := 1) (g := Kept3.n) (row := ⟨[],[]⟩)
      (as := []) (us := []) (ix := []) (ys := []) (.bare rfl rfl rfl)
      ⟨rfl,.inr ⟨rfl,rfl⟩⟩ rfl rfl rfl rfl .noFields
  cases out with
  | zero =>
    rw [sEq]
    unfold Agree at agree
    rw [zEq] at agree
    have pat : Pattern (lang u) Φ (.ctor {} "Z" []) z N (some []) :=
      .con (k := "N") (j := 0) (g := Kept3.n) (row := ⟨[],[]⟩) (as := []) (us := [])
        (ix := []) (ys := []) rfl rfl rfl rfl (fun h => h)
        (by intro d m; simpa [lang,language,marks] using m.2) .nil
    exact .cases (.compare hv (.equal (.compute agree.symm))) (.hit pat) .none hs
  | one =>
    rw [zEq]
    unfold Agree at agree
    rw [sEq] at agree
    have miss : Pattern (lang u) Φ (.ctor {} "Z" []) yes N none :=
      .miss (fun h => h) (by
        intro d m
        have : d = "S" := by simpa [lang,language,marks] using m.2
        subst d
        decide)
    have pat : Pattern (lang u) Φ (.ctor {} "S" []) yes N (some []) :=
      .con (k := "N") (j := 1) (g := Kept3.n) (row := ⟨[],[]⟩) (as := []) (us := [])
        (ix := []) (ys := []) rfl rfl rfl rfl (fun h => h)
        (by intro d m; simpa [lang,language,marks] using m.2) .nil
    exact .cases (.compare hv (.equal (.compute agree.symm))) (.skip miss (.hit pat)) .none hz


theorem leaf (H : Here s marks L (interp u) v frame)
    (h : AtRetry s marks v (work target) frame L (interp u) (atValue x) Φ)
    (out : Retry6.Outcome [(tag,x)] r)
    (ok : check deep src N v (atValue x) = .ok (r,(atValue x).more N)) :
    CheckedVisit Semantic s marks L (interp u) v (atValue x) Φ src N := by
  have live : UK3.In L 0 x := by cases out <;> trivial
  have agree := learned h live
  have more := laterMore frame N
  have m := H.made.back more rfl
  have g := H.good.back H.made more rfl
  have clean := Retry6.quiet x (by cases out <;> simp) r (by cases out <;> simp)
  unfold CheckedVisit
  rw [ok]
  refine ⟨clean,{frame.more N with facts := [(tag,x)]},L,interp u,rfl,rfl,
    fun _ k => k,.refl _ _,⟨m.learn (a := tag) (b := x) (.inr rfl) live,g.learn agree,H.marked⟩,
    by cases out <;> trivial,?_⟩
  exact Semantic.discard (f := choose) (fun _ _ => (selected agree out).sound)

theorem checked (H : Here s marks L (interp u) v frame) {c}
    (h : AtRetry s marks v (work target) frame L (interp u) c Φ) :
    CheckedVisit Semantic s marks L (interp u) v c Φ src N := by
  rcases states h.visit with rfl|rfl|rfl
  · unfold CheckedVisit
    rw [Retry6.request]
    exact ⟨frame,L,interp u,rfl,fun _ i => i,.refl _ _,H,.inr rfl,trivial,H.good.vars _ (.head _)⟩
  · exact leaf H h .zero Retry6.left
  · exact leaf H h .one Retry6.right

theorem complete (sh : Shut u) (j : El s.fams u N) :
    Semantic (lang u) [] (ctx u) src ((interp u).act target) ((interp u).act N) := by
  have H := Visit8.start sh j
  have ty : IsTy s (One (interp u)) L N := ⟨trivial,by
    rintro _ rfl
    rw [show (interp u).act N = N by cbv]
    exact j.ty⟩
  exact semanticVisits Kept3.declared rfl H rfl ty Retry6.targetScoped Retry6.run
    (fun visit _ => checked H visit)

#print axioms states
#print axioms checked
#print axioms complete
end Right.Retry9
