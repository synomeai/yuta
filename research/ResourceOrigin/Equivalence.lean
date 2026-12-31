import research.ResourceOrigin.Judgment
import research.Closure.Agreement

namespace Yuta.Rebuilt
open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Typing
open Origin (proj plans unit plusRow timesRow tailRow branch fit cap bound reuse)
variable {d : Fams} {s : Scope} {l : Bool} {t a : Expr} {u : Uses} {v : Origin.Row}

theorem live (b : YutaUsage.Mode) : b.consumes = Origin.active b := (Origin.coeff b).2
theorem pay (b : YutaUsage.Mode) (x : Uses) (i : Nat) :
    YutaUsage.Fits b (x i) ↔ Origin.permits (Origin.policy b) (proj x i) := fit _ _

theorem lower (p : Admit d s l t u) : Route d s l t (proj u) := by
  induction p using Admit.induct
    (motive_2 := fun s l bs xs u _ => Origin.Rules.Args rules d s l bs xs (proj u))
    (motive_3 := fun s l n k cs ps _ => Origin.Rules.Arms rules d s l n k cs (plans ps)) with
  | var h => rw [unit]; exact .var h
  | univ => exact .univ
  | pi h _ _ x y => exact .pi h x y
  | sigma h k _ _ x y => exact .sigma h k x y
  | lam h _ _ r x y =>
    simp only [Demand.closure,pay,cap,tailRow] at r
    exact .lam h x y r
  | redex a b c e _ _ _ r x y z =>
    simp only [Demand.substitution,pay] at r
    simp only [Demand.input,live] at y
    rw [plusRow,timesRow,tailRow]
    exact .redex a b c e x y z r
  | app a b _ _ r x y =>
    simp only [Demand.input,live] at y
    rw [plusRow,timesRow]
    exact .app a b x y r
  | pack a _ _ _ b c x y z =>
    simp only [Demand.input,live] at y z
    rw [plusRow,timesRow,timesRow]
    exact .pack a x y z b c
  | split a b _ _ _ r x y z =>
    simp only [Demand.fields,pay] at r
    rw [plusRow,tailRow,tailRow]
    exact .split a b x y z r
  | fam a _ b x => exact .fam a x b
  | intro a b _ c x => exact .intro a b x c
  | elim a b c _ _ _ x y z =>
    rw [plusRow,branch]
    exact .elim a b c x y z
  | nil => exact .nil
  | cons _ h _ x y =>
    simp only [Demand.input,live] at x
    rw [plusRow,timesRow]
    exact .cons x h y
  | empty => exact .empty
  | branch h _ _ x y => exact .branch h x y

theorem liftRoute (p : Route d s l t v) : ∃ u, Admit d s l t u ∧ proj u = v := by
  induction p using Origin.Rules.Route.rec
    (motive_2 := fun s l bs xs v _ => ∃ u, Hands d s l bs xs u ∧ proj u = v)
    (motive_3 := fun s l n k cs ps _ => ∃ qs, Branches d s l n k cs qs ∧ plans qs = ps) with
  | var h => exact ⟨_,.useVar h,unit _⟩
  | univ => exact ⟨_,.useUniv,rfl⟩
  | pi h _ _ x y =>
    obtain ⟨_,x,_⟩ := x
    obtain ⟨_,y,_⟩ := y
    exact ⟨_,.usePi h x y,rfl⟩
  | sigma h k _ _ x y =>
    obtain ⟨_,x,_⟩ := x
    obtain ⟨_,y,_⟩ := y
    exact ⟨_,.useSigma h k x y,rfl⟩
  | lam h _ _ r x y =>
    obtain ⟨_,x,_⟩ := x
    obtain ⟨_,y,rfl⟩ := y
    exact ⟨_,.useLam h x y (by simpa only [Demand.closure,pay,cap,tailRow] using r),rfl⟩
  | redex a b c e _ _ _ r x y z =>
    obtain ⟨_,x,_⟩ := x
    obtain ⟨_,y,rfl⟩ := y
    obtain ⟨_,z,rfl⟩ := z
    refine ⟨_,.redex a b c e x (by simpa only [Demand.input,live] using y) z
      (by simpa only [Demand.substitution,pay] using r),?_⟩
    rw [plusRow,timesRow,tailRow]
  | app a b _ _ r x y =>
    obtain ⟨_,x,rfl⟩ := x
    obtain ⟨_,y,rfl⟩ := y
    refine ⟨_,.useApp a b x (by simpa only [Demand.input,live] using y) r,?_⟩
    rw [plusRow,timesRow]
  | pack a _ _ _ b c x y z =>
    obtain ⟨_,x,_⟩ := x
    obtain ⟨_,y,rfl⟩ := y
    obtain ⟨_,z,rfl⟩ := z
    refine ⟨_,.usePack a x (by simpa only [Demand.input,live] using y) (by simpa only [Demand.input,live] using z) b c,?_⟩
    rw [plusRow,timesRow,timesRow]
  | split a b _ _ _ r x y z =>
    obtain ⟨_,x,rfl⟩ := x
    obtain ⟨_,y,_⟩ := y
    obtain ⟨_,z,rfl⟩ := z
    refine ⟨_,.split a b x y z (by simpa only [Demand.fields,pay] using r),?_⟩
    rw [plusRow,tailRow,tailRow]
  | fam a _ b x =>
    obtain ⟨_,x,_⟩ := x
    exact ⟨_,.useFam a x b,rfl⟩
  | intro a b _ c x =>
    obtain ⟨_,x,rfl⟩ := x
    exact ⟨_,.useIntro a b x c,rfl⟩
  | elim a b c _ _ _ x y z =>
    obtain ⟨_,x,_⟩ := x
    obtain ⟨_,y,rfl⟩ := y
    obtain ⟨_,z,rfl⟩ := z
    refine ⟨_,.useElim a b c x y z,?_⟩
    rw [plusRow,branch]
  | nil => exact ⟨_,.useNil,rfl⟩
  | cons _ h _ x y =>
    obtain ⟨_,x,rfl⟩ := x
    obtain ⟨_,y,rfl⟩ := y
    refine ⟨_,.useCons (by simpa only [Demand.input,live] using x) h y,?_⟩
    rw [plusRow,timesRow]
  | empty => exact ⟨_,.useEmpty,rfl⟩
  | branch h _ _ x y =>
    obtain ⟨_,x,rfl⟩ := x
    obtain ⟨_,y,rfl⟩ := y
    exact ⟨_,.useBranch h x y,rfl⟩

theorem usage : Route d s l t v ↔ ∃ u, Admit d s l t u ∧ proj u = v :=
  ⟨liftRoute,by rintro ⟨u,h,rfl⟩; exact lower h⟩

theorem term : Valid d s t a ↔ ∃ u, TermOK d s t a u := by
  constructor
  · rintro ⟨h,v,p,b⟩
    obtain ⟨u,k,rfl⟩ := liftRoute p
    exact ⟨u,h,k,(bound _ _).mpr b⟩
  · rintro ⟨u,h⟩
    exact ⟨h.typed,_,lower h.admit,(bound _ _).mp h.budget⟩

theorem least : Valid d s t a ↔ ∃ u, Closure.Holds (.ok d s t a u) := by
  simp only [term,Closure.acceptance]

theorem entry {i} : Entry d s i ↔ ItemOK d s i := by
  constructor
  · rintro ⟨h,⟨v,p⟩,b⟩
    obtain ⟨_,z,_⟩ := liftRoute p
    refine ⟨h,⟨_,z⟩,?_⟩
    intro x e
    obtain ⟨ty,g,_,r,k⟩ := b x e
    obtain ⟨u,q,rfl⟩ := liftRoute r
    rw [live]
    exact ⟨ty,g,u,q,fun f => (reuse _ _).mpr (k f)⟩
  · intro h
    obtain ⟨_,z⟩ := h.shown
    refine ⟨h.type,⟨_,lower z⟩,?_⟩
    intro x e
    have b := h.body x e
    rw [live] at b
    obtain ⟨ty,g,u,r,k⟩ := b
    exact ⟨ty,g,_,lower r,fun f => (reuse _ _).mp (k f)⟩

theorem moduleOK {is} : Module d is ↔ Built d is :=
  BuiltWith.congr fun _ => entry

end Yuta.Rebuilt
