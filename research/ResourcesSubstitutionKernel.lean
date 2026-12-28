import research.ResourcesSubstitutionJudgment
import research.ResourcesSubstitutionExact
import research.ResourcesPathEquivalence

namespace Yuta.Structural
open UK2 UK3 OneContext Param
variable {d : Fams} {s : Scope} {l : Bool} {t a : Expr} {v : Origin.Row}

theorem toOld (p : Route d s l t v) : Rebuilt.Route d s l t v := by
  induction p using Route.rec
    (motive_2 := fun s l bs xs v _ => Rebuilt.Args d s l bs xs v)
    (motive_3 := fun s l n k cs ps _ => Rebuilt.Arms d s l n k cs ps) with
  | var h => exact .var h
  | univ => exact .univ
  | pi h _ _ x y => exact .pi ((exactAsk _ _ _).mp h) x y
  | sigma h k _ _ x y => exact .sigma ((exactAsk _ _ _).mp h) ((exactAsk _ _ _).mp k) x y
  | lam h _ _ r x y =>
    simp only [permit_iff,capture_eq] at r
    exact .lam ((exactAsk _ _ _).mp h) x y r
  | redex a b c e _ _ _ r x y z =>
    simp only [permit_iff] at r
    simp only [carries] at y
    rw [via_eq]
    exact .redex ((exactAsk _ _ _).mp a) b c ((exactGive _ _ _ _).mp e) x y z r
  | app a b _ _ r x y =>
    simp only [carries] at y
    rw [via_eq]
    exact .app a b x y ((exactGive _ _ _ _).mp r)
  | pack a _ _ _ b c x y z =>
    simp only [carries] at y z
    simp only [via_eq]
    exact .pack a x y z ((exactGive _ _ _ _).mp b) ((exactGive _ _ _ _).mp c)
  | split a b _ _ _ r x y z =>
    simp only [permit_iff] at r
    exact .split a b x y z r
  | fam a _ b x => exact .fam a x ((exactFill _ _ _ _).mp b)
  | intro a b _ c x => exact .intro a b x ((exactFill _ _ _ _).mp c)
  | elim a b c _ _ _ x y z =>
    rw [arms_eq]
    exact .elim a b c x y z
  | nil => exact .nil
  | cons _ h _ x y =>
    simp only [carries] at x
    rw [via_eq]
    exact .cons x ((exactGive _ _ _ _).mp h) y
  | empty => exact .empty
  | branch h _ _ x y => exact .branch h x y

theorem fromOld (p : Rebuilt.Route d s l t v) : Route d s l t v := by
  induction p using Rebuilt.Route.rec
    (motive_2 := fun s l bs xs v _ => Args d s l bs xs v)
    (motive_3 := fun s l n k cs ps _ => Arms d s l n k cs ps) with
  | var h => exact .var h
  | univ => exact .univ
  | pi h _ _ x y => exact .pi ((exactAsk _ _ _).mpr h) x y
  | sigma h k _ _ x y => exact .sigma ((exactAsk _ _ _).mpr h) ((exactAsk _ _ _).mpr k) x y
  | lam h _ _ r x y =>
    simp only [← permit_iff,← capture_eq] at r
    exact .lam ((exactAsk _ _ _).mpr h) x y r
  | redex a b c e _ _ _ r x y z =>
    simp only [← permit_iff] at r
    simp only [← carries] at y
    rw [← via_eq]
    exact .redex ((exactAsk _ _ _).mpr a) b c ((exactGive _ _ _ _).mpr e) x y z r
  | app a b _ _ r x y =>
    simp only [← carries] at y
    rw [← via_eq]
    exact .app a b x y ((exactGive _ _ _ _).mpr r)
  | pack a _ _ _ b c x y z =>
    simp only [← carries] at y z
    simp only [← via_eq]
    exact .pack a x y z ((exactGive _ _ _ _).mpr b) ((exactGive _ _ _ _).mpr c)
  | split a b _ _ _ r x y z =>
    simp only [← permit_iff] at r
    exact .split a b x y z r
  | fam a _ b x => exact .fam a x ((exactFill _ _ _ _).mpr b)
  | intro a b _ c x => exact .intro a b x ((exactFill _ _ _ _).mpr c)
  | elim a b c _ _ _ x y z =>
    rw [← arms_eq]
    exact .elim a b c x y z
  | nil => exact .nil
  | cons _ h _ x y =>
    simp only [← carries] at x
    rw [← via_eq]
    exact .cons x ((exactGive _ _ _ _).mpr h) y
  | empty => exact .empty
  | branch h _ _ x y => exact .branch h x y

theorem route : Route d s l t v ↔ Rebuilt.Route d s l t v := ⟨toOld,fromOld⟩

theorem term : Valid d s t a ↔ ∃ u, TermOK d s t a u := by
  rw [← Rebuilt.term]
  simp only [Valid,Rebuilt.Valid,route,budget_eq]

theorem least : Valid d s t a ↔ ∃ u, Closure.Holds (.ok d s t a u) := by
  simp only [term,Closure.acceptance]

theorem entry {i} : Entry d s i ↔ ItemOK d s i := by
  rw [← Rebuilt.entry]
  simp only [Entry,Rebuilt.Entry,route,carries,reusable_eq,exactGive]

theorem moduleOK {is} : Module d is ↔ Built d is := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons _ e ih => exact .cons ih (entry.mp e)
  · intro h
    induction h with
    | nil => exact .nil
    | cons _ e ih => exact .cons ih (entry.mpr e)

end Yuta.Structural
