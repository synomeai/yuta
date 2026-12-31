import Yuta.Kernel.ScopeStrengthening
import Yuta.Kernel.Module
import Yuta.Kernel.Revision

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Yuta.Typing
variable {D : Fams} {S U : Scope} {t a : Expr} {xs ys zs : List Item}

/-- Fixed signature. These are open context positions after substitution,
not a list of definitions that may safely change before substitution. -/
def Scope.roots (s : Scope) (x A : Expr) :=
  footprint (s.at_ x) ||| footprint (s.at_ A)

def CheckedTerm.required (_ : CheckedTerm D S t a) :=
  dependencies S.ctx (S.roots t a)

theorem CheckedTerm.required_iff (j : CheckedTerm D S t a) (i : Nat) :
    i ∈ j.required ↔ ∀ p, Covers S.ctx (S.roots t a) p → p i :=
  Yuta.Typing.dependencies_iff ..

/-- Compute the projected judgment once and retain the original indices. -/
def CheckedTerm.projectCtx (_ : CheckedTerm D S t a) :=
  let (ids,g,s) := projection S.ctx (S.roots t a)
  (ids, g, run s (S.at_ t), run s (S.at_ a))

theorem CheckedTerm.projectCtx_ok (ok : Ready D.sig) (k : Known D S) (j : CheckedTerm D S t a) :
    let (ids,g,x,A) := j.projectCtx
    ids.length = g.length ∧ Formed D.sig g ∧ Types D.sig g x A ∧ TypeOf D.sig g A :=
  ⟨dependencies_length ..,j.strengthen ok k⟩

theorem Filling.trans (f : Filling D xs ys) (g : Filling D ys zs) : Filling D xs zs := by
  induction g with
  | refl => exact f
  | step h _ ih => exact .step h ih

theorem Follows.checked (ok : Ready D.sig) (f : Follows D S U)
    (j : CheckedTerm D S t a) : CheckedTerm D U t a := by
  have ext : Extends D .same S U := ⟨U,f,fun _ => rfl,rfl,rfl⟩
  have eq : run Ren.same.sub = id := idRun
  simpa only [eq,id_eq] using ext.checked ok j (fun _ _ e => by cases e)

/-- Preserve the annotation as well as the checked body and its budget. -/
theorem Filling.checked (T : Table D) (built : Built D xs) (f : Filling D xs ys)
    (j : CheckedTerm D (scope xs) t a) : Built D ys ∧ CheckedTerm D (scope ys) t a :=
  f.transport T built (fun S => CheckedTerm D S t a) (fun m => m.checked T.ready) j

/-- Both branches start at the same checked open judgment. No claim about
equality of results or about judgments obtained only after the old fill. -/
theorem Filling.exchangeChecked (T : Table D) (built : Built D xs)
    (old : Filling D xs ys) (new : Filling D xs zs) (j : CheckedTerm D (scope xs) t a) :
    CheckedTerm D (scope ys) t a ∧ CheckedTerm D (scope zs) t a :=
  ⟨(old.checked T built j).2,(new.checked T built j).2⟩

private theorem Filling.underItem (i : Item) (f : Filling D xs ys) :
    Filling D (i::xs) (i::ys) := by
  induction f with
  | refl => exact .refl _
  | @step late _ _ _ _ h _ ih => exact .step (late := i::late) h ih

/-- Filling an arbitrary destination interface preserves every existing
definition. This part is independent of how its names were transported. -/
theorem fillBodies_filling (late base : List Item) (bs : List (Option Expr))
    (h : Built D (fillBodies late bs ++ base)) :
    Filling D (late ++ base) (fillBodies late bs ++ base) := by
  induction late generalizing bs with
  | nil => exact .refl _
  | cons i is ih =>
    simp only [fillBodies,List.cons_append] at h ⊢
    cases h with
    | cons prev ok =>
      have f := ih bs.tail prev
      split at ok
      · rename_i t hole hit
        cases i with
        | mk m ty body =>
          cases hole
          exact .step (late := []) ok (f.underItem _)
      · exact f.underItem _

theorem Linked.revise_filling (T : Table D) (start : Linked D xs)
    (late : List Item) (h : Prepared D (late ++ xs)) (bs : List (Option Expr))
    {l} (hit : start.revise T late h bs = some l) :
    Filling D (renamed start.ren late ++ start.out.items) l.out.items := by
  have eq := start.revise_exact T late h bs
  rw [hit] at eq
  have built := l.out.built
  rw [eq.2] at built ⊢
  exact fillBodies_filling (renamed start.ren late) _ bs built

/-- Transport the prepared suffix before choosing any implementations. -/
theorem Linked.over (T : Table D) (start : Linked D xs)
    (late : List Item) (h : Prepared D (late ++ xs)) :
    Built D (renamed start.ren late ++ start.out.items) ∧
    Extends D (along start.ren late) (scope (late ++ xs))
      (scope (renamed start.ren late ++ start.out.items)) :=
  Built.over T start.out.built (by rw [← start.out.eq]; exact start.ext) h.built

/-- For a judgment checked before linking, only the new names of the
open interface affect acceptance. The chosen bodies do not enter this test. -/
theorem Linked.revise_checked_iff (T : Table D) (start : Linked D xs)
    (late : List Item) (h : Prepared D (late ++ xs))
    (j : CheckedTerm D (scope (late ++ xs)) t a)
    {bs l} (hit : start.revise T late h bs = some l) :
    CheckedTerm D l.out.scope (run l.ren.sub t) (run l.ren.sub a) ↔
      ∀ i m, (along start.ren late).back i = none →
        (scope (renamed start.ren late ++ start.out.items)).names[i]? = some m →
        YutaUsage.Fits m 0 := by
  have shape := start.revise_exact T late h bs
  rw [hit] at shape
  have fill := start.revise_filling T late h bs hit
  have names := (fill.transport T (start.over T late h).1
    (fun s => s.names = (scope (renamed start.ren late ++ start.out.items)).names)
    (by intro S U f e; cases f; exact e) rfl).2
  rw [l.ext.checked_iff T.ready l.out.known j,shape.1,l.out.eq,names]

/-- Reuse one open judgment across two successful calls to the real reviser. -/
theorem Linked.exchange (T : Table D) (start : Linked D xs)
    (late : List Item) (h : Prepared D (late ++ xs))
    (j : CheckedTerm D (scope (renamed start.ren late ++ start.out.items)) t a)
    {bs cs l l'} (old : start.revise T late h bs = some l)
    (new : start.revise T late h cs = some l') :
    CheckedTerm D (scope l.out.items) t a ∧ CheckedTerm D (scope l'.out.items) t a :=
  Filling.exchangeChecked T (start.over T late h).1 (start.revise_filling T late h bs old)
    (start.revise_filling T late h cs new) j

end Yuta.Admission
