import research.RootReduction
import research.JudgmentSchema

namespace Yuta.Foundation
open Yuta.Term Yuta.Metatheory Yuta.Admission Schema
open Yuta.Primitive (Path basePath)

-- Only the new relation, the fixed declaration/usage language and structural
-- data enter the right hand sides of these definitions.
def derived : API := ⟨Common,Path Step,Ty Common⟩
def Accepts (d : Fams) (s : Scope) (x a : Expr) (u : Uses) :=
  derived.ty d.sig s.ctx (s.at_ x) (s.at_ a) ∧
  Use derived d s true x u ∧ Yuta.Typing.Budget s.frame u

private def reference : API := ⟨Join,Star,Yuta.Typing.Types⟩

theorem typing : Ty Join = Yuta.Typing.Types := by
  funext d g t a
  apply propext
  constructor
  · intro j
    induction j using Ty.rec
      (motive_2 := fun g a b c _ => Yuta.Typing.Insts d g a b c)
      (motive_3 := fun g a b c d₁ e f _ => Yuta.Typing.Arms d g a b c d₁ e f) <;>
      constructor! <;> assumption
  · intro j
    induction j using Yuta.Typing.Types.induct
      (motive_2 := fun g a b c _ => Args Join d g a b c)
      (motive_3 := fun g a b c d₁ e f _ => CasesOK Join d g a b c d₁ e f) <;>
      constructor! <;> assumption

private theorem usage : Use reference = Admit := by
  funext d g t a u
  apply propext
  constructor
  · intro j
    induction j using Use.rec
      (motive_2 := fun g a b c v _ => Hands d g a b c v)
      (motive_3 := fun g a b c d₁ e _ => Branches d g a b c d₁ e) with
    -- These rules unpack the universe witness in IsType.
    | redex h0 h1 h2 h3 _ _ _ h7 h4 h5 h6 => exact .redex h0 h1 h2 h3 h4 h5 h6 h7
    | split h0 h1 _ _ _ h5 h2 h3 h4 => exact .split h0 h1 h2 h3 h4 h5
    | _ => constructor! <;> assumption
  · intro j
    induction j using Admit.induct
      (motive_2 := fun g a b c v _ => Pass reference d g a b c v)
      (motive_3 := fun g a b c d₁ e _ => BillsOK reference d g a b c d₁ e) <;>
      constructor! <;> assumption

theorem reconstructed : derived = reference := by
  have c : Common = Join := funext fun _ => funext fun _ => propext common
  have p : Path Step = Star := by
    rw [step_eq]
    exact funext fun _ => funext fun _ => propext basePath
  unfold derived reference
  rw [c,p,typing]

theorem term {d : Fams} {s : Scope} {x a : Expr} {u : Uses} :
    Accepts d s x a u ↔ TermOK d s x a u := by
  unfold Accepts
  rw [reconstructed,usage]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.typed,h.admit,h.budget⟩⟩
end Yuta.Foundation

namespace Yuta.Foundation
open Yuta.Term Yuta.Metatheory Yuta.Admission Schema

def Entry (d : Fams) (s : Scope) (i : Item) :=
  IsType derived d.sig s.ctx (s.at_ i.ty) ∧
  (∃ u, Use derived d s false i.ty u) ∧
  ∀ t, i.body = some t → derived.ty d.sig s.ctx (s.at_ t) (s.at_ i.ty) ∧
    GivesQ derived d.sig s.ctx i.mode (s.at_ t) ∧
    ∃ u, Use derived d s i.mode.consumes t u ∧
      (i.mode.consumes = true → Yuta.Typing.Reusable s.frame u)

def Entries (d : Fams) : List Item → Prop
  | [] => True
  | i::xs => Entries d xs ∧ Entry d (scope xs) i

theorem entry {d s i} : Entry d s i ↔ ItemOK d s i := by
  unfold Entry
  rw [reconstructed,usage]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.type,h.shown,h.body⟩⟩

theorem entries {d xs} : Entries d xs ↔ Built d xs := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => trivial⟩
  | cons i xs ih =>
    rw [Entries,ih,entry]
    constructor
    · exact fun h => .cons h.1 h.2
    · intro h; cases h with | cons l r => exact ⟨l,r⟩
end Yuta.Foundation
