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
      (motive_3 := fun g a b c d₁ e f _ => Yuta.Typing.Arms d g a b c d₁ e f) with
    | var h0 => exact .var h0
    | global h0 => exact .global h0
    | univ => exact .univ
    | pi _ _ h0 h1 => exact .pi h0 h1
    | sigma _ _ h0 h1 => exact .sigma h0 h1
    | lam _ _ h0 h1 => exact .lam h0 h1
    | app _ h1 _ h0 h2 => exact .app h0 h1 h2
    | pack _ h1 _ h0 h2 => exact .pack h0 h1 h2
    | split _ h1 _ _ h0 h2 h3 => exact .split h0 h1 h2 h3
    | fam h0 _ h1 => exact .fam h0 h1
    | intro h0 h1 _ h2 => exact .intro h0 h1 h2
    | elim h0 h1 h2 _ h4 h5 h6 _ _ h3 h7 h8 => exact .elim h0 h1 h2 h3 h4 h5 h6 h7 h8
    | conv _ h1 h0 => exact .conv h0 h1
    | nil => exact .nil
    | cons _ _ h0 h1 => exact .cons h0 h1
    | empty => exact .empty
    | branch h0 h1 _ _ h2 h3 => exact .branch h0 h1 h2 h3
  · intro j
    induction j using Yuta.Typing.Types.induct
      (motive_2 := fun g a b c _ => Args Join d g a b c)
      (motive_3 := fun g a b c d₁ e f _ => CasesOK Join d g a b c d₁ e f) with
    | var h0 => exact .var h0
    | global h0 => exact .global h0
    | univ => exact .univ
    | pi _ _ h0 h1 => exact .pi h0 h1
    | sigma _ _ h0 h1 => exact .sigma h0 h1
    | lam _ _ h0 h1 => exact .lam h0 h1
    | app _ h1 _ h0 h2 => exact .app h0 h1 h2
    | pack _ h1 _ h0 h2 => exact .pack h0 h1 h2
    | split _ h1 _ _ h0 h2 h3 => exact .split h0 h1 h2 h3
    | fam h0 _ h1 => exact .fam h0 h1
    | intro h0 h1 _ h2 => exact .intro h0 h1 h2
    | elim h0 h1 h2 _ h4 h5 h6 _ _ h3 h7 h8 => exact .elim h0 h1 h2 h3 h4 h5 h6 h7 h8
    | conv _ h1 h0 => exact .conv h0 h1
    | nil => exact .nil
    | cons _ _ h0 h1 => exact .cons h0 h1
    | empty => exact .empty
    | branch h0 h1 _ _ h2 h3 => exact .branch h0 h1 h2 h3
private theorem usage : Use reference = Admit := by
  funext d g t a u
  apply propext
  constructor
  · intro j
    induction j using Use.rec
      (motive_2 := fun g a b c v _ => Hands d g a b c v)
      (motive_3 := fun g a b c d₁ e _ => Branches d g a b c d₁ e) with
    | var h0 => exact .useVar h0
    | univ => exact .useUniv
    | pi h0 _ _ h1 h2 => exact .usePi h0 h1 h2
    | sigma h0 h1 _ _ h2 h3 => exact .useSigma h0 h1 h2 h3
    | lam h0 _ _ h3 h1 h2 => exact .useLam h0 h1 h2 h3
    | redex h0 h1 h2 h3 _ _ _ h7 h4 h5 h6 => exact .redex h0 h1 h2 h3 h4 h5 h6 h7
    | app h0 h1 _ _ h4 h2 h3 => exact .useApp h0 h1 h2 h3 h4
    | pack h0 _ _ _ h4 h5 h1 h2 h3 => exact .usePack h0 h1 h2 h3 h4 h5
    | split h0 h1 _ _ _ h5 h2 h3 h4 => exact .split h0 h1 h2 h3 h4 h5
    | fam h0 _ h2 h1 => exact .useFam h0 h1 h2
    | intro h0 h1 _ h3 h2 => exact .useIntro h0 h1 h2 h3
    | elim h0 h1 h2 _ _ _ h3 h4 h5 => exact .useElim h0 h1 h2 h3 h4 h5
    | nil => exact .useNil
    | cons _ h1 _ h0 h2 => exact .useCons h0 h1 h2
    | empty => exact .useEmpty
    | branch h0 _ _ h1 h2 => exact .useBranch h0 h1 h2
  · intro j
    induction j using Admit.induct
      (motive_2 := fun g a b c v _ => Pass reference d g a b c v)
      (motive_3 := fun g a b c d₁ e _ => BillsOK reference d g a b c d₁ e) with
    | var h0 => exact .var h0
    | univ => exact .univ
    | pi h0 _ _ h1 h2 => exact .pi h0 h1 h2
    | sigma h0 h1 _ _ h2 h3 => exact .sigma h0 h1 h2 h3
    | lam h0 _ _ h3 h1 h2 => exact .lam h0 h1 h2 h3
    | redex h0 h1 h2 h3 _ _ _ h7 h4 h5 h6 => exact .redex h0 h1 h2 h3 h4 h5 h6 h7
    | app h0 h1 _ _ h4 h2 h3 => exact .app h0 h1 h2 h3 h4
    | pack h0 _ _ _ h4 h5 h1 h2 h3 => exact .pack h0 h1 h2 h3 h4 h5
    | split h0 h1 _ _ _ h5 h2 h3 h4 => exact .split h0 h1 h2 h3 h4 h5
    | fam h0 _ h2 h1 => exact .fam h0 h1 h2
    | intro h0 h1 _ h3 h2 => exact .intro h0 h1 h2 h3
    | elim h0 h1 h2 _ _ _ h3 h4 h5 => exact .elim h0 h1 h2 h3 h4 h5
    | nil => exact .nil
    | cons _ h1 _ h0 h2 => exact .cons h0 h1 h2
    | empty => exact .empty
    | branch h0 _ _ h1 h2 => exact .branch h0 h1 h2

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
