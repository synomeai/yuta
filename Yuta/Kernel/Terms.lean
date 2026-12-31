import Yuta.Kernel.Typing

/-! The rules of the form with one context.

    Γ ::= · | Γ, x :ᵐ A [:= t]

A term is written with the names of Γ. It is typed with every visible body in
its place, over the entries that have no body, and it pays for the names. A
redex `(λ x. e) t` is the second way to put a body into the context. An entry is
accepted by `ItemOK`, a module by `Built`, a term over it by `TermOK`. -/

namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Grant Fits Calls)

/-- An entry as it is written: `x :ᵐ A` or `x :ᵐ A := t`. -/
structure Item where
  mode : Grant
  ty : Expr
  body : Option Expr := none

def Scope.add (S : Scope) (i : Item) : Scope := match i.body with
  | none => S.bind ⟨i.mode,S.at_ i.ty⟩
  | some t => S.put i.mode (S.at_ t)

def scope : List Item → Scope
  | [] => {}
  | i::is => (scope is).add i

/-- What an entry must satisfy. No entry asks for evidence that its own values
can be copied: a body stands at every mention. -/
structure ItemOK (D : Fams) (S : Scope) (i : Item) : Prop where
  type : TypeOf D.sig S.ctx (S.at_ i.ty)
  shown : ∃ u, Admit D S false i.ty u
  body : ∀ t, i.body = some t → Types D.sig S.ctx (S.at_ t) (S.at_ i.ty) ∧ Gives D.sig S.ctx i.mode (S.at_ t) ∧
    ∃ u, Admit D S i.mode.consumes t u ∧ (i.mode.consumes = true → Reusable S.frame u)

/-- Check each declaration in the scope of its predecessors. -/
inductive BuiltWith (P : Scope → Item → Prop) : List Item → Prop where
  | nil : BuiltWith P []
  | cons : BuiltWith P is → P (scope is) i → BuiltWith P (i::is)

abbrev Built (D : Fams) := BuiltWith (ItemOK D)

variable {P Q : Scope → Item → Prop} {items : List Item} in
theorem BuiltWith.map (h : BuiltWith P items)
    (step : ∀ {s i}, P s i → Q s i) : BuiltWith Q items := by
  induction h with
  | nil => exact .nil
  | cons _ e ih => exact .cons ih (step e)

/-- The equivalence need only hold in scopes already accepted by P. -/
theorem BuiltWith.congr {P Q : Scope → Item → Prop} {items : List Item}
    (step : ∀ {is i}, BuiltWith P is → (P (scope is) i ↔ Q (scope is) i)) :
    BuiltWith P items ↔ BuiltWith Q items := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons a j ih => exact .cons ih ((step a).mp j)
  · intro h
    induction h with
    | nil => exact .nil
    | cons _ j ih => exact .cons ih ((step ih).mpr j)

/-- The table of families is closed: what a family needs of a Spec is a parameter. -/
structure Table (D : Fams) : Prop where
  ready : Ready D.sig
  plain : Plain D.sig
  closed : D.sig.holes = []

/-- A query about a written term. Placement can discard an argument, so
only the type relation works on the placed expression. A query need not
require witnesses for both relations. -/
abbrev Judgment (D : Fams) (S : Scope) (t : Expr)
    (ask : (Expr → Prop) → (Bool → Uses → Prop) → Prop) : Prop :=
  ask (Types D.sig S.ctx (S.at_ t)) (fun live => Admit D S live t)

/-- A term of the written type `a`, accepted over a module. -/
abbrev TermOK (D : Fams) (S : Scope) (t a : Expr) (u : Uses) : Prop :=
  Judgment D S t fun ty use => ty (S.at_ a) ∧ use true u ∧ Budget S.frame u

namespace TermOK
variable {D : Fams} {S : Scope} {t a : Expr} {u : Uses}

theorem typed (h : TermOK D S t a u) : Types D.sig S.ctx (S.at_ t) (S.at_ a) := h.1
theorem admit (h : TermOK D S t a u) : Admit D S true t u := h.2.1
theorem budget (h : TermOK D S t a u) : Budget S.frame u := h.2.2

end TermOK
end Yuta.Admission
