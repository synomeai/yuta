import Yuta.Surface_Minimality
import Yuta.Kernel_Closure_Separation
import Yuta.Kernel_CodeTransport

/-! Fix the written term, scope and live flag. Compare the structural rights
of all its derivations, before erasure. The context of the placed term and
the names charged by the written term have different index spaces. -/
namespace Yuta.Minimality
open Yuta.Term Yuta.Metatheory Yuta.Admission Origin.Reference
variable {D : Fams} {S : Scope} {t a : Expr} {live : Bool} {u : Uses}

abbrev Rights (S : Scope) := Fin S.names.length → Need

def rights (S : Scope) (u : Uses) : Rights S := fun i => need (u i)

def holdsRight (p : Rights S) (k : Fin S.names.length × Permission) :=
  grants (p k.1) k.2

open scoped Facts in
/-- The competitor chooses its own derivation and usage. It need not
mention the answer of the checker, or even its inferred type. -/
def supports (D : Fams) (S : Scope) (live : Bool) (t : Expr) (p : Rights S) :=
  ∃ v, Admit D S live t v ∧ holdsRight (rights S v) ≤ holdsRight p

/-- Only the existence of a type is used for uniqueness. In particular
a conversion of the result cannot remove a necessary permission. -/
theorem derivation (w : Walk D S t)
    (ty : Yuta.Typing.Derivation Yuta.Typing.Selected (.ty D.sig S.ctx (S.at_ t) a))
    (use : Yuta.Typing.Derivation Yuta.Typing.Selected (.use (.placed D) S live t u)) :
    Least (supports D S live t) (holdsRight (S := S)) (rights S u) ∧
    ∀ k, required (supports D S live t) (holdsRight (S := S)) k ↔
      grants (need (u k.1)) k.2 := by
  refine realize _ _ _ _ ?_ (fun _ => Iff.rfl)
  intro p
  constructor
  · rintro ⟨v,h,pays⟩
    obtain rfl := w.usage_unique ⟨_,ty⟩ use h
    exact pays
  · exact fun h => ⟨u,use,h⟩

/-- A checked payload already contains the entire least permission profile.
The walk used for the proof is erased. -/
theorem issued {α : Type} {P : Uses → Prop} (ok : Yuta.Typing.Ready D.sig) (ctx : Known D S)
    (q : Issued D S t α live P) :
    Least (supports D S live t) (holdsRight (S := S)) (rights S q.cost.den) :=
  (derivation (walk ok ctx t) q.typed q.admit).1

/-- Keep exactly the positions needed for the placed term and its written
type, and independently the rights on original names. This does not
assert that the two index spaces coincide. -/
theorem joint (w : Walk D S t) (j : TermOK D S t a u) :
    Least (fun p : (Nat → Prop) × Rights S =>
      Yuta.Typing.Covers S.ctx (S.roots t a) p.1 ∧ supports D S true t p.2)
      (fun p => Sum.elim p.1 (holdsRight (S := S) p.2))
      ((fun i => i ∈ Yuta.Typing.dependencies S.ctx (S.roots t a)),rights S u) :=
  product _ _ (context ..) (derivation w j.typed j.admit).1

/-- Filling definitions can change the placed expression and its open
context. Every right forced on a written name is preserved and reflected. -/
theorem transport {T : Scope} (ok : Yuta.Typing.Ready D.sig) (src : Known D S) (dst : Known D T)
    (f : Follows D S T) (j : TermOK D S t a u)
    (i : Fin S.names.length) (k : Fin T.names.length) (same : i.val = k.val) (r : Permission) :
    required (supports D S true t) (holdsRight (S := S)) (i,r) ↔
    required (supports D T true t) (holdsRight (S := T)) (k,r) := by
  have h := f.term ok j
  rw [(derivation (walk ok src t) j.typed j.admit).2,
      (derivation (walk ok dst t) h.typed h.admit).2]
  exact iff_of_eq (congrArg (fun n => grants (need (u n)) r) same)

end Yuta.Minimality

namespace Yuta.Minimality
open Yuta.Term Yuta.Metatheory Yuta.Admission Closure.Separation Surface.Machine
open YutaUsage (Grant Fits)

private theorem ready : Yuta.Typing.Ready d.sig := (show Table d from Log.nil.tabled.table.2).ready
private def known : Known d s :=
  Known.bind ready Known.empty ⟨.reuse,.univ 1⟩ ⟨2,.univ⟩

/-- Two accepted programs emit the very same code under every target
algebra. Both have zero runtime demand on the only input, yet only the
second forces logical contraction. Even that single bit is unrecoverable. -/
theorem erasedGap {A : Type} (op : Emission.Ops A) (slots : List Bool) :
    ¬ ∃ test : A → Prop, ∀ (m : Grant) c v,
      Generates op d.sig s slots (drop m) c →
      TermOK d s (drop m) (.univ 1) v →
      (v 0).get 1 = .none →
      (test c ↔ required (supports d s true (drop m)) (holdsRight (S := s)) (⟨0,by decide⟩,.repeatLogical)) := by
  rintro ⟨test,law⟩
  have atMode (m : Grant) (free : Fits m 0) (ordinary : m ≠ .copied)
      (erased : (cost m 0).get 1 = .none) :
      test (op.beta op.empty op.empty) ↔ (cost m 0).get 0 = .many := by
    have j := Closure.acceptance.mp (paid m free ordinary)
    rw [law m _ _ (Origin.History.identical op slots m) j erased,
      (derivation (walk ready known _) j.typed j.admit).2]
    change ((cost m 0).get 0 == YutaUsage.Q.many) = true ↔ _
    exact beq_iff_eq
  have zero := atMode .index (by decide) (by decide) rfl
  have many := atMode (.ghostReuse) (by decide) (by decide) rfl
  cases zero.mp (many.mpr rfl)

end Yuta.Minimality
