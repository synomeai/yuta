import Yuta.Kernel.M1.Admission

/-! Computations that come with the rule they realize. -/
namespace M1.Total
open UK2 UK3
open YutaUsage (Fits Mode)

-- The data field is executable. Its contract relates each output to the rule.
structure Real {α : Type} (r : Rule α) where
  run : Option α
  iff_run : ∀ x, run = some x ↔ r x

namespace Real
variable {α β : Type} {p : Rule α} {q : α → Rule β}

def done (x : α) : Real (yields x) := ⟨some x,by simp [yields]⟩
def lookup (x : Option α) : Real (found x) := ⟨x,fun _ => Iff.rfl⟩
def fail : Real (reject (α := α)) := ⟨none,by simp [reject]⟩
def impossible (h : ∀ x, ¬ p x) : Real p := ⟨none,by simp [h]⟩

def seq (a : Real p) (b : ∀ x, Real (q x)) : Real (thenR p q) :=
  ⟨a.run.bind fun x => (b x).run,by
    intro y
    simp only [Option.bind_eq_some_iff,iff_run,thenR]⟩

/-- As `seq`, when the next step needs to know that the first one succeeded. -/
def seqWith (a : Real p) (b : ∀ x, p x → Real (q x)) : Real (thenR p q) := by
  cases e : a.run with
  | none => exact impossible fun _ ⟨x,h,_⟩ => by rw [(a.iff_run x).mpr h] at e; contradiction
  | some x =>
    have h := (a.iff_run x).mp e
    exact ⟨(b x h).run,fun y => ((b x h).iff_run y).trans ⟨fun k => ⟨x,h,k⟩,fun ⟨z,i,k⟩ => by
      cases Option.some.inj (e.symm.trans ((a.iff_run z).mpr i)); exact k⟩⟩

def under {c : Prop} (test : Decidable c) (b : c → Real p) : Real (require c p) := by
  cases test with
  | isTrue h => exact ⟨(b h).run,by simp [require,h,iff_run]⟩
  | isFalse h => exact impossible fun _ v => h v.1

def guardR {c : Prop} (test : Decidable c) (b : Unit → Real p) : Real (require c p) :=
  under test fun _ => b ()

def satisfies {test : α → Prop} (a : Real p) (dec : ∀ x, Decidable (test x)) :
    Decidable (∃ x, p x ∧ test x) := by
  cases e : a.run with
  | none => exact .isFalse fun ⟨_,h,_⟩ => by rw [(a.iff_run _).mpr h] at e; contradiction
  | some u =>
    cases dec u with
    | isTrue h => exact .isTrue ⟨u,(a.iff_run _).mp e,h⟩
    | isFalse h =>
      apply isFalse
      rintro ⟨v,j,b⟩
      cases Option.some.inj (e.symm.trans ((a.iff_run _).mpr j))
      exact h b

def existsR (a : Real p) : Decidable (∃ x, p x) := by
  cases e : a.run with
  | some x => exact .isTrue ⟨x,(a.iff_run x).mp e⟩
  | none => exact .isFalse fun ⟨x,h⟩ => by rw [(a.iff_run x).mpr h] at e; contradiction

def piR {p' : Rule Expr} (a : Real p') {f : Mode → Rule Uses} (b : ∀ x, Real (f x)) :
    Real (viaPi p' f) := by
  unfold viaPi
  refine seq a ?_
  intro x
  cases x <;> first | exact fail | exact b _

def pairR {p' : Rule Expr} (a : Real p') {f : Mode → Mode → Expr → Expr → Rule Uses}
    (b : ∀ x y s t, Real (f x y s t)) : Real (viaPair p' f) := by
  unfold viaPair
  refine seq a ?_
  intro x
  cases x <;> first | exact fail | exact b _ _ _ _

/-- The one pair type that a head can have is known already. -/
def atPair {p' : Rule Expr} {q : Mode → Mode → Expr → Expr → Rule Uses} {b c a e}
    (hit : p' (.sigma b c a e)) (only : ∀ n, p' n → .sigma b c a e = n) (r : Real (q b c a e)) :
    Real (viaPair p' q) := ⟨r.run,fun u => (r.iff_run u).trans
  ⟨fun h => ⟨_,hit,h⟩,fun ⟨n,k,h⟩ => by cases only n k; exact h⟩⟩

end Real
end M1.Total
