import research.CSZ.Origins
import research.CSZ.OriginGrades
import research.CSZ.IncrementalCases
import YutaRun.Machine

namespace OriginCases
open Origins OriginGrades YutaCore YutaUsage

-- Index chooses the only acceptable live answer. Deleting it breaks totality.
def hide (_ : Bool) := ()
theorem noBranch : implement id (@Eq Bool) ∧ ¬ implement hide (@Eq Bool) := by
  refine ⟨⟨id,fun _ => rfl⟩,?_⟩
  rintro ⟨f,h⟩
  exact Bool.false_ne_true ((h false).trans (h true).symm)

-- The hidden evidence may depend on i although the observable plan cannot.
example : (∃ f : Unit → Unit, ∀ i : Bool, ∃ r, f (hide i) = () ∧ i = r) ∧
    ¬ ∃ r : Bool, ∀ i : Bool, i = r := by
  refine ⟨⟨id,fun i => ⟨i,rfl,rfl⟩⟩,?_⟩
  rintro ⟨r,h⟩
  exact Bool.false_ne_true ((h false).trans (h true).symm)

-- Each separate obligation has a uniform solution, the conjunction needs the index.
def dep (i a : Bool) := i = true ∨ a = false
def permission (i a : Bool) := i = false ∨ a = true
example : implement hide dep ∧ implement hide permission ∧
    implement id (fun i a => dep i a ∧ permission i a) ∧
    ¬ implement hide (fun i a => dep i a ∧ permission i a) := by
  refine ⟨⟨fun _ => false,fun _ => .inr rfl⟩,⟨fun _ => true,fun _ => .inr rfl⟩,
    ⟨id,by intro i; cases i <;> simp [dep,permission]⟩,?_⟩
  rintro ⟨f,h⟩
  have x := (h false).1
  have y := (h true).2
  simp [dep,permission,hide] at x y
  exact Bool.false_ne_true (x.symm.trans y)

-- Fixed two logical uses, one runtime use vs two runtime uses.
def mixed : Plan 1 := .pack (.pass .linear) (.pass .erased) (.var 0) (.var 0)
def twice : Plan 1 := .pack (.pass .linear) (.pass .linear) (.var 0) (.var 0)
example : mixed.demand 0 = grade 4 ∧ twice.demand 0 = grade 5 := by
  constructor <;> apply Grade.ext <;> intro i <;>
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
#guard mixed.reads 0 && twice.reads 0
#guard YutaRun.emit mixed != YutaRun.emit twice

-- A grade is a budget, not a trace of dynamic calls.
def free : Plan 1 := .var 0
def onceGhost : Plan 1 := .pack (.pass .erased) .index free .missing
def twoGhost : Plan 1 := .pack (.pass .erased) (.pass .erased) free free
#guard !onceGhost.reads 0 && !twoGhost.reads 0
#guard decide (Fits (.pass .erased) (onceGhost.demand 0))
#guard !decide (Fits (.pass .erased) (twoGhost.demand 0))
#guard !decide (Fits (.pass .linear) (onceGhost.demand 0))

-- Use the real yuta checker for open terms with one supplied resource.
def pairTy (b c : Mode) : Term 1 := .sigma b c (.univ 1) (.univ 1)
def attempt (b c a : Mode) :=
  let p := pairTy b c
  YutaCheck.check 12 (.bind .nil a (.univ 1)) (.pack p (.var 0) (.var 0)) p
abbrev L := Mode.pass .linear
abbrev E := Mode.pass .erased
abbrev U := Mode.pass .reuse
#guard (attempt L E U).toOption == some mixed
#guard (attempt L L U).toOption == some twice
#guard (attempt L E L).toOption.isNone
#guard (attempt E E E).toOption.isNone
#guard (attempt E E (.pass .ghostReuse)).toOption.isSome

-- Same ordinary read and same local usage, distinct rules for coexistence.
def exclusive (x y z : Bool) := ¬ (x = true ∧ y = true) ∧ z = (x || y)
def shared (x y z : Bool) := z = (x || y)
def token (x : Bool) := x = true
example : combine shared token token true ∧ ¬ combine exclusive token token true := by
  constructor
  · exact ⟨(true,true),⟨true,rfl,rfl,rfl⟩,rfl⟩
  · rintro ⟨⟨x,y⟩,⟨u,h,k,e⟩,_⟩
    exact e.1 ⟨h,k⟩

-- A uniform use of two names still needs a global allocation check.
#guard YutaLink.Tests.status (IncrementalCases.aliasesCached (fun _ => some ⟨0,0⟩)) ==
  some .collision
#guard YutaLink.Tests.status (IncrementalCases.aliasesCached (fun i => some ⟨0,i⟩)) == none

-- The generated subset need not be a free datatype.
def gen {X : Type} (zero : X) (step : X → X) (p : X → Prop) (x : X) :=
  x = zero ∨ ∃ y, p y ∧ step y = x
theorem generated {X : Type} (z : X) (s : X → X) : Mono (gen z s) := by
  rintro p q h x (e|⟨y,a,b⟩)
  · exact .inl e
  · exact .inr ⟨y,h y a,b⟩

example : (∀ x : Unit, mu (gen () id) x) ∧
    ¬ ∃ fold : Unit → Nat, ∀ x, fold (id x) = fold x + 1 := by
  refine ⟨fun x p h => h x (.inl rfl),?_⟩
  rintro ⟨f,h⟩
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (h ())

example : ¬ ∃ p : Unit → Prop, ∀ x, p x ↔ ¬ p x := by
  rintro ⟨p,h⟩
  have n : ¬ p () := fun a => (h ()).mp a a
  exact n ((h ()).mpr n)
#print axioms Origins.frameAdj
#print axioms Origins.uniform
#print axioms Origins.unfoldMu
#print axioms OriginGrades.exactFits
#print axioms OriginGrades.safeEq
#print axioms OriginGrades.subst
#print axioms OriginGrades.reads
end OriginCases

namespace OriginCases
open Origins YutaCore YutaUsage OriginGrades

-- Keep the erased index in the logical specification. Only the plan is uniform.
def law (i : Bool) (p : Plan 1) := i = true ∨ p.reads 0 = false
def asset (i : Bool) (p : Plan 1) := i = false ∨ p.reads 0 = true
def once (p : Plan 1) := (p.demand 0).get 0 = 1

theorem combined :
    (∃ p, ∀ i, law i p ∧ once p) ∧
    (∃ p, ∀ i, asset i p ∧ once p) ∧
    (∀ i, ∃ p, law i p ∧ asset i p ∧ once p) ∧
    ¬ ∃ p, ∀ i, law i p ∧ asset i p ∧ once p := by
  refine ⟨⟨onceGhost,fun _ => ⟨.inr rfl,rfl⟩⟩,
    ⟨free,fun _ => ⟨.inr rfl,rfl⟩⟩,?_,?_⟩
  · intro i
    cases i
    · exact ⟨onceGhost,.inr rfl,.inl rfl,rfl⟩
    · exact ⟨free,.inl rfl,.inr rfl,rfl⟩
  · rintro ⟨p,h⟩
    have x := (h false).1
    have y := (h true).2.1
    simp [law,asset] at x y
    exact Bool.false_ne_true (x.symm.trans y)

#print axioms Origins.erasedService
#print axioms OriginGrades.exactCount
end OriginCases

namespace OriginCases
open YutaCore YutaUsage
#guard (YutaCheck.check 12 (.bind .nil E (.univ 1))
  (.pack (pairTy E .index) (.var 0) (.univ 0)) (pairTy E .index)).toOption == some onceGhost
#guard (YutaCheck.check 12 (.bind .nil L (.univ 1)) (.var 0) (.univ 1)).toOption == some free
end OriginCases
