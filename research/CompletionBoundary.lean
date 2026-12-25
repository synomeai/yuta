import research.OpenCorrectness
import research.HoleCases
import YutaCore.Integration
import research.K76Interaction

namespace CompletionBoundary
open OpenCorrectness
variable {A B C H : Type}

-- b. Graphs of partial constructions are single-valued relations.
def graph (x : A → Option C) (a : A) (c : C) := x a = some c

theorem functional (x : A → Option C) (a : A) (c d : C)
    (p : graph x a c) (q : graph x a d) : c = d :=
  Option.some.inj (p.symm.trans q)

theorem notEverySpec : ¬ ∃ x : Unit → Option Bool, ∀ c, graph x () c := by
  rintro ⟨x,h⟩
  exact Bool.false_ne_true (functional x () _ _ (h false) (h true))

theorem allTests (x y : A → Option C) :
    (∀ S a, accepts S x a ↔ accepts S y a) ↔ x = y := by
  constructor
  · intro h
    funext a
    have same (c : C) : x a = some c ↔ y a = some c := by
      simpa [accepts] using h (· = c) a
    cases eq : x a with
    | some c => exact ((same c).mp eq).symm
    | none =>
      cases e : y a with
      | none => rfl
      | some c => cases eq.symm.trans ((same c).mpr e)
  · rintro rfl _ _
    rfl

theorem oneTest :
    (∀ a : Unit, accepts (fun _ => True) (fun _ => some true) a ↔
      accepts (fun _ => True) (fun _ => some false) a) ∧
    (fun _ : Unit => some true) ≠ (fun _ => some false) := by
  exact ⟨by simp [accepts],fun h => Bool.false_ne_true (Option.some.inj (congrFun h ()).symm)⟩

-- c. Check both legs, including intermediate resource obligations.
section
open YutaCore YutaUsage
variable {n m k : Nat} {g : Ctx n} {h : Ctx m} {d : Ctx k}
  {t T : Term n} {p : Plan n} {s : Sub n m} {r : Plan.Images n m}
  {u : Sub m k} {f : Plan.Images m k}

theorem typedResidual (a : Accepted g t T p)
    (b : Admissible g h s r p) (c : Admissible h d u f (p.replace r))
    (S : Term k → Plan k → Prop) :
    (Accepted d (sub (sub u ∘ s) t) (sub (sub u ∘ s) T) (p.replace (Plan.replace f ∘ r)) ∧
     S (sub (sub u ∘ s) t) (p.replace (Plan.replace f ∘ r))) ↔
    S (sub u (sub s t)) ((p.replace r).replace f) := by
  rw [and_iff_right (a.staged b c), sub_sub, Plan.replace_comp]

-- Both permutations obey the same type and linearity. Only one
-- returns the two named inputs in the specified order.
open HoleSearch.Cases in
theorem swapChoice :
    let sig : Term 2 := .sigma lin lin (.univ 0) (.univ 0)
    let ordered : Term 2 := .pack sig (.var 0) (.var 1)
    let swapped : Term 2 := .pack sig (.var 1) (.var 0)
    (YutaCheck.check 1 (ctx lin lin) ordered sig).isOk = true ∧
    (YutaCheck.check 1 (ctx lin lin) swapped sig).isOk = true ∧
    ordered ≠ swapped := by
  exact ⟨rfl,rfl,fun e => by cases e⟩
end

-- d. Classify a user-supplied test on independently enumerated extensions.
inductive Status where
  | empty | guaranteed | impossible | mixed
  deriving DecidableEq, Repr

def classify (xs : List A) (p : A → Bool) : Status :=
  if xs.isEmpty then .empty else if xs.all p then .guaranteed
  else if xs.any p then .mixed else .impossible

theorem guaranteed (xs : List A) (p : A → Bool) :
    classify xs p = .guaranteed ↔ xs ≠ [] ∧ ∀ x ∈ xs, p x = true := by
  cases xs with
  | nil => simp [classify]
  | cons a xs => simp [classify]; split <;> simp_all

theorem bounds (D : A → Prop) (lo hi : List A) (p : A → Bool)
    (sound : ∀ a ∈ lo, D a) (cover : ∀ a, D a → a ∈ hi)
    (found : lo ≠ []) (pass : hi.all p = true) :
    inhabited D ∧ safe D (fun x => p x = true) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil lo found
  exact ⟨⟨x,sound x hx⟩, fun y dy => List.all_eq_true.mp pass y (cover y dy)⟩

-- e. Fix a shared public choice h. Independent providers can publish
-- their full projections iff swapping at that same h preserves validity.
theorem splitAt (R : H → A × B → Prop) :
    (∀ h a b, R h (a,b) ↔ YutaLang.Relation.possible (R h) Prod.fst a ∧ YutaLang.Relation.possible (R h) Prod.snd b) ↔
    (∀ h x y, R h x → R h y → R h (x.1,y.2)) :=
  forall_congr' fun h => YutaLang.Relation.factor (R h)

theorem parity :
    (∀ a b : Bool, ∃ c : Bool, xor a b = c) ∧
    (∀ a c : Bool, ∃ b : Bool, xor a b = c) ∧
    (∀ b c : Bool, ∃ a : Bool, xor a b = c) ∧
    xor false false ≠ true := by decide

-- f. Relate K7.6 execution including its trace to the residual of B4.2a.
section
open Research.K76
variable {I : Type} {J : Interface I} {S V : I → Type} {E Z : Type} {i : I}

theorem world (p : Comp J V i) (s : S i) (Q : List E × Z → Prop)
    (allowed : Handler J S V E Z → Prop) :
    safe allowed (accepts Q (fun h => run h p s)) ↔
      ∀ h, allowed h → wp h p s Q :=
  forall_congr' fun h => imp_congr_right fun _ => (wpExact h p s Q).symm

theorem response (p : Comp J V i) (s : S i) (Q : List E × Z → Prop)
    (h : Handler J S V E Z) :
    accepts Q (fun handler => run handler p s) h ↔ wp h p s Q :=
  (wpExact h p s Q).symm
end

theorem hidden :
    (∀ w : Bool, ∃ b : Bool, b = w) ∧
    ¬ (∃ b : Bool, ∀ w : Bool, b = w) := by decide

end CompletionBoundary

namespace CompletionBoundary
open Research.K76

-- A fixed environment supplies one shared bit to both requests.
-- Re-selecting an environment at every step changes the guarantee.
def bit : Interface Unit where
  Cmd _ := Unit
  Reply _ := Bool
  next _ _ := ()


def service (a b : Bool) : Handler bit (fun _ => Bool) (fun _ => Bool) Bool Bool where
  step _ second := let r := if second then b else a; some ⟨r,r,true⟩
  finish v _ := v

def twice : Comp bit (fun _ => Bool) () :=
  .ask () fun a => .ask () fun b => .ret (BEq.beq (α := Bool) a b)

def agrees (z : List Bool × Bool) := z.2 = true

theorem correlation :
    (∀ a : Bool, wp (service a a) twice false agrees) ∧
    ¬ wp (service true false) twice false agrees := by
  constructor
  · intro a; cases a <;> change true = true <;> rfl
  · intro h; change false = true at h; cases h

-- Determine facts automatically from the finite space of *legal* edits.
-- Whole and fields are different choices even when results coincide.
def legal : List (Bool × Bool) := [(false,false),(true,false),(false,true)]
def keepWhole (x : Bool × Bool) := x.1 || x.2
def facts (rows : List (Bool × Bool)) :=
  [classify rows keepWhole, classify rows Prod.fst, classify rows Prod.snd,
   classify rows (fun p => !(p.1 && p.2))]

example : facts legal = [.mixed,.mixed,.mixed,.guaranteed] := by decide
example : facts (legal.filter keepWhole) = [.guaranteed,.mixed,.mixed,.guaranteed] := by decide
example : facts (legal.filter Prod.fst) =
    [.guaranteed,.guaranteed,.impossible,.guaranteed] := by decide
example : classify ([] : List Bool) id = .empty := by decide

end CompletionBoundary
