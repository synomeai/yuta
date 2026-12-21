import Init

/- An observational order needs a specified set of allowed experiments.
   A connection is partial: no legal connection must not imply success. -/
namespace Yuta.Behavior
variable {A B C E F : Type}

abbrev Tests (A E : Type) := E → A → Prop
def Refines (test : Tests A E) (new old : A) : Prop :=
  ∀ e, test e old → test e new

theorem chain {test : Tests A E} {a b c : A}
    (h : Refines test b a) (k : Refines test c b) :
    Refines test c a := fun e p => k e (h e p)

def accepts (goal : C → Prop) : Option C → Prop
  | none => False
  | some c => goal c

def pull (plug : A → Option C) (goal : C → Prop) (a : A) :=
  accepts goal (plug a)

-- Compositional replacement for every refinement, with an explicit premise:
-- observations of the whole can be reflected through this wiring.
def Reflects (small : Tests A E) (large : Tests C F) (plug : A → Option C) :=
  ∀ f, ∃ e, ∀ a, small e a ↔ pull plug (large f) a

theorem replace {small : Tests A E} {large : Tests C F} {plug : A → Option C}
    {old new : A} (w : Reflects small large plug) (r : Refines small new old) :
    ∀ f, pull plug (large f) old → pull plug (large f) new := by
  intro f h
  obtain ⟨e,he⟩ := w f
  exact (he new).mp (r e ((he old).mpr h))

theorem pullSeq (p : A → Option B) (q : B → Option C) (g : C → Prop) (a : A) :
    pull (fun x => (p x).bind q) g a ↔ pull p (pull q g) a := by
  simp only [pull]
  cases p a <;> rfl

-- Given a set of allowed left providers, infer the most permissive right
-- requirement under which all independently selected pairs work.
def residual (link : A → B → Option C) (left : A → Prop) (goal : C → Prop) (b : B) :=
  ∀ a, left a → accepts goal (link a b)

theorem residual_exact (link : A → B → Option C) (left : A → Prop)
    (right : B → Prop) (goal : C → Prop) :
    (∀ a b, left a → right b → accepts goal (link a b)) ↔
    (∀ b, right b → residual link left goal b) :=
  ⟨fun h b hb a ha => h a b ha hb, fun h a b ha hb => h b hb a ha⟩

-- Two compatible format pairs. Existential projection admits both choices
-- in each slot; no independent pair of predicates represents exactly them.
def wire (a b : Bool) : Option Unit := if a = b then some () else none
def works (a b : Bool) := accepts (fun _ => True) (wire a b)
theorem possible : ∀ a, ∃ b, works a b := by
  intro a; exact ⟨a,by simp [works,wire,accepts]⟩

theorem noIndependent :
    ¬ ∃ p q : Bool → Prop, ∀ a b, works a b ↔ p a ∧ q b := by
  rintro ⟨p,q,h⟩
  have x := (h true true).mp (by exact True.intro)
  have y := (h false false).mp (by exact True.intro)
  exact (h true false).mpr ⟨x.1,y.2⟩

theorem noUniversal : ¬ ∃ b, residual wire (fun _ => True) (fun _ => True) b := by
  rintro ⟨b,h⟩
  cases b with
  | true => exact h false trivial
  | false => exact h true trivial

-- For every future response there exists a matching action. A strategy
-- must choose using only the history available BEFORE the response.
theorem offline : ∀ r : Bool, ∃ a : Bool, a = r := fun r => ⟨r,rfl⟩
theorem noStrategy : ¬ ∃ choose : Unit → Bool, ∀ r, choose () = r := by
  rintro ⟨f,h⟩
  exact Bool.noConfusion ((h true).symm.trans (h false))

-- Identical fresh behavior on all operations does not determine a migration.
-- A counter tracks committed writes; the new representation stores an offset.
inductive Op where | read | write

def run (decode : Nat → Nat) (s : Nat) : List Op → List Nat
  | [] => []
  | .read :: xs => decode s :: run decode s xs
  | .write :: xs => run decode (s+1) xs

theorem shifted (s : Nat) (xs : List Op) :
    run Nat.pred (s+1) xs = run id s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons op xs ih => cases op <;> simp [run,ih]

theorem fresh (xs : List Op) : run Nat.pred 1 xs = run id 0 xs := shifted 0 xs
theorem resetLost : run Nat.pred 1 [.read] ≠ run id 1 [.read] := by decide
end Yuta.Behavior
