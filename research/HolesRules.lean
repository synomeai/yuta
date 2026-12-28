import research.HolesStreamPlanned

namespace RequirementRules

-- Γ is the environment. The remaining obligation can depend on its filling.
abbrev OpenGoal (Γ : Type) (Δ : Γ → Type) (R : (g : Γ) → Δ g → Type) :=
  (g : Γ) → (d : Δ g) → R g d

def plug {Γ : Type} {Δ : Γ → Type} {R : (g : Γ) → Δ g → Type}
    (f : OpenGoal Γ Δ R) (s : (g : Γ) → Δ g) : (g : Γ) → R g (s g) :=
  fun g => f g (s g)

abbrev Certified {A : Type} (P : A → Prop) := Sigma (fun x => PLift (P x))

def weaken {A : Type} {P Q : A → Prop} (h : ∀ x, P x → Q x)
    (v : Certified P) : Certified Q := ⟨v.1, ⟨h _ v.2.down⟩⟩

theorem keepsImpl {A : Type} {P Q : A → Prop} (h : ∀ x, P x → Q x)
    (v : Certified P) : (weaken h v).1 = v.1 := rfl

-- A proof about one choice cannot fill the hole of a different choice.
example : (∃ n : Nat, n = 0) ∧ (∃ n : Nat, n = 1) ∧
    ¬ ∃ n : Nat, n = 0 ∧ n = 1 := by
  refine ⟨⟨0,rfl⟩,⟨1,rfl⟩,?_⟩
  rintro ⟨n,h,k⟩; omega

-- Ordinary library declarations. Only the final block invokes search.
abbrev Seq := List Nat
abbrev Rev := Certified (fun f : Seq → Seq => ∀ xs, f xs = xs.reverse)
abbrev LengthOK := Certified (fun f : Seq → Nat => ∀ xs, f xs = xs.length)
abbrev Pipeline := Certified (fun f : Seq → Nat => ∀ xs, f xs = xs.reverse.length)
abbrev Stack := Certified (fun f : Nat → Seq → Seq => ∀ x xs, (f x xs).head? = some x)

def rev : Rev := ⟨List.reverse, ⟨fun _ => rfl⟩⟩
def lengthRule : LengthOK := ⟨List.length, ⟨fun _ => rfl⟩⟩
def chain (r : Rev) (l : LengthOK) : Pipeline :=
  ⟨l.1 ∘ r.1, ⟨by intro xs; simp only [Function.comp_apply, l.2.down, r.2.down]⟩⟩
def stackOf (r : Rev) : Stack :=
  ⟨fun x xs => r.1 (r.1 xs ++ [x]), ⟨by intro x xs; simp [r.2.down]⟩⟩

abbrev RoundTrip := ∀ xs : Seq, xs.reverse.reverse = xs
def twice (r : Rev) (h : RoundTrip) :
    Certified (fun f : Seq → Seq => ∀ xs, f xs = xs) :=
  ⟨r.1 ∘ r.1, ⟨by intro xs; simp only [Function.comp_apply, r.2.down, h]⟩⟩

-- An indexed transition threads the same ticket through two operations.
inductive Phase where | owned | loan
structure Ticket (_ : Phase) where
  serial : Nat

abbrev Move (i j : Phase) (n : Nat) :=
  Certified (fun f : Ticket i → Ticket j => ∀ t, (f t).serial = t.serial + n)

def lend : Move .owned .loan 0 := ⟨fun t => ⟨t.serial⟩, ⟨fun _ => rfl⟩⟩
def recover : Move .loan .owned 1 := ⟨fun t => ⟨t.serial + 1⟩, ⟨fun _ => rfl⟩⟩
def cycleRule (a : Move .owned .loan 0) (b : Move .loan .owned 1) :
    Move .owned .owned 1 :=
  ⟨b.1 ∘ a.1, ⟨by intro t; simp [b.2.down, a.2.down]⟩⟩

-- Remaining single-use budget. Two branches cannot both start with one
-- ticket: the second begins with the precise output of the first.
inductive Use : Nat → Nat → Type where
  | spend : Use 1 0
  | skip (n : Nat) : Use n n
  | seq {i j k : Nat} : Use i j → Use j k → Use i k

def count {i j : Nat} : Use i j → Nat
  | .spend => 1
  | .skip _ => 0
  | .seq a b => count a + count b

theorem balance {i j : Nat} (p : Use i j) : count p + j = i := by
  induction p <;> simp only [count] <;> omega

def impossibleRoute (bad : Use 0 1) : Use 1 0 :=
  .seq .spend (.seq bad .spend)
example : ¬ Nonempty (Use 0 1) := by
  rintro ⟨p⟩; have := balance p; omega

-- A single search tactic. No per-task tactic or hint ordering.
macro "assemble_rules" : tactic => `(tactic|
  solve_by_elim only [twice, chain, stackOf, cycleRule, rev, lengthRule,
    lend, recover, List.reverse_reverse, impossibleRoute, Use.spend])

theorem mathGoal : RoundTrip := by assemble_rules
def listGoal : Certified (fun f : Seq → Seq => ∀ xs, f xs = xs) := by assemble_rules
def aggregate : Pipeline := by assemble_rules
def dataGoal : Stack := by assemble_rules
def singleUse : Use 1 0 := by assemble_rules
example : count singleUse = 1 := by simpa using balance singleUse
def service : Move .owned .owned 1 := by assemble_rules

-- Removing a provider leaves a typed, executable conditional artifact.
def pending (next : Move .loan .owned 1) : Move .owned .owned 1 := by
  solve_by_elim only [cycleRule, lend, next]
example : (pending recover).1 = service.1 := rfl
example : Move .owned .owned 1 := by
  fail_if_success solve_by_elim only [cycleRule, lend]
  exact pending recover

end RequirementRules

namespace RequirementRules
-- An indexed operation does not imply linear use in the host theory.
def duplicate (t : Ticket .owned) := (t,t)
example (t : Ticket .owned) : (duplicate t).1 = (duplicate t).2 := rfl

def reuseLength : Certified (fun f : Seq → Nat => ∀ xs, f xs ≤ xs.length) :=
  weaken (P := fun f : Seq → Nat => ∀ xs, f xs = xs.reverse.length)
    (fun _ h xs => by simp [h]) aggregate

example : reuseLength.1 = aggregate.1 := rfl
example : ¬ (∀ f : Seq → Nat, (∀ xs, f xs ≤ xs.length) →
    ∀ xs, f xs = xs.reverse.length) := by
  intro h
  have e := h (fun _ => 0) (fun _ => Nat.zero_le _) [0]
  simp at e

-- One wire value must suffice for a downstream observation.
variable {X M Y : Type}
def Factors (obs : X → Y) (send : X → M) :=
  ∃ read : M → Y, ∀ x, read (send x) = obs x

theorem necessary {obs : X → Y} {send : X → M} (hf : Factors obs send)
    {x y : X} (e : send x = send y) : obs x = obs y := by
  obtain ⟨read,h⟩ := hf
  rw [← h x, ← h y, e]

-- For inhabited answers, a mathematical decoder exists. No executable
-- decoder or complexity bound can be extracted from this proof alone.
theorem factor_iff [Nonempty Y] (obs : X → Y) (send : X → M) :
    Factors obs send ↔ ∀ x y, send x = send y → obs x = obs y := by
  constructor
  · exact fun h _ _ e => necessary h e
  · intro h
    classical
    have pick (m : M) : ∃ y, ∀ x, send x = m → y = obs x := by
      by_cases e : ∃ x, send x = m
      · obtain ⟨z,hz⟩ := e
        exact ⟨obs z,fun x hx => h z x (hz.trans hx.symm)⟩
      · exact ⟨Classical.ofNonempty,fun x hx => (e ⟨x,hx⟩).elim⟩
    exact ⟨fun m => Classical.choose (pick m),
      fun x => Classical.choose_spec (pick (send x)) x rfl⟩

abbrev Counts := Nat × Nat
def total (x : Counts) := x.1 + x.2
example : Factors total id := ⟨total,fun _ => rfl⟩
example : Factors total total := ⟨id,fun _ => rfl⟩
example : ¬ Factors total Prod.fst := by
  intro h
  have e := necessary h (x := (0,0)) (y := (0,1)) rfl
  contradiction
example : ¬ Factors (@id Counts) total := by
  intro h
  have e := necessary h (x := (1,0)) (y := (0,1)) rfl
  contradiction

-- Reuse the previous generated invariant instead of assuming arbitrary
-- counters: a derived sum also agrees on reachable states.
open StreamPlans
example (xs : List Event) :
    total ((CrossLeft.view xs).v2, (CrossLeft.view xs).v3) =
      (CrossLeft.view xs).v1 :=
  congrArg CrossLeft.State.v1 (CrossLeft.recover xs)

-- Per snapshot, one producer and q reads. Same answers; caching wins iff
-- the additional storage charge is covered by saved constructions.
theorem breakEven (q add store : Nat) :
    add + store ≤ (q+1)*add ↔ store ≤ q*add := by
  rw [Nat.add_mul, Nat.one_mul]; omega

end RequirementRules
