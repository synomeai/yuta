import research.CSZ.FutureCases
namespace Permission
open Obligation YutaRun YutaCore YutaUsage OriginGrades
variable {n m : Nat}

-- Parallel copies of a fixed bundle require no new tickets.
def Copies (k : Nat) (z : Cargo m) :=
  (bag z).Perm ((List.replicate k (bag z)).flatten)

theorem copies (k : Nat) (z : Cargo m) : Copies k z ↔ k = 1 ∨ bag z = [] := by
  unfold Copies
  constructor
  · intro p
    have l := p.length_eq
    have len (a : Nat) : (List.replicate a (bag z)).flatten.length = a * (bag z).length := by
      induction a with
      | zero => simp
      | succ a ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
    rw [len] at l
    by_cases e : bag z = []
    · exact .inr e
    left
    exact Nat.eq_of_mul_eq_mul_right (show 0 < (bag z).length from Nat.pos_of_ne_zero (by simpa using e))
      (by rw [Nat.one_mul]; exact l.symm)
  · rintro (rfl|e)
    · simp
    · rw [e]
      induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ]

theorem drop {z : Cargo m} {v : Value} :
    (∃ y w, Audit (.pair z .zero) [v] .absent y w) ↔ bag z = [] := by
  constructor
  · rintro ⟨_,_,h⟩
    cases h with | absent e => simpa [bag] using e
  · exact fun e => ⟨_,_,.absent (by simp [bag,e])⟩

theorem pairRule (a b : Cargo m) :
    Copies 2 (.pair a b) ↔ Copies 2 a ∧ Copies 2 b := by simp [copies,bag]

-- The exact observable profile of a mode for the five current Fits predicates.
def permits (b : Mode) (d : D) : Prop :=
  match b with
  | .index => d.get 0 = 0
  | .pass .erased => d.get 0 = 1 ∧ d.get 1 = 0
  | .pass .linear => d.get 0 = 1 ∧ d.get 1 = 1
  | .pass .ghostReuse => d.get 1 = 0
  | .pass .reuse => True

instance (b : Mode) (d : D) : Decidable (permits b d) := by
  cases b with
  | index => unfold permits; infer_instance
  | pass a => cases a <;> unfold permits <;> infer_instance

theorem fits (b : Mode) (d : D) : Fits b d ↔ permits b d := by
  obtain ⟨i,rfl⟩ := modesAll b
  obtain ⟨j,rfl⟩ := covers d
  revert i j
  decide +kernel

-- Three legal probes suffice. Their answers distinguish every pair of modes.
def signature (b : Mode) :=
  (decide (Fits b (grade 0)),decide (Fits b (grade 1)),decide (Fits b (grade 2)))

theorem unique (a b : Mode) : signature a = signature b → a = b := by
  obtain ⟨i,rfl⟩ := modesAll a
  obtain ⟨j,rfl⟩ := modesAll b
  revert i j
  decide +kernel

def repeatable (Γ : Ctx n) (p : Plan (n+1)) :=
  ∀ i : Fin n, Fits (modes Γ i) (p.demand i.succ + p.demand i.succ)

theorem twice (b : Mode) (d : D) (ok : Fits b d) :
    Fits b (d+d) ↔ b.weight.get 0 = .many ∨ d.get 0 = 0 := by
  obtain ⟨i,rfl⟩ := modesAll b
  obtain ⟨j,rfl⟩ := covers d
  revert i j
  decide +kernel

theorem capture (Γ : Ctx n) (k : Calls) (p : Plan (n+1))
    (ok : ∀ i : Fin n, Fits (modes Γ i) (p.demand i.succ)) :
    Capture Γ k p ↔ (k = .many → repeatable Γ p) := by
  unfold Capture repeatable
  exact ⟨fun h e i => (twice _ _ (ok i)).mpr (h e i),
         fun h e i => (twice _ _ (ok i)).mp (h e i)⟩

-- Constructor fields, including erased obligations. The base contains only indices.
def fields : {n : Nat} → Family.Fields p n → Bool
  | _, .base => true
  | _, .snoc f b _ => fields f && unrestricted b

theorem indices (p : Nat) (i : Fin p) : modes (Family.params p) i = .index := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ p ih => cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

theorem allFields (f : Family.Fields p n) :
    fields f = true ↔ ∀ i, unrestricted (modes f.ctx i) = true := by
  induction f with
  | base => simp [fields,Family.Fields.ctx,indices,unrestricted]
  | snoc f b a ih =>
    rw [fields,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨prev,x⟩ i
      cases i using Fin.cases with
      | zero => exact x
      | succ j => exact prev j
    · exact fun h => ⟨fun i => h i.succ,h 0⟩

def sharedFamily (d : Family.Decl) := d.constructors.all (fun c => fields c.fields)

theorem allTags (d : Family.Decl) :
    sharedFamily d = true ↔ ∀ c ∈ d.constructors, ∀ i,
      unrestricted (modes c.fields.ctx i) = true := by
  simp only [sharedFamily,List.all_eq_true,allFields]

#print axioms capture
#print axioms allTags
end Permission

namespace Permission
open YutaCore YutaUsage OriginGrades

def again (d : D) : Nat → D
  | 0 => d
  | n+1 => again d n + d

theorem saturated (d : D) : (d+d)+d = d+d := by
  apply Grade.ext
  intro i
  change d.get i + d.get i + d.get i = d.get i + d.get i
  cases d.get i <;> rfl

theorem stable (d : D) (n : Nat) : again d (n+1) = d+d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [again,ih,saturated]

-- Local budgets for outer slots need not consume their full lower bound.
-- Capacity uses only the upper test, which is compositional.
def within (b : Mode) (d : D) :=
  ∀ i, rank (d.get i) ≤ rank (b.weight.get i)
instance (b : Mode) (d : D) : Decidable (within b d) := by unfold within; infer_instance

theorem twoUpper (b : Mode) (d : D) (ok : within b d) :
    within b (d+d) ↔ b.weight.get 0 = .many ∨ d.get 0 = 0 := by
  obtain ⟨i,rfl⟩ := modesAll b
  obtain ⟨j,rfl⟩ := covers d
  revert i j
  decide +kernel

theorem arbitrary (Γ : Ctx n) (p : Plan (n+1))
    (ok : ∀ i : Fin n, within (modes Γ i) (p.demand i.succ)) :
    Capture Γ .many p ↔
      ∀ (i : Fin n) (extra : Nat), within (modes Γ i) (again (p.demand i.succ) extra) := by
  constructor
  · intro h i extra
    cases extra with
    | zero => exact ok i
    | succ j => rw [stable]; exact (twoUpper _ _ (ok i)).mpr (h rfl i)
  · intro h _ i
    exact (twoUpper _ _ (ok i)).mp (h i 1)

-- Public permissions determine the logical and runtime observables.
theorem probes (a b : Mode) :
    (∀ d, Fits a d ↔ Fits b d) ↔ signature a = signature b := by
  constructor
  · intro h
    simp only [signature,propext (h _)]
  · intro h; rw [unique a b h]; exact fun _ => Iff.rfl

#print axioms arbitrary
end Permission

namespace Permission
open YutaCore YutaUsage OriginGrades
inductive RuntimeClass where
  | off | liveOnce | liveShared
  deriving DecidableEq

def project (b : Mode) : RuntimeClass :=
  if b.live then if unrestricted b then .liveShared else .liveOnce else .off

-- A boundary that can observe only presence and permission to share a live slot.
def observable (b : Mode) := (b.live, b.live && unrestricted b)

theorem runtimeExact (a b : Mode) :
    project a = project b ↔ observable a = observable b := by
  obtain ⟨i,rfl⟩ := modesAll a
  obtain ⟨j,rfl⟩ := modesAll b
  revert i j
  decide +kernel

theorem retains {α : Type} (encode : Mode → α)
    (read : α → Bool × Bool) (correct : ∀ a, read (encode a) = observable a)
    {a b : Mode} (same : encode a = encode b) : project a = project b := by
  apply (runtimeExact a b).mpr
  rw [← correct a,← correct b,same]

theorem losesLogical : ¬ ∃ test : RuntimeClass → D → Prop, ∀ b d,
    test (project b) d ↔ Fits b d := by
  rintro ⟨test,h⟩
  have a := (h .index 0).mpr (by decide)
  exact (by decide : ¬ Fits (.pass .erased) 0) ((h (.pass .erased) 0).mp a)

theorem classes : ∀ c : RuntimeClass, ∃ a, project a = c := by
  intro c
  cases c
  · exact ⟨.index,rfl⟩
  · exact ⟨.pass .linear,rfl⟩
  · exact ⟨.pass .reuse,rfl⟩
end Permission
