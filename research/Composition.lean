import research.ContractSwap
import research.AbstractClient

/-! K4.6d. One public Codec law per use, shared reader, explicit proof routing.
The operation assignment is an input, never inferred from available proofs. -/
namespace Yuta.K2.Conv.Composition
open ContractClient ContractSwap AbstractClient

-- Fixed declaration environment. The two origin identifiers denote A and W.
structure Env (A W I J O : Type) where
  ops : Registry A W I J
  writerTypes : I → O × O
  readerTypes : J → O × O
  owners : Fin 2 → Option O

structure Selection (I J : Type) (n : Nat) where
  write : Fin n → I
  read : J

variable {A W I J O : Type} {n m : Nat} {e : Env A W I J O}
  {s : Selection I J n}

-- K4.6a's types context has Wire at 0 and A at 1.
def imports (p : O × O) : Fin 2 → O := Fin.cases p.2 (fun _ => p.1)

def Target (e : Env A W I J O) (s : Selection I J n) (u : Fin n)
    (proof : Evidence e.ops) : Prop :=
  proof.writer = s.write u ∧ proof.reader = s.read

section
variable [DecidableEq I] [DecidableEq J] [DecidableEq O]

def compatible (e : Env A W I J O) (s : Selection I J n) (u : Fin n) : Bool :=
  checkImports ContractClient.types e.owners (imports (e.readerTypes s.read)) id &&
  decide (e.writerTypes (s.write u) = e.readerTypes s.read)

def check (e : Env A W I J O) (s : Selection I J n)
    (pool : Fin m → Evidence e.ops) (route : Fin n → Fin m) : Bool :=
  decide (∀ u, compatible e s u = true ∧
    (bindEvidence (s.write u) s.read (pool (route u))).isSome = true)

def covers (e : Env A W I J O) (s : Selection I J n)
    (pool : Fin m → Evidence e.ops) : Bool :=
  decide (∀ u, compatible e s u = true ∧
    ∃ z, (bindEvidence (s.write u) s.read (pool z)).isSome = true)

variable {pool : Fin m → Evidence e.ops} {route : Fin n → Fin m}

theorem checkExact : check e s pool route = true ↔
    ∀ u, compatible e s u = true ∧ Target e s u (pool (route u)) := by
  simp only [check,decide_eq_true_eq,matchesExactly,Target]

-- Proof candidates may be shared. No injectivity or ordering assumption.
theorem coverage : covers e s pool = true ↔ ∃ r, check e s pool r = true := by
  simp only [covers,check,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun u => Classical.choose (h u).2, fun u =>
      ⟨(h u).1, Classical.choose_spec (h u).2⟩⟩
  · rintro ⟨r,h⟩ u
    exact ⟨(h u).1,r u,(h u).2⟩

theorem origins (h : check e s pool route = true) (u : Fin n) :
    e.writerTypes (s.write u) = e.readerTypes s.read ∧
    ∀ i, e.owners i = some (imports (e.writerTypes (s.write u)) i) := by
  have c := (checkExact.mp h u).1
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq] at c
  exact ⟨c.2,by rw [c.2]; exact (importSound c.1).1⟩

theorem law (h : check e s pool route = true) (u : Fin n) :
    RoundTrip (e.ops.write (s.write u)) (e.ops.read s.read) := by
  obtain ⟨hw,hr⟩ := (checkExact.mp h u).2
  rw [← hw,← hr]
  exact (pool (route u)).law

theorem sharedTarget (h : check e s pool route = true) (u v : Fin n) :
    check e s pool (fun i => if i = v then route u else route i) = true ↔
      s.write u = s.write v := by
  constructor
  · intro changed
    have j := (checkExact.mp changed v).2.1
    simp only [ite_true] at j
    exact (checkExact.mp h u).2.1.symm.trans j
  · intro same
    apply checkExact.mpr
    intro i
    split
    · subst i
      exact ⟨(checkExact.mp h v).1, (checkExact.mp h u).2.1.trans same,
        (checkExact.mp h u).2.2⟩
    · exact checkExact.mp h i

-- Any ordered pair of checked uses supplies the premises of the original
-- K4.6a migration theorem. The client itself is unchanged.
theorem allMigrations (h : check e s pool route = true) (u v : Fin n) (x : A) :
    observe ⟨e.ops.write (s.write u),e.ops.write (s.write v),e.ops.read s.read⟩ x
      (compile 8 ContractClient.api migrate) = some (.inl x) :=
  restores _ (law h u) (law h v) x

-- An independently specified product can require a particular assignment
-- and particular type origins. Local law coverage cannot recover this intent.
def productCheck (e : Env A W I J O) (wanted actual : Selection I J n)
    (typesWanted : O × O) (pool : Fin m → Evidence e.ops) (route : Fin n → Fin m) : Bool :=
  decide (actual.read = wanted.read ∧ (∀ u, actual.write u = wanted.write u) ∧
    e.readerTypes actual.read = typesWanted) && check e actual pool route

theorem productExact {wanted : Selection I J n} {typesWanted : O × O} :
    productCheck e wanted s typesWanted pool route = true ↔
      s = wanted ∧ e.readerTypes wanted.read = typesWanted ∧ check e wanted pool route = true := by
  simp only [productCheck,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨reader,writers,types⟩,ok⟩
    have eq : s = wanted := by
      cases s
      cases wanted
      simp only at writers reader
      rw [funext writers,reader]
    subst s
    exact ⟨rfl,types,ok⟩
  · rintro ⟨rfl,types,ok⟩
    exact ⟨⟨rfl,fun _ => rfl,types⟩,ok⟩

end
end Yuta.K2.Conv.Composition
