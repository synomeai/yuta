import research.ResourcesOwnership

/- A sequential reference model. The registry, serialization and the relation
   to actual storage are assumptions. No authority is encoded by a Nat alone. -/
namespace Research.Worlds
open Research.Ownership

structure World where
  issuer : Nat
  incarnation : Nat
  deriving DecidableEq

-- Only for normalized, exclusive cells, after resolving aliases.
def Faithful (loc : World → Addr → Nat) : Prop :=
  ∀ u v p q, loc u p = loc v q → u = v ∧ p = q

theorem apart {loc : World → Addr → Nat} (faithful : Faithful loc)
    {u v : World} (diff : u ≠ v) (p q : Addr) : loc u p ≠ loc v q :=
  fun eq => diff (faithful u v p q eq).1

example : ¬ Faithful (fun _ p => p) := by
  intro h
  have bad := (h ⟨0,0⟩ ⟨0,1⟩ 7 7 rfl).1
  contradiction

structure State (w : World) where
  rev : Nat
  heap : Heap
  held : Rights

-- Untyped boundary input. The caller has no control over State.held.
structure Request where
  target : World
  expected : Nat
  addr : Addr
  gen : Gen
  value : Nat

variable {w : World}
def Enabled (s : State w) (r : Request) : Prop :=
  r.target = w ∧ r.expected = s.rev ∧ s.held r.addr = some r.gen

instance (s : State w) (r : Request) : Decidable (Enabled s r) := by
  unfold Enabled
  infer_instance

def applyStore (s : State w) (r : Request) : State w :=
  ⟨s.rev + 1, write s.heap r.addr r.value, s.held⟩

def commit (s : State w) (r : Request) : Option (State w) :=
  if Enabled s r then some (applyStore s r) else none

variable {s t : State w} {r : Request}
theorem accepted : commit s r = some t ↔ Enabled s r ∧ applyStore s r = t := by
  by_cases h : Enabled s r <;> simp [commit,h]

theorem wrongWorld (bad : r.target ≠ w) : commit s r = none := by
  simp [commit,Enabled,bad]

theorem stale (bad : r.expected ≠ s.rev) : commit s r = none := by
  simp [commit,Enabled,bad]

theorem wrongGeneration (bad : s.held r.addr ≠ some r.gen) : commit s r = none := by
  simp [commit,Enabled,bad]

-- Every edge is labeled by the actual request, not just some allowed step.
inductive Runs : State w → List Request → State w → Prop where
  | done {s : State w} : Runs s [] s
  | more {s t u : State w} {rs : List Request} {r : Request} : commit s r = some t → Runs t rs u → Runs s (r :: rs) u

theorem history {rs} (run : Runs s rs t) :
    t.rev = s.rev + rs.length ∧ Trace s.heap s.held t.heap t.held := by
  induction run with
  | done => exact ⟨rfl,.done⟩
  | more ok _ ih =>
    obtain ⟨ready,rfl⟩ := accepted.mp ok
    refine ⟨?_,.more (.store ready.2.2) ih.2⟩
    simp only [List.length_cons,ih.1,applyStore]
    omega

theorem noReplay {u : State w} {rs} {other : Request}
    (ok : commit s r = some t) (rest : Runs t rs u)
    (sameBase : other.expected = s.rev) : commit u other = none := by
  obtain ⟨_,rfl⟩ := accepted.mp ok
  have count := (history rest).1
  simp only [applyStore] at count
  apply stale
  omega

-- Total deterministic fragment: failure under the precondition is a violation.
def Correct (P : State w → Option (State w)) (pre : State w → Prop)
    (post : State w → State w → Prop) : Prop :=
  ∀ s f, Valid s.heap s.held f → pre s →
    ∃ t, P s = some t ∧ Valid t.heap t.held f ∧
      (∀ i k, f i = some k → t.heap i = s.heap i) ∧ post s t

theorem storeCorrect (r : Request) :
    Correct (w := w) (fun s => commit s r) (fun s => Enabled s r)
      (fun s t => (t.heap r.addr).value = some r.value ∧
        t.held = s.held ∧ t.rev = s.rev + 1 ∧ ∀ i, i ≠ r.addr → t.heap i = s.heap i) := by
  intro s f inv ready
  have edge : Step s.heap s.held (applyStore s r).heap (applyStore s r).held :=
    .store ready.2.2
  obtain ⟨safe,frame,_⟩ := preserves edge inv
  exact ⟨_,accepted.mpr ⟨ready,rfl⟩,safe,frame,by simp [applyStore,write,put],
    rfl,rfl,fun i ne => by simp [applyStore,write,put,ne]⟩

theorem sequence {P Q : State w → Option (State w)} {A B C D}
    (first : Correct P A B) (second : Correct Q C D)
    (bridge : ∀ x y, A x → B x y → C y) :
    Correct (fun s => (P s).bind Q) A (fun x z => ∃ y, B x y ∧ D y z) := by
  intro x f inv a
  obtain ⟨y,py,vy,fy,b⟩ := first x f inv a
  obtain ⟨z,qz,vz,fz,d⟩ := second y f vy (bridge x y a b)
  exact ⟨z,by simp [py,qz],vz,fun i k h => (fz i k h).trans (fy i k h),y,b,d⟩

-- Both alternatives are possible. Neither (world, revision) nor the ticket
-- identifies the contents across alternative histories.
def demo : World := ⟨0,0⟩
def initialState : State demo := ⟨0,write empty 7 0,ticket 7 0⟩
example : Valid initialState.heap initialState.held noneHeld := by
  intro i
  by_cases h : i = 7
  · subst i; exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨by simp [initialState,ticket,put,noneHeld,h],
    by simp [initialState,active,write,empty,put,noneHeld,h]⟩

def branch (v : Nat) : Request := ⟨demo,0,7,0,v⟩
example : ∃ a b, commit initialState (branch 1) = some a ∧
    commit initialState (branch 2) = some b ∧ a.rev = b.rev ∧ a.held = b.held ∧
    (a.heap 7).value ≠ (b.heap 7).value ∧ commit a (branch 2) = none :=
  ⟨applyStore initialState (branch 1),applyStore initialState (branch 2),
   rfl,rfl,rfl,rfl,by decide,rfl⟩

-- Frame facts must be stable under changes outside their footprint.
def Stable (R : Heap → Rights → Prop) : Prop :=
  ∀ h h' f, R h f → (∀ i k, f i = some k → h' i = h i) → R h' f

theorem stableCell (p g v : Nat) :
    Stable (fun h f => f p = some g ∧ (h p).value = some v) := by
  intro h h' f fact same
  exact ⟨fact.1,by rw [same p g fact.1]; exact fact.2⟩

theorem preserveFact {P : State w → Option (State w)} {A B R}
    (ok : Correct P A B) (stable : Stable R) {f : Rights}
    (inv : Valid s.heap s.held f) (pre : A s) (fact : R s.heap f)
    (run : P s = some t) : R t.heap f := by
  obtain ⟨u,eq,_,same,_⟩ := ok s f inv pre
  have eq' := Option.some.inj (eq.symm.trans run)
  subst u
  exact stable _ _ _ fact same

example : ¬ Stable (fun h _ => (h 7).value = some 0) := by
  intro hyp
  have bad := hyp initialState.heap (applyStore initialState (branch 1)).heap
    noneHeld rfl (fun _ _ eq => by contradiction)
  change (some 1 : Option Nat) = some 0 at bad
  contradiction

end Research.Worlds
