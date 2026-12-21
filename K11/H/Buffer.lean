import K11.H.Allocation

namespace Yuta.K11.H.Buffer

-- The guest constructs a first-order request. Only commit can update memory.
structure Request where
  target : Nat
  byte : Nat
  kept : Nat
  deriving Repr, DecidableEq

def writer : K7.Value :=
  .closure (.lam (.pack (some (.var 1)) (some (.var 0)))) []

def load (src : String) : Option K7.Value := do
  let o ← (build src).toOption
  let [f] ← Yuta.K11.instantiate o | none
  return f

def invoke (guest : Option K7.Value) (a b d : Nat) : Option Request := do
  let f ← guest
  let .pair (some (.pair (some (.atom x)) (some (.atom v)))) (some (.atom y)) ←
    K7.run 64 [f,writer,.atom a,.atom b,.atom d]
      (.app (.app (.app (.app (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) | none
  return ⟨x,v,y⟩

def Correct (guest : Option K7.Value) :=
  ∀ a b d, invoke guest a b d = some ⟨a,d,b⟩

-- Check a narrow code shape once. Evaluation for arbitrary inputs is
-- then kernel reduction, independent of parsing or native compilation.
def recognizes : Option K7.Value → Bool
  | some (.closure (.lam (.lam (.lam (.pack
      (some (.app (.app (.var 3) (.var 2)) (.var 0))) (some (.var 1)))))) []) => true
  | some (.closure (.lam (.lam (.lam (.split
      (.pack (some (.var 2)) (some (.var 1)))
      (.pack (some (.app (.app (.var 5) (.var 1)) (.var 2))) (some (.var 0))))))) []) => true
  | _ => false

theorem recognized (f : Option K7.Value) (ok : recognizes f = true) : Correct f := by
  intro a b d
  unfold recognizes at ok
  split at ok <;> first | rfl | contradiction

-- Nonempty buffers. Version covers writes and must also advance on
-- reallocation. The provider owns resolution, grants and the current store.
structure Page where
  head : UInt8
  tail : List UInt8
  version : Nat
  writable : Bool
  deriving Repr, DecidableEq

structure Lease (n : Nat) where
  handle : Nat
  key : Fin n
  version : Nat
  deriving Repr, DecidableEq

variable {n : Nat}
abbrev Store (n : Nat) := Fin n → Page
abbrev Resolve (n : Nat) := Nat → Option (Fin n)

def current (r : Resolve n) (s : Store n) (l : Lease n) : Bool :=
  r l.handle == some l.key && (s l.key).version == l.version

def authorized (r : Resolve n) (s : Store n) (x y : Lease n) : Bool :=
  current r s x && current r s y && (s x.key).writable &&
    Allocation.check Allocation.linearPair (Allocation.handles x.key y.key)

def update (s : Store n) (i : Fin n) (v : UInt8) : Store n :=
  fun j => if j = i then {s i with head := v, version := (s i).version + 1} else s j

-- The leases and input byte are pinned by the caller, never supplied by
-- the guest. Revalidate both against the same snapshot used for the write.
def applyRequest (r : Resolve n) (s : Store n) (req : Option Request) : Option (Store n) := do
  let m ← req
  let i ← r m.target
  return update s i (UInt8.ofNat m.byte)

def commit (r : Resolve n) (s : Store n) (x y : Lease n) (v : UInt8)
    (req : Option Request) : Option (Store n) :=
  if authorized r s x y && req == some ⟨x.handle,v.toNat,y.handle⟩ then
    applyRequest r s req
  else none

def run (guest : Option K7.Value) (r : Resolve n) (s : Store n)
    (x y : Lease n) (v : UInt8) :=
  commit r s x y v (invoke guest x.handle y.handle v.toNat)

theorem permit (r : Resolve n) (s : Store n) (x y : Lease n) :
    authorized r s x y = true ↔
    r x.handle = some x.key ∧ (s x.key).version = x.version ∧
    r y.handle = some y.key ∧ (s y.key).version = y.version ∧
    (s x.key).writable = true ∧ x.key ≠ y.key := by
  simp [authorized,current,Allocation.twoKeys,and_assoc]

theorem validated (r : Resolve n) (s : Store n) (x y : Lease n) (v : UInt8)
    (req : Option Request) :
    commit r s x y v req =
      if authorized r s x y && req == some ⟨x.handle,v.toNat,y.handle⟩ then
        some (update s x.key v) else none := by
  unfold commit
  split
  · rename_i h
    rw [Bool.and_eq_true,beq_iff_eq] at h
    simp [applyRequest,h.2,((permit _ _ _ _).mp h.1).1]
  · rfl

theorem contract {f : Option K7.Value} (hf : Correct f) (r : Resolve n) (s : Store n)
    (x y : Lease n) (v : UInt8) :
    run f r s x y v =
      if authorized r s x y then some (update s x.key v) else none := by
  simp [run,hf _ _ _,validated]

theorem exchange {f g : Option K7.Value} (hf : Correct f) (hg : Correct g)
    (r : Resolve n) (s : Store n) (x y : Lease n) (v : UInt8) :
    run f r s x y v = run g r s x y v := by rw [contract hf,contract hg]

-- No guest correctness assumption for confinement, including stale leases.
theorem confined {r : Resolve n} {s u : Store n} {x y : Lease n} {v : UInt8}
    {req : Option Request} (ok : commit r s x y v req = some u) :
    authorized r s x y = true ∧ req = some ⟨x.handle,v.toNat,y.handle⟩ ∧
    (u x.key).head = v ∧ (u x.key).tail = (s x.key).tail ∧
    (u x.key).version = x.version + 1 ∧ u y.key = s y.key ∧
    (∀ j, j ≠ x.key → u j = s j) ∧
    (∀ q : Resolve n, ∀ d m, commit q u x y d m = none) := by
  rw [validated] at ok
  split at ok
  · rename_i h
    rw [Bool.and_eq_true] at h
    obtain ⟨auth,eq⟩ := h
    obtain ⟨_,ver,_,_,_,diff⟩ := (permit _ _ _ _).mp auth
    cases ok
    refine ⟨auth,eq_of_beq eq,?_,?_,?_,?_,?_,?_⟩
    · simp [update]
    · simp [update]
    · simp [update,ver]
    · simp [update,Ne.symm diff]
    · intro j ne; simp [update,ne]
    · intro q d m; simp [commit,authorized,current,update,ver]
  · contradiction

-- Proof can discharge the guest's output check, not the live provider checks.
def uncheckedOutput (guest : Option K7.Value) (r : Resolve n) (s : Store n)
    (x y : Lease n) (v : UInt8) :=
  if authorized r s x y then
    applyRequest r s (invoke guest x.handle y.handle v.toNat)
  else none

theorem elide {f : Option K7.Value} (hf : Correct f) (r : Resolve n) (s : Store n)
    (x y : Lease n) (v : UInt8) : uncheckedOutput f r s x y v = run f r s x y v := by
  rw [contract hf]
  unfold uncheckedOutput
  split
  · rename_i h
    simp [applyRequest,hf _ _ _,((permit _ _ _ _).mp h).1]
  · rfl

-- A callable version of the optimization carries an erased proof for
-- this exact guest. The raw helper above is used for negative tests.
def certifiedRun (f : Option K7.Value) (_proof : Correct f) (r : Resolve n) (s : Store n)
    (x y : Lease n) (v : UInt8) := uncheckedOutput f r s x y v

theorem certifiedContract (f : Option K7.Value) (hf : Correct f)
    (r : Resolve n) (s : Store n) (x y : Lease n) (v : UInt8) :
    certifiedRun f hf r s x y v =
      if authorized r s x y then some (update s x.key v) else none :=
  (elide hf r s x y v).trans (contract hf r s x y v)

-- A bare guest request carries no generation. The provider retains its
-- own immutable job alongside the untrusted result across a delay.
structure Job (n : Nat) where
  left : Lease n
  right : Lease n
  byte : UInt8
  deriving DecidableEq

structure Pending (n : Nat) where
  pinned : Job n
  output : Option Request

def prepare (f : Option K7.Value) (j : Job n) : Pending n :=
  ⟨j,invoke f j.left.handle j.right.handle j.byte.toNat⟩

-- Current grant is read from the provider's slot for this session.
def finish (grant : Option (Job n)) (r : Resolve n) (s : Store n) (p : Pending n) :=
  if grant = some p.pinned then
    commit r s p.pinned.left p.pinned.right p.pinned.byte p.output
  else none

theorem stagedContract {f : Option K7.Value} (hf : Correct f) (j : Job n)
    (g : Option (Job n)) (r : Resolve n) (s : Store n) :
    finish g r s (prepare f j) =
      if g = some j ∧ authorized r s j.left j.right = true then
        some (update s j.left.key j.byte) else none := by
  change (if g = some j then run f r s j.left j.right j.byte else none) = _
  rw [contract hf]
  by_cases h : g = some j <;> simp [h]

theorem grantRequired {g : Option (Job n)} {r : Resolve n} {s u : Store n}
    {p : Pending n} (ok : finish g r s p = some u) : g = some p.pinned := by
  unfold finish at ok
  split at ok <;> first | assumption | contradiction

theorem once {g : Option (Job n)} {r : Resolve n} {s u : Store n} {p : Pending n}
    (ok : finish g r s p = some u) (g' : Option (Job n)) (r' : Resolve n) :
    finish g' r' u p = none := by
  unfold finish at ok ⊢
  split at ok
  · obtain ⟨_,_,_,_,_,_,_,stale⟩ := confined ok
    simp [stale]
  · contradiction

-- Instantiate the previous locality theorem with an actual successful write.
theorem localEffect {r : Resolve n} {s u : Store n} {x y : Lease n} {v : UInt8}
    {req : Option Request} (ok : commit r s x y v req = some u) :
    let cell := fun p : Page => some {p with head := v,version := p.version+1}
    Authority.localUpdate (fun i => some (s i)) x.key cell = some (fun i => some (u i)) := by
  rw [validated] at ok
  split at ok
  · cases ok
    simp [Authority.localUpdate]
    funext i
    by_cases e : i = x.key <;> simp [K97.writeAt,update,e]
  · contradiction

end Yuta.K11.H.Buffer
