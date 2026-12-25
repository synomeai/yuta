import YutaCheck.Check
import YutaCore.Integration

namespace YutaLink
open YutaCore YutaUsage

/-- Slot numbers are local to this contract. The newest slot has index zero. -/
def mentions : {n : Nat} → Term n → Fin n → Bool
  | _, .univ _, _ => false
  | _, .var j, i => decide (i = j)
  | _, .pi _ _ a b, i | _, .lam _ _ a b, i | _, .sigma _ _ a b, i =>
    mentions a i || mentions b i.succ
  | _, .app f x, i => mentions f i || mentions x i
  | _, .pack s x y, i => mentions s i || mentions x i || mentions y i
  | _, .split x m t, i => mentions x i || mentions m i.succ || mentions t i.succ.succ

structure Stamp where
  revision : Nat
  image : Term 0
  deriving DecidableEq

/-- Entries are scoped against the receiver's contract. The image is
reconstructed from the source and checked even for unused requirements. -/
structure Decl (n : Nat) where
  stamp : Stamp
  source : Term n
  pins : Fin n → Option Stamp

abbrev Registry (n : Nat) := Nat → Option (Decl n)
abbrev Choice (n : Nat) := Fin n → Option Nat
abbrev Table (n : Nat) := Fin n → Decl n

structure Key where
  world : Nat
  slot : Nat
  deriving DecidableEq

/-- Authoritative external allocation at the receiver, indexed by revision.
A slot in one world cannot be claimed twice, even across generations. -/
abbrev Allocation := Nat → Option Key

inductive Problem where
  | missing (slot : Nat)
  | wrongRevision | hidden | stale | order | linearImport | image | collision | nonLinearKey
  | checker (why : YutaCheck.Issue)
  deriving DecidableEq, Repr

abbrev Result := Except Problem

def collect {F : Fin n → Type} (f : (i : Fin n) → Result (F i)) :
    Result ((i : Fin n) → F i) :=
  match n with
  | 0 => .ok fun i => Fin.elim0 i
  | _+1 => do
    let x ← f 0
    let xs ← collect (fun i => f i.succ)
    return Fin.cases x xs

def Selected (env : Registry n) (c : Choice n) (i : Fin n) (d : Decl n) :=
  c i = some d.stamp.revision ∧ env d.stamp.revision = some d

def select (env : Registry n) (c : Choice n) :
    Result ((i : Fin n) → {d // Selected env c i d}) :=
  collect fun i => do
    match h : c i with
    | none => throw (.missing i.val)
    | some r =>
      match e : env r with
      | none => throw (.missing i.val)
      | some d =>
        if v : d.stamp.revision = r then return ⟨d,by unfold Selected; rw [v]; exact ⟨h,e⟩⟩
        throw .wrongRevision

def images (ds : Table n) : Sub n 0 := fun i => (ds i).stamp.image

def exclusive : Mode → Bool
  | .pass .linear | .pass .erased => true
  | _ => false

def key (alloc : Allocation) (ds : Table n) (i : Fin n) :=
  alloc (ds i).stamp.revision

-- Previous declarations are expanded before final checking. A reusable
-- ghost may only flow into another erased declaration. In particular it
-- cannot become executable by specializing its implementation.
def canExpand (consumer source : Mode) : Bool :=
  source == .pass .reuse ||
    (source == .pass .ghostReuse &&
      (consumer == .pass .erased || consumer == .pass .ghostReuse))

/-- Pins cover both source and signature, before any reduction. -/
structure Audited (g : Ctx n) (ds : Table n) (alloc : Allocation) : Prop where
  visible : ∀ i j, (mentions (ds i).source j || mentions (lookup g i) j) = true →
    ((ds i).pins j).isSome = true
  ordered : ∀ i j, ((ds i).pins j).isSome = true → i < j
  current : ∀ i j, ((ds i).pins j).isSome = true → (ds i).pins j = some (ds j).stamp
  reusable : ∀ i j, mentions (ds i).source j = true → canExpand (modes g i) (modes g j) = true
  unique : ∀ i j, (key alloc ds i).isSome = true → key alloc ds i = key alloc ds j → i = j
  linear : ∀ i, (key alloc ds i).isSome = true → exclusive (modes g i) = true
  rebuilt : ∀ i, sub (images ds) (ds i).source = images ds i

private def requireP (p : Prop) [Decidable p] (e : Problem) : Result (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error e

def audit (g : Ctx n) (ds : Table n) (alloc : Allocation) :
    Result (PLift (Audited g ds alloc)) := do
  let v ← requireP (∀ i j, (mentions (ds i).source j || mentions (lookup g i) j) = true →
    ((ds i).pins j).isSome = true) .hidden
  let o ← requireP (∀ i j, ((ds i).pins j).isSome = true → i < j) .order
  let c ← requireP (∀ i j, ((ds i).pins j).isSome = true →
    (ds i).pins j = some (ds j).stamp) .stale
  let r ← requireP (∀ i j, mentions (ds i).source j = true →
    canExpand (modes g i) (modes g j) = true) .linearImport
  let u ← requireP (∀ i j, (key alloc ds i).isSome = true →
    key alloc ds i = key alloc ds j → i = j) .collision
  let l ← requireP (∀ i, (key alloc ds i).isSome = true →
    exclusive (modes g i) = true) .nonLinearKey
  let b ← requireP (∀ i, sub (images ds) (ds i).source = images ds i) .image
  return ⟨v.down,o.down,c.down,r.down,u.down,l.down,b.down⟩

-- Only expansion of bodies is relevant here. A type dependency or a
-- conservative pin is not evidence that a value is read at run time.
inductive BodyPath (ds : Table n) : Fin n → Fin n → Prop where
  | direct {i j} : mentions (ds i).source j = true → BodyPath ds i j
  | step {i j k} : BodyPath ds i j → BodyPath ds j k → BodyPath ds i k

theorem Audited.livePath {g : Ctx n} {ds : Table n} {alloc : Allocation}
    (a : Audited g ds alloc) {i j : Fin n} (path : BodyPath ds i j)
    (live : (modes g i).live = true) : modes g j = .pass .reuse := by
  induction path with
  | @direct i j e =>
    have ok := a.reusable i j e
    have only : ∀ x y : Mode, x.live = true → canExpand x y = true → y = .pass .reuse := by
      intro x y l h
      simp only [canExpand, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with h | ⟨_,rfl|rfl⟩
      · exact h
      · contradiction
      · contradiction
    exact only _ _ live ok
  | step _ _ ih jh =>
    apply jh
    rw [ih live]
    rfl

end YutaLink
