import research.OpenPolicy
import research.CompletionSafety

/-! B4.3d: a receiver derives a substitution certificate from scoped terms.
    The accepted body (hence the demand) is fixed by the caller. -/
namespace Receive
open YutaCore YutaUsage YutaCheck
variable {n m : Nat} {g : Ctx n} {t A : Term n} {p : Plan n}

private def collect : {k : Nat} → {B : Fin k → Type} →
    ((i : Fin k) → Result (B i)) → Result ((i : Fin k) → B i)
  | 0, _, _ => .ok fun i => Fin.elim0 i
  | _+1, B, f => do
    let x ← f 0
    let xs ← collect (B := fun i => B i.succ) (fun i => f i.succ)
    return Fin.cases x xs

private structure Image (h : Ctx m) (x b : Term m) (used : Prop) where
  plan : Plan m
  typed : AtType h x b
  valid : Valid x
  supply : used → Uses h true x plan

-- In an index position, still check the type and structural permissions.
-- Do not demand a consuming derivation for an unvisited image.
private def image (fuel : Nat) (h : Ctx m) (x b : Term m) (q : Q) :
    Result (Image h x b (q ≠ 0)) := do
  let ⟨u,typed⟩ ← infer fuel h x
  let join ← convert fuel u b
  let valid ← validate fuel x
  if nz : q ≠ 0 then
    let ⟨plan,use⟩ ← scan fuel h x
    return ⟨plan,⟨u,typed,join.down⟩,valid.down,fun _ => use⟩
  else return ⟨.missing,⟨u,typed,join.down⟩,valid.down,fun h => False.elim (nz h)⟩

def receive (fuel : Nat) (a : Accepted g t A p) (h : Ctx m) (s : YutaCore.Sub n m) :
    Result {r : Plan.Images n m // Admissible g h s r p} := do
  let ctx ← context fuel h
  let xs ← collect (B := fun i => Image h (s i) (sub s (lookup g i)) ((p.demand i).get 0 ≠ 0))
    (fun i => image fuel h (s i) (sub s (lookup g i)) ((p.demand i).get 0))
  let r : Plan.Images n m := fun i => (xs i).plan
  let _ : Decidable (Upper g h (Plan.columns r)) := by unfold Upper Below; infer_instance
  if u : Upper g h (Plan.columns r) then
    if b : Budget h (act (Plan.columns r) p.demand) then
      return ⟨r,⟨⟨a.typed.context,ctx.down.1,fun i => (xs i).typed⟩,ctx.down.2,
        fun i => (xs i).valid,u,fun i => (xs i).supply,b⟩⟩
    throw (.rejected .budget)
  throw (.rejected .capture)

-- The output gives both the receiver's checked substitution and an accepted
-- instantiated body. A producer cannot pass its own plan, budget or derivation.
def instantiate (fuel : Nat) (a : Accepted g t A p) (h : Ctx m) (s : YutaCore.Sub n m) :
    Result {q : Plan m // Accepted h (sub s t) (sub s A) q} := do
  let ⟨r,ok⟩ ← receive fuel a h s
  return ⟨p.replace r,a.substitute ok⟩

-- Even independently derived certificates for equal images force the same
-- plan; this also covers differences confined to type-only images.
theorem agreement (a : Accepted g t A p) {h : Ctx m} {s u : YutaCore.Sub n m}
    {r v : Plan.Images n m} (x : Admissible g h s r p) (y : Admissible g h u v p)
    (same : ∀ i, modes g i ≠ .index → s i = u i) :
    p.replace r = p.replace v ∧
    YutaRun.emit (p.replace r) = YutaRun.emit (p.replace v) := by
  have e := CompletionSafety.samePlan a x y same
  exact ⟨e,congrArg YutaRun.emit e⟩
end Receive

namespace Receive.Tests
open YutaCore YutaUsage YutaCheck InternalCompletion

def two (b : Mode) := Ctx.bind (Ctx.bind carrier lin (.var 0)) b (.var 1)
def pairTy := Term.sigma lin lin (.var (2 : Fin 3)) (.var 3)
def pairBody := Term.pack pairTy (.var 1) (.var 0)
def pairPlan : Plan 3 := .pack lin lin (.var 1) (.var 0)
theorem pairOk : Accepted (two lin) pairBody pairTy pairPlan :=
  sound (fuel := 8) (by rfl)

-- All images type-check when two slots alias. The certificate must still fail.
def aliasPair : YutaCore.Sub 3 3 := fun i => if i == 0 then .var 1 else .var i
example : (receive 8 pairOk (two lin) aliasPair).isOk = false := by rfl
example : (receive 8 pairOk (two era) Term.var).isOk = false := by rfl

-- An extra linear value in the target cannot just disappear.
def extra := Ctx.bind (two lin) lin (.var 2)
example : (receive 8 pairOk extra (Term.var ∘ Fin.succ)).isOk = false := by rfl

-- A redex in an image is legal: the postcondition converts after substitution.
open OpenPolicy.Core in
def wrapStep : YutaCore.Sub 6 6 := fun i =>
  if i == 3 then .lam .once lin (.var 5) (.app (.var 4) (.var 0)) else .var i
open OpenPolicy.Core in
example : (receive 8 accepted gamma wrapStep).isOk = true := by rfl
open OpenPolicy.Core in
example : (receive 0 accepted gamma wrapStep).isOk = false := by rfl

-- No producer assumptions are used in the kernel preservation argument.
theorem stages {n m k} {g : Ctx n} {h : Ctx m} {j : Ctx k} {t A : Term n}
    {p : Plan n} {s : YutaCore.Sub n m} {u : YutaCore.Sub m k}
    (a : Accepted g t A p)
    (x : {r // Admissible g h s r p})
    (y : {v // Admissible h j u v (p.replace x.val)}) :
    Accepted j (sub (sub u ∘ s) t) (sub (sub u ∘ s) A)
      (p.replace (Plan.replace y.val ∘ x.val)) :=
  a.staged x.property y.property
end Receive.Tests

namespace Receive.Tests
open YutaCore YutaUsage YutaCheck InternalCompletion

-- Conservative transport can fail even though the current body needs the
-- argument only once. Final acceptance cannot endorse an earlier interface.
def singleton (b : Mode) : Ctx 1 := .bind .nil b (.univ 0)
theorem onceUsed : Accepted (singleton (.pass .reuse)) (.var 0) (.univ 0) (.var 0) :=
  sound (fuel := 4) (by rfl)
example : (receive 4 onceUsed (singleton lin) Term.var).isOk = false := by rfl
example : (check 4 (singleton lin) (.var 0) (.univ 0)).isOk = true := by rfl
example : (receive 4 onceUsed (singleton (.pass .reuse)) Term.var).isOk = true := by rfl

-- No consuming derivation is needed for a type-only image, even though
-- the type and structural permissions are checked.
def skipBody : Term 1 := .pi .once lin (.var 0) (.var 1)
theorem skipOk : Accepted carrier skipBody (.univ 0) .missing :=
  sound (fuel := 4) (by rfl)
example : (receive 4 skipOk carrier Term.var).isOk = true := by rfl
example : (receive 4 skipOk carrier (fun _ => .univ 0)).isOk = false := by rfl
end Receive.Tests

namespace Receive.Partition
variable {U V M Choice : Type}
-- A fixed front end publishes only message m. The back end sees v too.
-- The action must work uniformly for every u still consistent with m.
theorem split_iff (allowed : U → V → Choice → Prop) (send : U → M) :
    (∃ select : M → V → Choice, ∀ u v, allowed u v (select (send u) v)) ↔
    ∀ m v, ∃ a, ∀ u, send u = m → allowed u v a := by
  constructor
  · rintro ⟨select,ok⟩ m v
    refine ⟨select m v, ?_⟩
    rintro u rfl
    exact ok u v
  · intro ok
    exact ⟨fun m v => Classical.choose (ok m v),
      fun u v => Classical.choose_spec (ok (send u) v) u rfl⟩

-- If the required choice is unique, the message cannot merge two
-- inputs which some continuation distinguishes.
theorem distinguish (goal : U → V → Choice) (send : U → M) (select : M → V → Choice)
    (ok : ∀ u v, goal u v = select (send u) v)
    {x y : U} (v : V) (different : goal x v ≠ goal y v) : send x ≠ send y := by
  intro same
  apply different
  rw [ok x v, ok y v, same]
end Receive.Partition
