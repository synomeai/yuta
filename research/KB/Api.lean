import YutaLang.Resolve
import YutaLink.Component

/- KB20–26. Closed providers, fixed core, no additional external allocation.
   The caller fixes the Spec independently of submitted provider blocks. -/
namespace KBApi
open YutaCore YutaUsage YutaLink ModuleBoundary

-- KB21. Scope and the permission to leave a requirement open are independent.
inductive Role where | external | internal deriving DecidableEq
def ready (role : Fin n → Role) (missing : Fin n → Bool) :=
  ∀ i, missing i = true → role i = .external
theorem distinguish (missing : Fin n → Bool) (r s : Fin n → Role)
    (h : ready r missing) (i : Fin n) (m : missing i = true)
    (bad : s i = .internal) : ready r missing ∧ ¬ready s missing := by
  refine ⟨h, fun ok => ?_⟩
  have e := ok i m
  rw [bad] at e
  contradiction

-- KB23. Keep materialization outside the index lambda: an array built inside
-- a curried lookup may be rebuilt per read. Capture both vectors in save.
@[noinline] def freeze {α : Type} {n : Nat} (f : Fin n → α) : Vector α n :=
  ⟨Array.ofFn f, Array.size_ofFn⟩
def tabulate {α : Type} {n : Nat} (f : Fin n → α) : Fin n → α :=
  let a := freeze f
  fun i => a.get i
theorem tabulate_eq {α : Type} {n : Nat} (f : Fin n → α) : tabulate f = f := by
  funext i
  unfold tabulate freeze
  simp [Vector.get]
def save {I O : Interface} (f : Component I O) : Component I O :=
  let t := freeze f.term
  let p := freeze f.plan
  have ht : t.get = f.term := tabulate_eq _
  have hp : p.get = f.plan := tabulate_eq _
  ⟨t.get, p.get, by rw [ht]; exact f.typed,
   by rw [ht]; exact f.valid, by rw [hp]; exact f.safe,
   by rw [ht,hp]; exact f.supply⟩
theorem save_eq {I O : Interface} (f : Component I O) : save f = f :=
  same (tabulate_eq _) (tabulate_eq _)

-- KB24. Reuse only exact successful kernel calls in the same process.
structure Query where
  fuel : Nat
  term : Term 0
  ty : Term 0
  deriving DecidableEq
namespace Kernel
def check (q : Query) := YutaKernel.check q.fuel ⟨.nil,q.ty⟩ q.term
structure Hit where
  key : Query
  result : {p // Accepted .nil key.term key.ty p}
  correct : check key = .ok result
def lookup (q : Query) (cache : List Hit) : Option {p // Accepted .nil q.term q.ty p} :=
  match cache with
  | [] => none
  | h::hs => if e : h.key = q then some (e ▸ h.result) else lookup q hs
theorem hit_sound (q : Query) (cache : List Hit) (p)
    (h : lookup q cache = some p) : check q = .ok p := by
  induction cache with
  | nil => contradiction
  | cons a xs ih =>
    simp only [lookup] at h
    split at h
    · next e =>
      subst q
      cases h
      exact a.correct
    · exact ih h
end Kernel

namespace Elaborator
def prepare (fuel : Nat) (spec providers target : String) : YutaLang.E YutaLang.Package := do
  let [.spec name fields] ← YutaLang.parse spec | throw "expected one fixed spec"
  unless name == target do throw "wrong spec"
  let bs ← YutaLang.parse providers
  for b in bs do
    if let .spec .. := b then throw "provider cannot replace spec"
  YutaLang.load fuel (.spec name fields :: bs) target
end Elaborator

namespace Solver
-- Enumerate named bundles; role and dependency validation stay in resolve.
def proposals (p : YutaLang.Package) : List (List String) :=
  p.providers.foldr (fun x xs => xs ++ xs.map (x.label :: ·)) [[]]
end Solver

namespace Verifier
def query (k : Nat) (x : Client n) (ds : Table n) (i : Fin n) : Query :=
  ⟨k,images ds i,sub (images ds) (lookup x.contract i)⟩

def runOne (q : Query) (cache : List Kernel.Hit) :
    YutaCheck.Result ({p // Accepted .nil q.term q.ty p} × Kernel.Hit × Bool) :=
  match h : Kernel.lookup q cache with
  | some p => .ok (p, ⟨q,p,Kernel.hit_sound q cache p h⟩,true)
  | none =>
    match e : Kernel.check q with
    | .ok p => .ok (p, ⟨q,p,e⟩,false)
    | .error err => .error err

theorem run_eq (q : Query) (cache : List Kernel.Hit) :
    (runOne q cache).map Prod.fst = Kernel.check q := by
  unfold runOne
  split
  · next e => rw [Kernel.hit_sound _ _ _ e]; rfl
  · split <;> symm <;> assumption

def build (k : Nat) (x : Client n) (env : Registry n) (c : Choice n)
    (a : Allocation) (cache : List Kernel.Hit) :
    Result (Product x env c a × List Kernel.Hit × Nat) := do
  let chosen ← select env c
  let ds : Table n := fun i => (chosen i).val
  let auditProof ← audit x.contract ds a
  let checked ← collect (F := fun i =>
    {p // Accepted .nil (images ds i) (sub (images ds) (lookup x.contract i)) p}
    × Kernel.Hit × Bool) fun i =>
      (runOne (query k x ds i) cache).mapError Problem.checker
  let slots := List.finRange n
  return (⟨ds,fun i => (checked i).1.val,fun i => (chosen i).property,auditProof.down,
    fun i => (checked i).1.property⟩,slots.map (fun i => (checked i).2.1),
    (slots.filter (fun i => (checked i).2.2)).length)

def verify (fuel : Nat) (pkg : YutaLang.Package) (names : List String)
    (cache : List Kernel.Hit := []) : YutaLang.E (YutaLang.Output × List Kernel.Hit × Nat) := do
  let ds ← YutaLang.resolve pkg names
  let slots := List.finRange pkg.spec.tel.n
  let rev := fun i => (ds i).stamp.revision
  unless (slots.map rev).Nodup do throw "duplicate revision"
  let env := fun r => (slots.find? (fun i => rev i == r)).map ds
  let (p,cs,hits) ← (build fuel pkg.spec.client env (fun i => some (rev i))
      (fun _ => none) cache).mapError reprStr
  return (⟨p.entry,p.expected,p.plan,p.sound⟩,cs,hits)
end Verifier
end KBApi

namespace KBApi
open YutaCore YutaUsage
-- Minimality within the exact successful-entry policy. A different
-- equivalence or a transport proof could reduce the set further.
theorem miss_iff (q : Query) (cache : List Kernel.Hit) :
    Kernel.lookup q cache = none ↔ ∀ h ∈ cache, h.key ≠ q := by
  induction cache with
  | nil => simp [Kernel.lookup]
  | cons h t ih =>
    by_cases e : h.key = q
    · simp [Kernel.lookup,e]
    · simp [Kernel.lookup,e,ih]

theorem necessary (queries : Fin n → Query) (cache : List Kernel.Hit)
    (redo : Fin n → Prop)
    (policy : ∀ i, ¬redo i → ∃ h ∈ cache, h.key = queries i) :
    ∀ i, Kernel.lookup (queries i) cache = none → redo i := by
  intro i miss
  apply Classical.byContradiction
  intro skip
  obtain ⟨h,m,e⟩ := policy i skip
  exact (miss_iff _ _).mp miss h m e

#print axioms save_eq
#print axioms Verifier.run_eq
#print axioms distinguish
#print axioms necessary
end KBApi
