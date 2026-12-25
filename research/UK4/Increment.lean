import research.UK35.Pipeline
import YutaLink.Link

namespace UK4.Increment
open UK2 UK35.Bridge

-- The batch attaches to the current checked exports, never to old code.
def part {d : Env} (op : Definition d) : Part :=
  ⟨UK2.Bridge.signature op.input op.output,op.term⟩

def segment {d : Env} : (ops : List (Definition d)) → UK35.Segment d [] (ops.map part)
  | [] => UK35.empty _ _
  | op::ops => op.checked.single.append (segment ops)

theorem settleEq (p : Project) :
    (segment p.exports).settle = checkBatch p.env [] (p.exports.map part) true :=
  (segment p.exports).exactCheck

structure Source where
  spec : String
  impl : String
  proof : Option String
  deriving DecidableEq

-- The receiver supplies its *current* registry, choices and allocation.
-- YutaLink checks the separate deployment obligations. Their correspondence
-- to external resources cannot be inferred from Rows source alone.
structure Receiver where
  owner : String
  provider : String
  n : Nat
  fuel : Nat
  client : YutaLink.Client n
  registry : YutaLink.Registry n
  choice : YutaLink.Choice n
  allocation : YutaLink.Allocation

def Receiver.link (r : Receiver) :=
  YutaLink.link r.fuel r.client r.registry r.choice r.allocation

inductive Failure where
  | source (msg : String)
  | provider
  | usage (msg : String)
  | link (problem : YutaLink.Problem)
  deriving Repr, DecidableEq

-- Cache keys are derived from the verified definitions. Once definitions
-- have been expanded, the backend sees only the family and data registries.
-- Laws and allocation are rechecked before using this pure code cache.
local instance : DecidableEq Expr := fun x y => decidable_of_iff (x == y) (Expr.eqb_iff x y)

structure Input where
  provider : String
  name : String
  dom : YutaLang.Rows.Key
  cod : YutaLang.Rows.Key
  families : List (String × Bool × Family)
  data : List String
  body : Expr
  fuel : Nat
  deriving DecidableEq

def inputs (p : Project) (fuel : Nat) := p.exports.map fun op =>
  Input.mk p.impl op.name op.input op.output p.env.families p.env.data
    (expanded p.env op.term) fuel

abbrev Verified (s : Source) := UK35.Pipeline.Verified s.spec s.impl s.proof

def verify (s : Source) := UK35.Pipeline.verifyProject s.spec s.impl s.proof

-- The in-memory certificate includes the complete Spec/Impl/Proof inputs
-- and a check equation. Even a law-only edit forces a new source check.
structure Receipt (s : Source) where
  verified : Verified s
  replay : verify s = .ok verified

abbrev Stored := (s : Source) × Receipt s

def reuse (s : Source) (old : Option Stored) : Option (Receipt s) := do
  let some ⟨t,r⟩ := old | none
  if eq : t = s then some (eq ▸ r) else none

def resolve (s : Source) (old : Option Stored) : E (Receipt s) :=
  match reuse s old with
  | some r => .ok r
  | none =>
    match h : verify s with
    | .error msg => .error msg
    | .ok v => .ok ⟨v,h⟩

theorem resolveEq (s : Source) (old : Option Stored) :
    (resolve s old).map Receipt.verified = verify s := by
  unfold resolve
  split
  · rename_i r _
    exact r.replay.symm
  · split <;> rename_i eq <;> exact eq.symm

abbrev Backend (α : Type) := Env → Nat → Expr → E α
variable {α : Type} {emit : Backend α}

def generate (compiler : Backend α) (j : Input) :=
  compiler {families := j.families, data := j.data} j.fuel j.body

-- Only successful code with its exact generator equation can be reused.
-- Cache membership and ordering are irrelevant to correctness.
structure Entry (emit : Backend α) where
  key : Input
  code : α
  valid : generate emit key = .ok code

structure Report (emit : Backend α) where
  entries : List (Entry emit)
  results : List (String × E α)
  hits : Nat

def prepend (j : Input) (out : E α) (valid : generate emit j = out)
    (hit : Bool) (rest : Report emit) : Report emit :=
  let items := match out with
    | .error _ => rest.entries
    | .ok code => ⟨j,code,valid⟩ :: rest.entries
  ⟨items,(j.name,out)::rest.results,rest.hits + hit.toNat⟩

def lookup (old : List (Entry emit)) (j : Input) :
    Option {c : α // generate emit j = .ok c} :=
  old.findSome? fun x =>
    if h : x.key = j then some ⟨x.code,h ▸ x.valid⟩ else none

def update (emit : Backend α) (old : List (Entry emit)) : List Input → Report emit
  | [] => ⟨[],[],0⟩
  | j::js =>
    let rest := update emit old js
    match lookup old j with
    | some x => prepend j (.ok x.val) x.property true rest
    | none => prepend j (generate emit j) rfl false rest

def clean (emit : Backend α) (js : List Input) :=
  js.map fun j => (j.name,generate emit j)

theorem updateEq (old : List (Entry emit)) (js : List Input) :
    (update emit old js).results = clean emit js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [update]
    change _ = (j.name,generate emit j)::clean emit js
    rw [← ih]
    split
    · rename_i x _
      simp only [prepend,x.property]
    · rfl

structure Cache (emit : Backend α) where
  source : Option Stored := none
  entries : List (Entry emit) := []

structure Snapshot (emit : Backend α) where
  source : Stored
  report : Report emit

def Snapshot.cache (x : Snapshot emit) : Cache emit := ⟨some x.source,x.report.entries⟩

def incremental (emit : Backend α) (old : Cache emit) (s : Source) (r : Receiver)
    (fuel : Nat) : Except Failure (Snapshot emit) := do
  let receipt ← (resolve s old.source).mapError Failure.source
  let p := receipt.verified.project
  unless r.owner == p.spec && r.provider == p.impl do throw .provider
  let _ ← ((segment p.exports).settle.mapError Failure.usage)
  let _ ← (r.link.mapError Failure.link)
  return ⟨⟨s,receipt⟩,update emit old.entries (inputs p fuel)⟩

-- Fresh source verification, full traversal of the exported budget, new
-- receiver checks, then direct compilation of every visible operation.
def rebuild (emit : Backend α) (s : Source) (r : Receiver) (fuel : Nat) :
    Except Failure (List (String × E α)) := do
  let v ← (verify s).mapError Failure.source
  let p := v.project
  unless r.owner == p.spec && r.provider == p.impl do throw .provider
  let _ ← ((checkBatch p.env [] (p.exports.map part) true).mapError Failure.usage)
  let _ ← (r.link.mapError Failure.link)
  return clean emit (inputs p fuel)

theorem exact (old : Cache emit) (s : Source) (r : Receiver) (fuel : Nat) :
    (incremental emit old s r fuel).map (·.report.results) = rebuild emit s r fuel := by
  unfold incremental rebuild
  rw [← resolveEq s old.source]
  simp only [settleEq]
  cases resolve s old.source with
  | error => rfl
  | ok v =>
    let p := v.verified.project
    cases hb : checkBatch p.env [] (p.exports.map part) true <;>
      cases r.link <;>
      simp only [p] at hb <;>
      simp only [Bind.bind,Except.bind,Except.mapError,Except.map,hb,pure,
        Except.pure] <;>
      (by_cases he : (r.owner == v.verified.project.spec && r.provider == v.verified.project.impl) = true <;>
        simp only [he] <;> first | rfl | exact congrArg Except.ok (updateEq old.entries _))

#print axioms settleEq
#print axioms resolveEq
#print axioms exact
end UK4.Increment
