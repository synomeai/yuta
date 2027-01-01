import Yuta.Kernel_ProgramIncrement
import Yuta.Kernel_ProgramMachine
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

namespace Yuta.ProgramEvaluation.Increment

-- A deterministic query can branch on a failed lookup. In particular it
-- can inspect a candidate list before deciding which names to resolve.
inductive Q (K V R : Type) where
  | done (result : R)
  | ask (key : K) (next : Option V → Q K V R)

namespace Q
variable {K V R : Type}

abbrev World (K V : Type) := K → Option V
abbrev Trace (K V : Type) := List (K × Option V)

def run (w : World K V) : Q K V R → R × Trace K V
  | .done result => (result,[])
  | .ask k next =>
    let answer := w k
    let (r,log) := run w (next answer)
    (r,(k,answer)::log)

def Agrees (w : World K V) (log : Trace K V) :=
  ∀ item ∈ log, w item.1 = item.2

theorem same (q : Q K V R) (w e : World K V)
    (ok : Agrees e (q.run w).2) : q.run e = q.run w := by
  induction q with
  | done => rfl
  | ask k next ih =>
    simp only [run,Agrees,List.mem_cons] at ok
    have key : e k = w k := ok _ (.inl rfl)
    have tail := ih (w k) (fun item h => ok item (.inr h))
    simp only [run,key,tail]

-- The old environment exists only in a proof. A stored trace cannot be
-- constructed from unauthenticated key/value pairs alone.
structure Saved (q : Q K V R) where
  result : R × Trace K V
  origin : ∃ w, q.run w = result

variable [DecidableEq V] {q : Q K V R}

def hit (s : Saved q) (e : World K V) :=
  s.result.2.all fun a => decide (e a.1 = a.2)

theorem hitEq (s : Saved q) (e : World K V) (ok : hit s e = true) :
    q.run e = s.result := by
  obtain ⟨w,h⟩ := s.origin
  rw [← h]
  apply same
  rw [h]
  simpa only [hit,List.all_eq_true,decide_eq_true_eq,Agrees] using ok

def start (q : Q K V R) (w : World K V) : Saved q := ⟨q.run w,w,rfl⟩

def refresh (s : Saved q) (e : World K V) : Saved q :=
  if hit s e then s else start q e

theorem refreshEq (s : Saved q) (e : World K V) :
    (refresh s e).result = q.run e := by
  unfold refresh
  split
  · rename_i h
    exact (hitEq s e h).symm
  · rfl

def history (s : Saved q) : List (World K V) → List (R × Trace K V)
  | [] => []
  | e::es =>
    let next := refresh s e
    next.result :: history next es

-- Stronger than final-result equality: observations *and* new dependencies
-- agree after every edit, including failure, insertion and removal.
theorem historyEq (s : Saved q) (edits : List (World K V)) :
    history s edits = edits.map (fun e => q.run e) := by
  induction edits generalizing s with
  | nil => rfl
  | cons e es ih => simp only [history,List.map_cons,refreshEq,ih]

#print axioms same
#print axioms historyEq
end Q
end Yuta.ProgramEvaluation.Increment

namespace Yuta.ProgramEvaluation.Increment
open Yuta.Term Yuta.ProjectChecking

local instance : DecidableEq Expr := fun x y => decidable_of_iff (x == y) (Expr.eqb_iff x y)

-- Exactly the binding and slot read by the global rule. Moving a global
-- changes its cost coordinate, even when the binding remains identical.
def globalEnv (d : Env) (name : String) :=
  (d.globals.zipIdx.find? fun (e,_) => e.name == name).map fun (e,i) => (e.binding,i)

def inferGlobal (n : Nat) (active : Bool) (g : Ctx) (name : String) :
    Q String (Binder × Nat) (E Info) :=
  match n with
  | 0 => .done (.error checkingExhausted)
  | _+1 => .ask name fun
    | none => .done (.error "unknown global")
    | some (b,i) => .done (.ok ⟨b.ty,fun j => if active && j == g.length+i then 1 else 0⟩)

theorem globalEq (d : Env) (n : Nat) (active : Bool) (g : Ctx) (name : String) :
    ((inferGlobal n active g name).run (globalEnv d)).1 = infer d n active g (.global name) := by
  cases n with
  | zero => rfl
  | succ =>
    simp only [inferGlobal,Q.run,globalEnv,infer]
    cases d.globals.zipIdx.find? (fun (e,_) => e.name == name) <;> rfl

theorem globalReuse (d e : Env) (n : Nat) (active : Bool) (g : Ctx) (name : String)
    (agree : Q.Agrees (globalEnv e) ((inferGlobal n active g name).run (globalEnv d)).2) :
    infer e n active g (.global name) = infer d n active g (.global name) := by
  rw [← globalEq,← globalEq, Q.same _ _ _ agree]

-- Resolution over verified Yuta.ProjectChecking export tables. A priority rule is an
-- explicit input here. It does not silently change the Rows parser.
inductive Key where
  | rules
  | order
  | signature (scope name : String)
  | implementation (scope name : String)
  | proof (scope : String)
  | usage (scope name : String)
  deriving DecidableEq

inductive Answer where
  | version (rule : Nat)
  | scopes (names : List String)
  | signature (dom cod : Expr)
  | body (input : Input)
  | proof (spec : String) (proof : Option String)
  | demand (charges : List (String × YutaUsage.Grant × YutaUsage.Q × YutaUsage.Q))
  deriving DecidableEq

structure Index (verify : Source → E Project) where
  revision : Nat
  order : List String
  modules : List (String × Stored verify)

variable {verify : Source → E Project}

def Index.read (db : Index verify) (fuel : Nat) : Key → Option Answer
  | .rules => some (.version db.revision)
  | .order => some (.scopes db.order)
  | .signature s k => do
    let p := (← db.modules.lookup s).2.project
    let x ← p.exports.find? (·.name == k)
    return .signature x.input x.output
  | .implementation s k => do
    let p := (← db.modules.lookup s).2.project
    return .body (← (inputs p fuel).find? (·.name == k))
  | .proof s => do
    let src := (← db.modules.lookup s).1
    return .proof src.spec src.proof
  | .usage s k => do
    let p := (← db.modules.lookup s).2.project
    let x ← p.exports.find? (·.name == k)
    let .ok _ := (segment p.exports).settle | none
    return .demand (p.env.globals.zipIdx.map fun (item,i) =>
      (item.name,item.binding.mode,(x.checked.demand i).get 0,(x.checked.demand i).get 1))

abbrev Resolve := Q Key Answer (E (String × Code))

def candidate (name : String) : List String → Resolve
  | [] => .done (.error s!"unknown function {name}")
  | s::ss => .ask (.signature s name) fun
    | none => candidate name ss
    | some (.signature a b) => .ask (.proof s) fun
      | some (.proof ..) => .ask (.usage s name) fun
        | some (.demand _) => .ask (.implementation s name) fun
          | some (.body j) =>
            if j.dom == a && j.cod == b && j.name == name
            then .done ((generate Yuta.ProgramEvaluation.compile j).map fun c => (s,c))
            else .done (.error "export mismatch")
          | _ => .done (.error "missing implementation")
        | _ => .done (.error "resource failure")
      | _ => .done (.error "unverified")
    | _ => .done (.error "signature failure")

def query (name : String) : Resolve :=
  .ask .rules fun
    | some (.version _) => .ask .order fun
      | some (.scopes ss) => candidate name ss
      | _ => .done (.error "missing priority")
    | _ => .done (.error "missing rules")

theorem editsExact (name : String) (old : Q.Saved (query name)) (fuel : Nat) (edits : List (Index verify)) :
    Q.history old (edits.map (·.read fuel)) =
      edits.map (fun db => (query name).run (db.read fuel)) := by
  rw [Q.historyEq,List.map_map]
  rfl

#print axioms globalEq
#print axioms globalReuse
#print axioms editsExact
end Yuta.ProgramEvaluation.Increment
