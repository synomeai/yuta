import research.UK4.Increment
import research.UK4.Machine

namespace UK4.Increment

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
end UK4.Increment

namespace UK4.Increment
open UK2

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

-- Resolution over verified UK35 export tables. A priority rule is an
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
  | signature (dom cod : YutaLang.Rows.Key)
  | body (input : Input)
  | proof (spec : String) (proof : Option String)
  | demand (charges : List (String × YutaUsage.Mode × YutaUsage.Q × YutaUsage.Q))
  deriving DecidableEq

structure Index where
  revision : Nat
  order : List String
  modules : List (String × Stored)

def Index.read (db : Index) (fuel : Nat) : Key → Option Answer
  | .rules => some (.version db.revision)
  | .order => some (.scopes db.order)
  | .signature s k => do
    let p := (← db.modules.lookup s).2.verified.project
    let x ← p.exports.find? (·.name == k)
    return .signature x.input x.output
  | .implementation s k => do
    let p := (← db.modules.lookup s).2.verified.project
    return .body (← (inputs p fuel).find? (·.name == k))
  | .proof s => do
    let src := (← db.modules.lookup s).1
    return .proof src.spec src.proof
  | .usage s k => do
    let p := (← db.modules.lookup s).2.verified.project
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
            then .done ((generate UK4.compile j).map fun c => (s,c))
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

theorem editsExact (name : String) (old : Q.Saved (query name)) (fuel : Nat) (edits : List Index) :
    Q.history old (edits.map (·.read fuel)) =
      edits.map (fun db => (query name).run (db.read fuel)) := by
  rw [Q.historyEq,List.map_map]
  rfl

#print axioms globalEq
#print axioms globalReuse
#print axioms editsExact
end UK4.Increment

namespace UK4.Increment.Tests

private def moduleFor (provider : String) (flip : Bool) : UK2.E Stored := do
  let sig := "Spec Sort { inductive Bit { O; I; }
    fn reuse sort(linear x: Bit): Bit;
    law first : sort(O) = O;
    law last : sort(I) = I; }"
  let spec := if flip then (sig.replace "= O;" "= I;").replace "sort(I) = I" "sort(I) = O" else sig
  let body := if flip then "case x { O => I; I => O; }" else "x"
  let impl := "Impl " ++ provider ++ " : Spec.Sort { fn sort(x) { " ++ body ++ " } }"
  let src : Source := ⟨spec,impl,none⟩
  return ⟨src,← resolve src none⟩

-- Deliberately unsound comparison, confined to this counterexample.
private def ignoresMissing (s : Q.Saved (query "sort")) (db : Index) :=
  s.result.2.all fun (k,v) => v.isNone || decide (db.read 64 k = v)

def shadowing : UK2.E Unit := do
  let std ← moduleFor "Standard" false
  let loc ← moduleFor "Local" true
  let base : Index := ⟨1,["local","standard"],[("standard",std)]⟩
  let added := {base with modules := ("local",loc)::base.modules}
  let first := Q.start (query "sort") (base.read 64)
  let .ok ("standard",a) := first.result.1 | throw "standard.sort not resolved"
  unless ignoresMissing first added && !Q.hit first (added.read 64) do
    throw "negative dependency missing"
  let second := Q.refresh first (added.read 64)
  let .ok ("local",b) := second.result.1 | throw "local.sort not resolved"
  let z := UK25.View.node "Sort.Bit" 0 []
  unless (← run a 64 z) == z && (← run b 64 z) == .node "Sort.Bit" 1 [] do
    throw "counterexample ineffective"
  let priority := {added with order := ["standard","local"]}
  if Q.hit second (priority.read 64) then throw "stale priority"
  let .ok ("standard",_) := (Q.refresh second (priority.read 64)).result.1 | throw "order"
  if Q.hit first ({base with revision := 2}.read 64) then throw "stale rules"
  if Q.hit first (base.read 0) then throw "stale fuel"
  let unrelated := {base with modules := ("other",loc)::base.modules}
  unless Q.hit first (unrelated.read 64) do throw "unobserved edit caused miss"
  let removed := {base with modules := []}
  let failed := Q.refresh second (removed.read 64)
  let .error "unknown function sort" := failed.result.1 | throw "missing lookup"
  if Q.hit failed (base.read 64) then throw "reused failure after insertion"
  let .ok ("standard",_) := (Q.refresh failed (base.read 64)).result.1 | throw "recovery"

#eval shadowing
#guard shadowing.isOk
end UK4.Increment.Tests
