import Yuta.Kernel_EvaluationUnification
import Yuta.Kernel_EnvironmentNormalization
import Yuta.Kernel_ResourceReduction

namespace Yuta.EvaluationModel.Unification.Tests
open Yuta.Term Yuta.Term.Expr

def bit := fam "B" []
def val (i : Nat) := intro "B" i []
def enum (n : Nat) : Family := ⟨[],List.replicate n ⟨[],[]⟩⟩
def table : E Env := do equality (← declareData {} "B" (enum 2)) "EqB" bit

def resourceTests : E Unit := do
  let d ← table
  let b : Binder := ⟨lin,bit⟩
  let p : Part := ⟨bit,.var 0⟩
  let r : Part := ⟨bit,.var 1⟩
  let one := Request.mk [b] bit
  let two := Request.mk [b,b] bit
  discard <| one.fill d p.term
  reject "duplicate" "binder usage" (checkBatch d [b] [p,p])
  reject "left alone" "binder usage" (two.fill d p.term)
  reject "right alone" "binder usage" (two.fill d r.term)
  let a ← Yuta.ProjectChecking.inspect d [b,b] p
  let c ← Yuta.ProjectChecking.inspect d [b,b] r
  discard <| (a.single.append c.single).settle
  discard <| checkBatch d [b,b] [p,r]
  discard <| Yuta.ProjectChecking.discharge d [b,b] [p,r]
  reject "same demand twice" "binder usage" (Yuta.ProjectChecking.discharge d [b,b] [p,p])
  reject "wrong type" "type mismatch" (Yuta.ProjectChecking.discharge d [b] [⟨.univ 0,p.term⟩])

-- Same erased bit, same term, same resource demand. An equation may
-- constrain the bit, or merely refer to it. Both examples are closed.
def roleTests : E Unit := do
  let d ← table
  let off : YutaUsage.Grant := .erased
  let req := fun rhs => sigma off .index bit (fam "EqB" [.var 0,rhs])
  let fixed := req (val 0)
  let free := req (.var 0)
  let build := fun s x => pack s x (reflAt "EqB" x)
  for s in [fixed,free] do
    let t := build s (val 0)
    discard <| Request.fill ⟨[],s⟩ d t
    unless (← Yuta.Observation.observe d s t) == .pair [] do throw "unexpected payload"
  discard <| Request.fill ⟨[],free⟩ d (build free (val 1))
  reject "erased choice still matters" "type mismatch"
    (Request.fill ⟨[],fixed⟩ d (build fixed (val 1)))
  -- Retaining equality evidence is permitted by the kernel.
  let kept := sigma lin lin bit (fam "EqB" [.var 0,.var 0])
  let t := build kept (val 0)
  discard <| Request.fill ⟨[],kept⟩ d t
  unless (← Yuta.Observation.observe d kept t) == .pair [.node "B" 0 [],.node "EqB" 0 []] do
    throw "expected a retained equality constructor"

-- Two independent occurrences of the same closed problem. A patch fills
-- empty fields, leaving already supplied solutions alone. No extra checker.
section Symmetry
variable {X : Type}

def swapSlots (p : Bool → X) : Bool → X := fun i => p (!i)
def fillSlots (p r : Bool → Option X) := fun i => (p i).or (r i)
def allFilled (p : Bool → Option X) := ∀ i, (p i).isSome = true

-- A symmetry of the *whole* partial-solution structure, even if a role
-- selector knows every completion. This model uses independent slots only.
theorem slotSymmetry (p r : Bool → Option X) :
    swapSlots (swapSlots p) = p ∧
    swapSlots (fillSlots p r) = fillSlots (swapSlots p) (swapSlots r) ∧
    (allFilled (swapSlots p) ↔ allFilled p) := by
  refine ⟨by funext i; simp [swapSlots],rfl,?_,fun h i => h (!i)⟩
  intro h i
  simpa [swapSlots] using h (!i)

-- Even an assignment of roles to actual checked solutions, allowed to
-- depend on both values, cannot always pick exactly one role invariantly.
theorem noExclusiveRoles {d : Env} {q : Request} (x : Solution d q)
    (role : (Bool → Solution d q) → Bool → Prop)
    (natural : ∀ p i, role (swapSlots p) (!i) ↔ role p i) :
    ¬∀ p, role p false ↔ ¬role p true := by
  intro unique
  let p := fun _ : Bool => x
  have same : role p true ↔ role p false := natural p false
  have eq := same.trans (unique p)
  exact (fun h => (eq.mp h) h) (eq.mpr (fun h => (eq.mp h) h))

-- A receiver observation breaks the symmetry. Only independence on
-- admissible completions justifies omitting a coordinate.
theorem differentClients {d : Env} {q : Request} (x y : Solution d q) (diff : x.val ≠ y.val) :
    (∃ read : Solution d q → Expr, ∀ a _b : Solution d q, a.val = read a) ∧
    ¬∃ read : Solution d q → Expr, ∀ a b : Solution d q, b.val = read a := by
  refine ⟨⟨Subtype.val,fun _ _ => rfl⟩,?_⟩
  rintro ⟨read,h⟩
  exact diff ((h x x).trans (h x y).symm)

end Symmetry

#print axioms slotSymmetry
#print axioms noExclusiveRoles
#print axioms differentClients

def residualTests : E Unit := do
  let d ← table
  let inspect := fun live => infer d 511 live []
  let x := val 1
  let y := val 0
  let e := reflAt "EqB" x
  let first : Binder := ⟨lin,bit⟩
  let last := Binder.index (fam "EqB" [.var 1,.var 0])
  let fields := [first,first,last]
  -- Both prefixes typecheck. Only the matching prefix accepts this proof.
  discard <| checkArgs inspect true [first,first] [x,y]
  discard <| checkArgs inspect true fields [x,x,e]
  discard <| checkArgsFrom inspect true [x,x] [last] [e]
  reject "residual law changed" "type mismatch"
    (checkArgsFrom inspect true [y,x] [last] [e])
  reject "same law in one pass" "type mismatch" (checkArgs inspect true fields [x,y,e])
  -- Distinguish the order of the two substitutions with an asymmetric law.
  let ordered := Binder.index (fam "EqB" [.var 1,x])
  discard <| checkArgsFrom inspect true [y,x] [ordered] [e]
  reject "reversed prefix" "type mismatch" (checkArgsFrom inspect true [x,y] [ordered] [e])
  let pair := sigma lin lin bit bit
  for a in [x,y] do
    for b in [x,y] do
      let out ← Yuta.Observation.observe d pair (pack pair a b)
      unless out == .pair [.node "B" (if a == x then 1 else 0) [],
          .node "B" (if b == x then 1 else 0) []] do throw "pair observation"

def synthesisTests : E Unit := do
  let d ← table
  let fn := pi .once lin bit bit
  let idFn := lam .once lin bit (.var 0)
  let eq := fun x y => fam "EqB" [x,y]
  let goal := Request.mk [] fn
  let .none ← goal.solve d 0 | throw "expected incomplete search"
  let some impl ← goal.solve d 2 | throw "identity missing"
  same impl.val idFn
  let sameBit := Request.mk [] (eq (val 1) (val 1))
  let some proof ← sameBit.solve d 2 | throw "proof missing"
  same proof.val (reflAt "EqB" (val 1))
  -- One problem whose first component is code and second is its dependent law.
  let spec := sigma lin .index fn (eq (app (.var 0) (val 1)) (val 1))
  let some both ← Request.solve ⟨[],spec⟩ d 5 | throw "joint synthesis failed"
  discard <| replay d spec both.val 512
  let .pack _ f _ := both.val | throw "expected a dependent pair"
  same f idFn
  let flip := lam .once lin bit (elim "B" [[],[]] (lam .many .index bit bit)
    [val 1,val 0] (.var 0))
  discard <| goal.fill d flip
  reject "same type, broken law" "type mismatch"
    (Request.fill ⟨[],spec⟩ d (pack spec flip proof.val))
  -- A weak receiver law on a single input may allow different observations.
  let keep := lam .once lin bit (elim "B" [[],[]] (lam .many .index bit bit)
    [val 1,val 1] (.var 0))
  discard <| Request.fill ⟨[],spec⟩ d (pack spec keep proof.val)
  unless (← Yuta.Observation.observe d bit (app keep (val 0))) == .node "B" 1 [] &&
         (← Yuta.Observation.observe d bit (app f (val 0))) == .node "B" 0 [] do
    throw "expected a distinguishing observation"
  -- Same opaque request under equal signatures, different expanded bodies.
  let install := fun t => {d with globals := [⟨"op",⟨lin,fn⟩,.definition t⟩]}
  let old := install idFn
  let new := install flip
  let s ← goal.fill old (.global "op")
  let h : Yuta.ProjectChecking.SameInterface old new := ⟨rfl,rfl,rfl⟩
  match fresh : new.audit true with
  | .error msg => throw msg
  | .ok _ =>
    let moved := Yuta.ProjectChecking.replayOpaque h (sound s).1 fresh s
    discard <| goal.fill new moved.val
  same (app (expanded old s.val) (val 1)) (val 1)
  same (app (expanded new s.val) (val 1)) (val 0)

-- A finite table is test input only. The receiver fixes the state space,
-- transitions, initial state and allowed states. A producer suggests a cover.
def state := fam "State" []
def tag (j : Nat) := intro "State" j []
def hist := fam "Hist" []
def member (k : String) (x : Expr) := fam k [x]
def subset (xs : List Nat) : Family := ⟨[state],xs.map fun i => ⟨[],[tag i]⟩⟩
def transition (row : List Nat) (x : Expr) :=
  elim "State" (row.map fun _ => []) (lam .many .index state state) (row.map tag) x

def finite (n start : Nat) (rows : List (List Nat)) (allowed cover : List Nat)
    (dropLast := false) : E Unit := do
  let d ← declare {} "State" (enum n)
  let histories : Family := ⟨[],⟨[],[]⟩::rows.map fun _ => ⟨[.child lin []],[]⟩⟩
  let d ← declare d "Hist" histories
  let d ← declare d "Allowed" (subset allowed)
  let run := lam .once lin hist (elim "Hist" (Selection.recurse.routes histories)
    (lam .many .index hist state) (tag start::rows.map fun row =>
      lam .once .index hist (lam .once lin state (transition row (.var 0)))) (.var 0))
  let claim := pi .once lin hist (member "Allowed" (app run (.var 0)))
  Request.form ⟨[],claim⟩ d
  let d ← declare d "Cover" (subset cover)
  let mot := lam .many .index hist (member "Cover" (app run (.var 0)))
  -- Missing evidence deliberately produces an out-of-range constructor.
  -- No Boolean model-checking verdict is trusted by the receiver.
  let witness := fun i => intro "Cover" (cover.idxOf i) []
  let byCover := fun target branches subject =>
    elim "Cover" (cover.map fun _ => []) (lam .many .index state
      (lam .many .index (member "Cover" (.var 0)) target)) branches subject
  let steps := rows.map fun row =>
    byCover (member "Cover" (transition row (.var 1)))
      (cover.map fun i => witness (row[i]?.getD n)) (.var 0)
  let bodies := witness start::steps
  let ih ← derive d [⟨lin,hist⟩] "Hist" .recurse mot (.var 0)
    (if dropLast then bodies.dropLast else bodies)
  let result := byCover (member "Allowed" (.var 1))
    (cover.map fun i => intro "Allowed" (allowed.idxOf i) []) ih
  let s ← Request.fill ⟨[],claim⟩ d (lam .once lin hist result)
  discard <| replay d claim s.val 512

def modelTests : E Unit := do
  let ops := [[1,0,2,3],[0,0,3,3]]
  finite 4 0 ops [0,1,2] [1,0]
  finite 3 1 [[1,2,0]] [0,1,2] [0,1,2]
  reject "incomplete branches" "coverage" (finite 4 0 ops [0,1,2] [0,1] true)
  reject "missing start" "invalid constructor" (finite 4 0 ops [0,1,2] [1])
  reject "not closed" "invalid constructor" (finite 4 0 ops [0,1,2] [0])
  reject "unsafe state" "invalid constructor" (finite 4 0 ops [0] [0,1])
  reject "changed transition" "invalid constructor" (finite 4 0 [[3,0,2,3]] [0,1,2] [0,1])

#eval show IO Unit from do
  IO.ofExcept resourceTests
  IO.println "UK2: joint budget counterexamples passed"
  IO.ofExcept roleTests
  IO.println "UK2: erased choices and retained equality evidence passed"
  IO.ofExcept residualTests
  IO.println "UK2: dependent residuals, order and four independent pairs passed"
  IO.ofExcept synthesisTests
  IO.println "UK2: shared search and receiver-relative exchange passed"
  IO.ofExcept modelTests
  IO.println "UK2: history induction from finite covers passed"

end Yuta.EvaluationModel.Unification.Tests
