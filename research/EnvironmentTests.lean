import research.AbstractMachine
import research.DynamicEvaluation
import research.MachineObservation
import research.ProgramTermination
import research.TemplateCertificate
import research.ObservationTests
import Yuta.Kernel.Iota
import research.EnvironmentNormalization
import research.ResourceReduction

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Metatheory.Tests
open Yuta.Term Yuta.Term.Tests Expr

-- m n : N, v : At m or At n. The motive selects n behind the pair.
def exampleTerm (i : Nat) (v : Expr) :=
  let pair := sigma .index .index N N
  let t := Expr.split (pack pair z z) (atN (.var 2)) (.var 2)
  let f := lam .once .index N (lam .once .index N (lam .once lin (atN (.var i)) t))
  apps f [z,s z,v]

def regression : E Unit := do
  let d ← table
  let q := Request.mk [] (atN (s z))
  let bad := exampleTerm 1 nilV
  unless (← compute bad) == nilV do throw "wrong witness"
  reject (q.check d nilV) "type mismatch"
  reject (q.check d bad) "type mismatch"
  let good := consV z nilV
  unless (← q.reduce d (exampleTerm 0 good) 96) == good do throw "wrong result"
  -- The motive uses the pair itself under a binder.
  let pair := sigma .index .index N N
  let env ← declare d "P" ⟨[pair],[⟨[.stored (.index pair)],[.var 0]⟩]⟩
  let pred := fun x => fam "P" [x]
  let p := pack pair z (s z)
  let m := pi .once .index N (pred (.var 1))
  let body := lam .once .index N (intro "P" 0 [pack pair (.var 2) (.var 1)])
  let goal := Request.mk [] (pi .once .index N (pred p))
  let next ← goal.reduce env (.split p m body) 1 true
  unless next == lam .once .index N (intro "P" 0 [p]) do throw "component order"
  let rebuilt := apps (rebuild (consV (.var 2) (.var 0))) [s z,good]
  unless (← q.reduce d rebuilt 96) == good do throw "indexed recursion"

#eval regression
#guard regression.isOk
#print axioms Yuta.Term.Expr.eqb_iff
end Yuta.Metatheory.Tests

namespace Yuta.Metatheory.Tests
open Yuta.Term Yuta.Term.Tests Expr

-- A different normal constructor cannot replace the input, at any fuel.
theorem noSwap {d q} (r : Result d q z) : r.term ≠ s z := by
  have h := r.reached
  simp only [expanded,z,expand,List.map_nil] at h
  rw [← h.stable (by simp [normal])]
  intro bad
  cases bad

def declarations : E Unit := do
  let d ← table
  let tree := fam "Tree" []
  let leaf := intro "Tree" 0 []
  let node := fun x y => intro "Tree" 1 [x,y]
  let child := Field.child (.reuse) []
  let shape : Family := ⟨[],[⟨[],[]⟩,⟨[child,child],[]⟩]⟩
  reject (declare d "Tree" shape) "sharing requires evidence"
  let env ← declareData d "Tree" shape
  env.audit
  let q := Request.mk [⟨.reuse,tree⟩] tree
  q.check env (node (.var 0) (.var 0))
  reject (Request.check ⟨[⟨lin,tree⟩],tree⟩ env (node (.var 0) leaf)) "binder usage"
  let t := node leaf (node leaf leaf)
  let fold ← derive env [] "Tree" .recurse (lam .many .index tree tree) t
    [leaf,node (.var 2) (.var 0)]
  let value ← dataValue env "Tree" [] fold 64
  unless value.result.term == t do throw "recursive shared field"
  reject (declareData d "Tree" ⟨[],[⟨[child,.stored ⟨lin,N⟩],[]⟩]⟩) "opaque resource"
  reject (declareData d "Tree" ⟨[],[⟨[.stored ⟨lin,tree⟩],[]⟩]⟩) "unknown family"
  reject (declare d "Escapes" ⟨[N],[⟨[],[.var 0]⟩]⟩) "unbound index"
  reject (declare d "Nested" ⟨[N],[⟨[],[app (lam .once .index N (.var 1)) z]⟩]⟩)
    "unbound index"

def combined : E Unit := do
  let d ← (← table).extend ⟨"g",⟨lin,N⟩,.definition z⟩
  let use : Part := ⟨N,.global "g"⟩
  let free : Part := ⟨pi .many lin N N,lam .many lin N (.var 0)⟩
  checkProgram d [use,free] [] 32
  checkProgram d [free] [use] 32
  reject (checkProgram d [free] [] 32) "binder usage"
  reject (checkProgram d [use] [use] 32) "binder usage"
  reject (checkProgram d [use] [] 0) "conversion budget"

def limits : E Unit := do
  let d ← table
  let q := Request.mk [] N
  let deep := Nat.repeat s 260
  let t := app (lam .once lin N (deep (.var 0))) (deep z)
  q.check d t
  let some u := step t | throw "missing beta"
  let .unknown _ := q.assess d u 256 | throw "expected inconclusive check"
  let .accepted _ := q.assess d u | throw "expected retry success"
  let .rejected _ := q.assess d nilV | throw "expected definite mismatch"
  let indexed := Request.mk [] (atN (Nat.repeat s 100 z))
  -- Comparing the two indices used to run out of its fixed budget here.
  let .rejected _ := indexed.assess d nilV | throw "expected a deep mismatch"
  let .unknown _ := classify (computeAt 0 t) | throw "normalization timeout"

/-- Comparison has no practical step limit, so it must only ever see terms
that were already typed. Each request hides a diverging term somewhere, and
each would hang if a comparison came before the check of its operands. -/
def diverging : E Unit := do
  let d ← table
  let u := Expr.univ 0
  let dup := Expr.lam .many .index u (.app (.var 0) (.var 0))
  let omega := app dup dup
  -- Converts to a universe, but only by discarding the diverging argument.
  let fake := app (.lam .many .index u (.univ 1)) omega
  let old := Request.mk [] N
  let rejects := fun (q : Request) (d : Env) (t : Expr) => do
    if (q.check d t).isOk then throw s!"accepted a diverging term in {repr t}"
    if (q.solve d 2 [t] 64).isOk then throw "searched for a diverging goal"
  for bad in [omega,fake] do
    rejects ⟨[],bad⟩ d u
    rejects ⟨[.index bad],N⟩ d z
    rejects ⟨[],atN bad⟩ d nilV
    rejects ⟨[],pi .many .index bad N⟩ d (.lam .many .index bad z)
    for t in [bad,.app bad z,.app (.lam .many .index bad z) z,.pack bad z z,
        .split bad N z,.elim "N" [[],[true]] bad [z,s (.var 0)] z,
        .elim "N" [[],[true]] (.lam .many .index N N) [bad,bad] bad,s bad] do
      if (old.check d t).isOk then throw s!"accepted a diverging term in {repr t}"
    if (d.extend ⟨"w",⟨.index,bad⟩,.external⟩).isOk then throw "declared a diverging type"
    if (d.extend ⟨"w",⟨.index,N⟩,.definition bad⟩).isOk then throw "defined a diverging term"
    rejects old {d with globals := ⟨"w",⟨.index,bad⟩,.external⟩::d.globals} (.global "w")
    if (declare d "W" ⟨[bad],[]⟩).isOk then throw "declared a diverging index"
    if (declare d "W" ⟨[],[⟨[.stored (.index bad)],[]⟩]⟩).isOk then throw "declared a diverging field"
    if (declareData d "W" ⟨[],[⟨[.stored ⟨lin,bad⟩],[]⟩]⟩).isOk then throw "declared diverging data"

#eval declarations
#eval combined
#eval limits
#eval diverging
#guard [declarations,combined,limits,diverging].all Except.isOk
#print axioms noSwap
end Yuta.Metatheory.Tests

namespace Yuta.Metatheory.Tests
open Yuta.Term Yuta.Term.Tests Expr

-- A type-preserving assignment which aliases two linear variables.
def token : Binder := ⟨lin,.univ 0⟩
def aliasSub : Sub := fun _ => .var 0
def twoSlots : Ctx := [token,token]
def oneSlot : Ctx := [token]
def merge : Nat → Fin twoSlots.length → YutaUsage.D := fun i _ => delta 0 i

theorem aliasTyped : Maps {} aliasSub twoSlots oneSlot := by
  intro i b found
  have same : b = token := by
    have mem := List.mem_of_getElem? found
    simpa [twoSlots] using mem
  subst b
  simp only [token,lift,mapVars,runUniv]
  have h : TypesWith Listed (asSig {}) oneSlot (.var 0) (lift 1 token.ty) := .var (b := token) (g := oneSlot) rfl
  simp only [token,lift,mapVars] at h
  exact h

theorem aliasOverBudget : ¬ Endpoints twoSlots oneSlot merge := by
  intro ok
  have h := ok.upper (0 : Fin 1) 0
  exact (by decide : ¬ 2 ≤ 1) h

def checkSub : E Unit := do
  let a := sigma lin lin (.univ 0) (.univ 0)
  let t := pack a (.var 0) (.var 1)
  Request.check ⟨twoSlots,a⟩ {} t
  let q := Request.mk oneSlot (run aliasSub a)
  let copied := run aliasSub t
  same (← infer {} 512 true oneSlot copied).ty q.expected
  reject (q.check {} copied) "binder usage"
  let swap : Sub := fun i => if i == 0 then .var 1 else .var 0
  Request.check ⟨twoSlots,run swap a⟩ {} (run swap t)
  -- Substitution beneath an open eliminator, including a recursive child.
  let d ← table
  let motive := lam .many .index N N
  let term ← derive d [⟨lin,N⟩] "N" .recurse motive (s (.var 0)) [z,s (.var 0)]
  Request.check ⟨[⟨lin,N⟩],N⟩ d term
  let some next := step term | throw "missing open iota"
  let r := plug [s z]
  unless step (run r term) == some (run r next) do throw "iota substitution"
  let goal := Request.mk [] N
  goal.check d (run r term)
  goal.check d (run r next)
  same (run r next) (s (s z))

#eval checkSub
#guard checkSub.isOk
#print axioms aliasTyped
#print axioms aliasOverBudget
end Yuta.Metatheory.Tests

namespace Yuta.Metatheory.Tests
open Yuta.Term Expr

def sharedSlot : Ctx := [⟨.reuse,.univ 0⟩]

-- The very same matrix is admissible when the target permits reuse.
theorem sharedMerge : Admissible {} aliasSub twoSlots sharedSlot merge := by
  constructor
  · intro i b found
    have eq : b = token := by simpa [twoSlots] using List.mem_of_getElem? found
    subst b
    simp only [token,lift,mapVars,runUniv]
    have h := Yuta.Typing.Derivation.var (conversion := true) (resolve := Yuta.Typing.Listed) (d := Yuta.Typing.Ordered.asSig {}) (g := sharedSlot) (i := 0)
      (b := ⟨.reuse,.univ 0⟩) rfl
    simp only [lift,mapVars] at h
    exact h
  · intro i b found
    have lt := (List.getElem?_eq_some_iff.mp found).choose
    have e := column merge ⟨i,lt⟩
    change Spends {} sharedSlot (aliasSub i) (matrix merge (delta i))
    rw [e]
    exact Spends.var (g := sharedSlot) (i := 0) (b := ⟨.reuse,.univ 0⟩) rfl
  · intro e i mem; simp at mem
  · constructor
    · intro i c; have hi : i = ⟨0,by decide⟩ := by apply Fin.ext; have : i.val < 1 := i.isLt; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ this)
      subst i; exact Nat.zero_le _
    · intro i c
      have hi : i = ⟨0,by decide⟩ := by apply Fin.ext; have : i.val < 1 := i.isLt; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ this)
      subst i
      have high : ∀ a : YutaUsage.Q, YutaUsage.rank a ≤ 2 := by intro a; cases a <;> decide
      match c with | 0 | 1 => exact high _

#print axioms sharedMerge
end Yuta.Metatheory.Tests

namespace Yuta.Metatheory.Tests
open Yuta.Term Yuta.Term.Tests Expr

-- Two independent reductions, first below a binder, then at the root.
theorem belowBinder {d q x} (ok : Request.check q d
    (.app (.lam .once lin N (.app (.lam .once lin N (.var 0)) (.var 0))) x) = .ok ()) :
    Yuta.Typing.Types (asSig d) q.ctx x q.expected := by
  apply checkedMulti ok
  have inner : Par (.app (.lam .once lin N (.var 0)) (.var 0)) (.var 0) :=
    headPar (by rw [step,← runPlug,runVar]; rfl)
  refine .cons (.app (.lam (.same _) inner) (.same _)) ?_
  have eq : Yuta.Term.subst [x] (.var 0) = x := by
    rw [← runPlug,runVar]; rfl
  have last : Par (.app (.lam .once lin N (.var 0)) x) (Yuta.Term.subst [x] (.var 0)) :=
    .beta (.same _) (.same _)
  rw [eq] at last
  exact .cons last .refl

def nestedDefinitions : E Unit := do
  let d ← declareData {} "N" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let d ← d.extend ⟨"base",⟨.reuse,N⟩,.definition z⟩
  let d ← d.extend ⟨"next",⟨lin,N⟩,.definition (s (.global "base"))⟩
  let f := lam .once .index N (app (lam .once lin N (.var 0)) (.global "next"))
  let t := app f z
  let q := Request.mk [] N
  q.check d t
  unless expanded d f == lam .once .index N (app (lam .once lin N (.var 0)) (s z))
    do throw "declaration prefix or binder expansion"
  let a ← evaluate d q t 12
  let b ← evaluate d q t 32
  unless a.term == s z && b.term == a.term do throw "replay disagreement"
  let v ← Yuta.Observation.observe d N t 12
  unless (← Observation.early d 32 12 (expanded d t)) == v do throw "projection disagreement"
  let bad : Env := {d with globals := [⟨"bad",⟨lin,N⟩,.definition (.var 0)⟩]}
  if (bad.audit true).isOk then throw "accepted free variable in definition"

#eval nestedDefinitions
#guard nestedDefinitions.isOk
#print axioms belowBinder
end Yuta.Metatheory.Tests

namespace Yuta.Metatheory.Tests
open Yuta.Term Expr Termination

def certifiedPrograms : E Unit := do
  let key := "Binary"
  let a := fam key []
  let leaf := intro key 0 []
  let node := fun x y => intro key 1 [x,y]
  let d ← declare {} key ⟨[],[⟨[],[]⟩,⟨[.child lin [],.child lin []],[]⟩]⟩
  let tree := node leaf (node leaf leaf)
  let fold := elim key Example.routes (lam .many .index a a) (Example.branches key) tree
  let q := Request.mk [] a
  q.check d fold
  unless certifies 8 fold do throw "missing fold certificate"
  if certifies 1 fold then throw "insufficient traversal depth"
  if certifies 8 (elim key [[],[true]] (lam .many .index a a) (Example.branches key) tree)
    then throw "bad recursion mask"
  let .error reason := Dynamic.compile d a fold 32 | throw "unexpected dynamic fold"
  unless reason == Dynamic.unsupported do throw "wrong fallback reason"
  let .error "compilation budget" := Dynamic.hybrid d a fold 0 64
    | throw "budget must not select fallback"
  let ref ← Yuta.Observation.observe d a fold 64
  unless (← Dynamic.hybrid d a fold 32 64) == ref do throw "specialized fold"
  let value := app (lam .once lin a (node (.var 0) leaf)) tree
  unless certifies 8 value do throw "missing direct certificate"
  let .error "compilation budget" := Dynamic.hybrid d a value 1 64
    | throw "nested generation budget masked"
  let .error bad := Dynamic.compile d a (.var 0) 16 | throw "open source accepted"
  let .error same := Dynamic.hybrid d a (.var 0) 16 64 | throw "open source ran"
  unless bad == same && bad != Dynamic.unsupported do throw "source error changed"
  let b ← Dynamic.compile d a value 16
  unless (← Dynamic.execute b 32) == (← Yuta.Observation.observe d a value 64) do throw "dynamic call"
  let .error _ := YutaRun.eval 0 [] b.code | throw "zero VM budget succeeded"
  discard <| YutaRun.eval b.depth [] b.code

#eval certifiedPrograms
#guard certifiedPrograms.isOk
end Yuta.Metatheory.Tests

namespace Yuta.Metatheory.Machine
open Yuta.Term Yuta.Observation
open YutaRun (Code Value eval)

private def regression : E Unit := do
  let base := Expr.fam "色" []
  let zero := Expr.intro "色" 0 []
  let succ := fun x => Expr.intro "色" 1 [x]
  let d ← declare {} "色" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let d ← d.extend ⟨"v",⟨lin,base⟩,.definition (succ zero)⟩
  let ty := Expr.sigma .index lin base base
  let f := Expr.lam .once lin base (.var 0)
  let t := Expr.pack ty (.app f zero) (.app f (.global "v"))
  let ref ← Yuta.Observation.observe d ty t 32
  let p ← compile d ty t 32
  unless p == Data.pair [.node "色" 1 [.node "色" 0 []]] do throw "retained erased argument"
  unless (← execute d ty t 32) == ref do throw "VM observation"
  let .error msg := run p 32 (p.depth-1) | throw "VM bound"
  unless msg == "execution budget exhausted" do throw msg
  let bad := Expr.pack ty (.var 0) (.global "v")
  if (compile d ty bad 32).isOk then throw "unchecked erased slot"
  let big := Data.node "名😀" 100000 []
  unless (← run big 1 big.depth) == .node "名😀" 100000 [] do throw "truncated metadata"

#eval regression
#guard regression.isOk
end Yuta.Metatheory.Machine

namespace Yuta.Metatheory.Dynamic
open Yuta.Term Yuta.Observation
open YutaRun (Code Value eval)
open Machine (Data read unspine unnumber name)

private def regression : E Unit := do
  let a := Expr.fam "N" []
  let z := Expr.intro "N" 0 []
  let d ← declare {} "N" ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
  let p := Expr.pack (.sigma .index lin a a) z (.var 0)
  let e := Expr.split p a (.intro "N" 1 [.var 0])
  let t := Expr.app (.lam .once .index a (.app (.lam .once lin a e) z)) z
  let v ← Yuta.Observation.observe d a t 32
  let b ← compile d a t 16
  let .app (.lam false (.app (.lam true (.split (.pair .absent (.slot 0)) _)) _)) .absent := b.code
    | throw "missing VM binders"
  let w ← eval b.depth [] b.code
  unless Machine.read 32 w == some v do throw "dynamic mismatch"
  let .error "compilation budget" := hybrid d a t 0 32 | throw "compiler budget masked"
  unless (← hybrid d a t 16 32) == v do throw "dynamic mismatch"
  let s := Expr.intro "N" 1 [z]
  let ty := Expr.sigma lin lin a a
  let pair := Expr.pack (.sigma lin .index a a) s z
  let splitBody := Expr.pack ty (.var 2) (.var 1)
  let outer := Expr.app (.lam .once lin a (.split pair ty splitBody)) z
  let out ← compile d ty outer 16
  let .app (.lam true (.split (.pair _ .absent) _)) _ := out.code
    | throw "missing split"
  let ref ← Yuta.Observation.observe d ty outer 32
  unless (← execute out 32) == ref do throw "captured slot mismatch"
  if (gen d 10 [false] (.var 0)).isOk then throw "dead slot accepted"

#eval regression
#guard regression.isOk
end Yuta.Metatheory.Dynamic

namespace Yuta.Metatheory.Observation
open Yuta.Term

-- Full evaluation can run out of fuel even when projection is immediate.
private def hiddenExample : E Unit := do
  let a := Expr.univ 1
  let ty := Expr.sigma .index .index a a
  let f := Expr.lam .once lin a (.var 0)
  let t := Expr.pack ty (.app f (.app f (.univ 0))) (.univ 0)
  Request.check ⟨[],ty⟩ {} t
  let .error msg := computeAt 3 t | throw "expected full normalization to exhaust fuel"
  unless msg == conversionExhausted do throw msg
  unless (← early {} 3 3 t) == .pair [] do throw "unexpected live data"
  unless (← Yuta.Observation.observe {} ty t 8) == .pair [] do throw "different observation"

#eval hiddenExample
#guard hiddenExample.isOk
end Yuta.Metatheory.Observation

namespace Yuta.Metatheory.Usage
open Yuta.Term

-- A reusable parameter may be ignored. Demanding equality for a many
-- component would reject this well-typed computational step.
private def strict : E Unit := do
  let a := Expr.univ 1
  let q := Request.mk [⟨.reuse,a⟩] a
  let t := Expr.app (.lam .once (.reuse) a (.univ 0)) (.var 0)
  q.check {} t
  let some r := step t | throw "missing beta step"
  q.check {} r
  let before ← q.measure {} t true
  let after ← q.measure {} r true
  unless (before 0).get 0 == .many && (after 0).get 0 == 0 do throw "unexpected grade"
#eval strict
#guard strict.isOk
end Yuta.Metatheory.Usage

namespace Yuta.Metatheory.Termination.Negative
open Yuta.Term Expr

#guard (infer bad 20 true [] loop).toOption.map Info.ty == some D
#guard step loop == some mid
#guard step mid == some last
#guard step last == some loop
end Yuta.Metatheory.Termination.Negative
