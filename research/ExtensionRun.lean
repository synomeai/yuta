import Tests.Case

namespace ExtRun
open YutaCore YutaUsage YutaCore.Case YutaRun YutaRun.Case

-- A new binder can elaborate to the existing calculus. No new kernel
-- equality and no substitution traversal specific to the extension.
def let1 (A x : Term n) (b : Term (n+1)) : Term n :=
  .app (.lam .once (.pass .linear) A b) x

theorem letSub (s : YutaCore.Sub n m) (A x : Term n) (b : Term (n+1)) :
    sub s (let1 A x b) = let1 (sub s A) (sub s x) (sub (under s) b) := rfl

theorem letBeta (A x : Term n) (b : Term (n+1)) :
    Path (let1 A x b) (inst b x) := .beta

-- A shared continuation is CODE; its environment is the selected frame.
def enter (fuel : Nat) (env : List Value) (x k : Code) : E Value := do
  let a ← eval (fuel+1) env x
  if let .absent := a then throw "missing runtime argument"
  eval (fuel+1) (a::env) k

theorem enterEq (fuel : Nat) (env : List Value) (x k : Code) :
    eval (fuel+2) env (.app (.lam true k) x) = enter fuel env x k := by
  change (do
    let a ← eval (fuel+1) env x
    match true,a with
    | true,.absent => throw "missing runtime argument"
    | false,.absent | true,_ => eval (fuel+1) (a::env) k
    | false,_ => throw "unexpected runtime argument") = _
  unfold enter
  cases eval (fuel+1) env x with
  | error => rfl
  | ok v => cases v <;> rfl

variable {t : Family.Table} {h : Header t} {M N : Motive h}
  {a : Elim h M} {b : Elim h N}

structure Share (p : Program a) (q : Program b) where
  k : Code
  same : ∀ j, q.code j = .app (.lam true k) (p.code j)

-- Check an untrusted sharing proposal against each emitted row.
def factor (p : Program a) (q : Program b) (k : Code) : Option (Share p q) :=
  if w : ∀ j, q.code j = .app (.lam true k) (p.code j) then some ⟨k,w⟩ else none

theorem shared {p : Program a} {q : Program b} (s : Share p q) (pkt : Packet h) (fuel : Nat) :
    dispatch (fuel+2) q pkt = enter fuel pkt.frame (p.code pkt.slot) s.k := by
  unfold dispatch
  rw [s.same,enterEq]

-- Do not hoist the environment: the same free slot can hold distinct values.
def observe (v : E Value) : Option UInt8 :=
  match v with | .ok (.atom _ b) => some b | _ => none

#guard observe (enter 4 [.atom .left 7] (.slot 0) (.slot 1)) == some 7
#guard observe (enter 4 [.atom .left 9] (.slot 0) (.slot 1)) == some 9

def realRows : E Bool := do
  let ⟨_,hdr⟩ ← Tests.Case.header
  let mot ← (YutaCheck.Case.motive hdr Tests.Case.result).mapError reprStr
  let orig ← (YutaCheck.Case.check 32 Tests.Case.lin mot [Tests.Case.ok,Tests.Case.refuse]).mapError reprStr
  let next ← (YutaCheck.Case.continueWith 32 orig mot [⟨0,4,.var 0⟩,⟨1,5,.var 0⟩]).mapError reprStr
  let alt ← (YutaCheck.Case.continueWith 32 orig mot
    [⟨0,4,.split (.var 0) (Tests.Case.pairA 4) (.pack (Tests.Case.pairA 5) (.var 0) (.var 1))⟩,
     ⟨1,5,.var 0⟩]).mapError reprStr
  let p ← compile orig
  let q ← compile next
  let r ← compile alt
  return (factor p q (.slot 0)).isSome && (factor p q (.slot 1)).isNone &&
    (factor p r (.slot 0)).isNone

#guard realRows.toOption == some true

-- C. Exactly-once use does not determine when a computation runs.
abbrev Action (S A : Type) := S → A × S
def bind (x : Action S A) (f : A → Action S B) : Action S B := fun s =>
  let (a,t) := x s
  f a t

theorem assoc (x : Action S A) (f : A → Action S B) (g : B → Action S C) :
    bind (bind x f) g = bind x (fun a => bind (f a) g) := rfl

def fresh : Action Nat Nat := fun s => (s,s+1)
def saved := bind fresh fun a => bind fresh fun b s => ((a,b),s)
def delayed := bind fresh fun b => bind fresh fun a s => ((a,b),s)
#guard saved 0 == ((0,1),2) && delayed 0 == ((1,0),2)

-- A linear payload can only be routed once. Reusing the value here
-- intentionally models a duplicable observation (a number).
def twice (x : Action S A) := bind x fun a => bind x fun b s => ((a,b),s)
def once (x : Action S A) := bind x fun a s => ((a,a),s)

theorem replay (x : Action S A) :
    twice x = once x ↔ ∀ s, x (x s).2 = x s := by
  constructor
  · intro h s
    exact congrArg (fun t => (t.1.2,t.2)) (congrFun h s)
  · intro h; funext s
    change (((x s).1,(x (x s).2).1),(x (x s).2).2) = _
    rw [h]; rfl

#guard twice fresh 0 != once fresh 0
end ExtRun
