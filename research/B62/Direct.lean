import YutaLang.Thread

/- Direct state rule for the homogeneous linear fragment. The input state
   and reply references are explicit to allow independent negative tests.
   Every op has type S ⊸ S ⊗ R. A different S, H, R is allowed per program. -/
namespace B62.Direct
open YutaLang YutaLang.Thread YutaCore YutaUsage

structure Wiring where
  sources : List Nat
  replies : List Nat
  deriving Repr

def canonical (n : Nat) : Wiring := ⟨List.range n, List.range n⟩

-- A command consumes the only live state, advances its version and
-- introduces a fresh linear reply. The result must use every reply once.
def valid (w : Wiring) : Bool :=
  w.sources == List.range w.sources.length &&
  w.replies.mergeSort == List.range w.sources.length

theorem canonicalOK (n : Nat) : valid (canonical n) = true := by
  simp [valid,canonical]
  apply List.mergeSort_of_pairwise
  simpa using (List.pairwise_lt_range (n := n)).imp (fun h => Nat.le_of_lt h)

-- Direct primitive for one step. No inference, substitution or conversion.
-- The untrusted extension has only one possible layout in this fragment.
def instruction : YutaRun.Code :=
  .split (.slot 1) (.split (.app (.slot 2) (.slot 1))
    (.pair (.slot 1) (.pair (.slot 0) (.slot 2))))

def primitive (w : Wiring) : E YutaRun.Code := do
  unless w.sources.length == 1 && valid w do throw "invalid state transition"
  return instruction

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Cross-check the specialized instruction against the production kernel.
theorem sameCode : Frame.compile Frame.term = .ok instruction := by rfl

theorem primitiveSound (w : Wiring) (c : YutaRun.Code)
    (h : primitive w = .ok c) : Frame.compile Frame.term = .ok c := by
  unfold primitive at h
  simp [bind,Except.bind] at h
  split at h <;> simp_all [pure,Except.pure,sameCode]

-- A second, direct interpretation of the checked continuation.
theorem vm (s r h : YutaRun.Value) (hs : s ≠ .absent) (hr : r ≠ .absent)
    (hh : h ≠ .absent) :
    YutaRun.eval 16 [r,s,h] (.pair (.slot 1) (.pair (.slot 0) (.slot 2))) =
      .ok (.pair s (.pair r h)) := by
  cases s <;> cases r <;> cases h <;> first | contradiction | rfl

-- End-to-end semantic reference for arbitrary-length dependent response rows.
-- A response tag determines its own payload. State must stay in S.
variable {S C Tag : Type} {Payload : Tag → Type}
def direct (step : S → C → S × Sigma Payload) (s : S) :
    List C → S × List (Sigma Payload)
  | [] => (s,[])
  | c::cs =>
    let (t,y) := step s c
    let (u,ys) := direct step t cs
    (u,y::ys)

def threaded (step : S → C → S × Sigma Payload) (s : S) (xs : List C)
    (rev : List (Sigma Payload)) : S × List (Sigma Payload) :=
  xs.foldl (fun (t,ys) c => let (u,y) := step t c; (u,y::ys)) (s,rev)

theorem allLengths (step : S → C → S × Sigma Payload) (s : S) (xs : List C)
    (rev : List (Sigma Payload)) :
    threaded step s xs rev =
      ((direct step s xs).1,(direct step s xs).2.reverse ++ rev) := by
  induction xs generalizing s rev with
  | nil => rfl
  | cons c cs ih =>
    simpa [direct,threaded] using ih (step s c).1 ((step s c).2::rev)

end B62.Direct

namespace B62.Direct
open YutaLang YutaLang.Thread

-- Alternative primitive: constructor-indexed slots instead of the VM stack.
-- Both candidates share the boundary checker and atomic operation. This
-- interpreter never evaluates an emitted pair/split or a Thread.Acc.
inductive Entry (k : Rows.Key) where
  | returned (r : Reply k)
  | handled (tag : String)

structure Store (k : Rows.Key) where
  current : V
  entries : List (Entry k)

def execute (d : Driver) (s : V) (xs : List Request) : Rows.Execution (Store d.op.cod) := do
  let mut q := s
  let mut history := []
  for x in xs do
    let (u,r) ← step d q x
    q := u
    match d.rules.find? (·.trigger == r.name) with
    | none => history := Entry.returned r :: history
    | some z =>
      history := Entry.handled r.name :: history
      for c in ← follow z r do
        let (v,t) ← step d q c
        q := v
        history := Entry.returned t :: history
  return ⟨q,history⟩

def invokeDirect (d : Driver) (arg : String) (budget := 65536) : E String := do
  let (s,xs) ← input d arg
  let (a,_) ← execute d s xs budget
  let mut out := []
  for e in a.entries do
    match e with
    | .handled tag => out := s!"Handled({tag})" :: out
    | .returned r =>
      let ts ← tailFields d.op.cod (← tagOf d.op.cod r.name) d.state
      unless ts.length == r.args.length do throw "bad response layout"
      let args ← (ts.zip r.args).mapM fun (k,v) => Rows.display 256 k v
      let suffix := if args.isEmpty then "" else "(" ++ String.intercalate ", " args ++ ")"
      out := (r.name ++ suffix) :: out
  return "Batch(" ++ String.intercalate ", " ((← Rows.display 256 d.state a.current)::out) ++ ")"
end B62.Direct
