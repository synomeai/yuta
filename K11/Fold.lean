import K11.Environment
import K92

namespace Yuta.K11.Fold
open K10 K10.Z

-- The K9.2 machine is the sole source of constructor data here. Check
-- the result family before decoding: tag zero alone is not a Nat.
def decode : Nat → K92.Val → Option Nat
  | _+1,.tag 0 [] => some 0
  | k+1,.tag 1 [x] => Nat.succ <$> decode k x
  | _,_ => none

def readNat (t : K92.T) : Option Nat := do
  let info ← (K92.check K92.Examples.ds t).toOption
  guard ((← (K92.nf K92.Examples.ds 160 info.ty).toOption) == K92.Examples.N)
  decode 160 (← (K92.execute K92.Examples.ds t).toOption)

-- A finite dependent fold specialized at a checked input. N, z, s and P
-- occur at index positions. Only the step and its linear accumulator run.
def binders (keyword : String) := String.join ([
  "many index N:U0", "many index z:N", "many index s:pi many index i:N. N",
  "many index P:pi many index i:N. U0",
  "once reuse step:pi many index i:N. pi once linear p:P(i). P(s(i))",
  "once linear seed:P(z)"].map fun b => keyword ++ " " ++ b ++ ". ")

def source (depth : Nat) (wrong := false) :=
  let (idx,body) := (List.range depth).foldl (fun (i,x) _ =>
    ("s(" ++ i ++ ")", "step(" ++ (if wrong then "z" else i) ++ "," ++ x ++ ")")) ("z","seed")
  "Impl { fn fold : " ++ binders "pi" ++ "P(" ++ idx ++ ") = " ++ binders "lam" ++ body ++ "; }"

def project (t : K92.T) : Option K7.Code := do
  let n ← readNat t
  let o ← (Yuta.K11.build (source n)).toOption
  o.codes.head?

def execute (t : K92.T) : Option K7.Value := do
  let f ← project t
  K7.run 256 [.atom 9] (.app (.app f (.lam (.pack (some (.var 0)) none))) (.var 0))

def depth : Nat → K7.Value → Option Nat
  | _,.atom 9 => some 0
  | k+1,.pair (some x) none => Nat.succ <$> depth k x
  | _,_ => none

-- Alternative: keep a fixed open step. The host still supplies the recursor
-- and the representation of its initial value and successor operation.
def adapter := include_str "../Examples/Environment/Advance.yuta"
def witness := K7.Value.closure (.app (.var 1) (.var 0))
  [.closure (.pack (some (.var 0)) none) []]

def prepare (code : K7.Code) : Option K7.Value :=
  match code with
  | .lam (.lam (.app (.var 1) (.var 0))) =>
    K7.run 64 [] (.app code (.lam (.pack (some (.var 0)) none)))
  | _ => none

theorem prepare_exact (c : K7.Code) (v : K7.Value) (h : prepare c = some v) :
    v = witness := by
  unfold prepare at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

def prepared : Option K7.Value := do
  let o ← (Yuta.K11.build adapter).toOption
  let [code] := o.codes | none
  prepare code

def iterateStep (f : K7.Value) : Nat → Option K7.Value
  | 0 => some (.atom 9)
  | n+1 => do
    let prev ← iterateStep f n
    K7.run 64 [f,prev] (.app (.var 0) (.var 1))

def dynamic (t : K92.T) : Option K7.Value := do
  iterateStep (← prepared) (← readNat t)

theorem counted (f : K7.Value)
    (law : ∀ x, K7.run 64 [f,x] (.app (.var 0) (.var 1)) = some (.pair (some x) none))
    (n : Nat) : ((iterateStep f n).bind (depth (n+1))) = some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : iterateStep f n with
    | none => simp [h] at ih
    | some x =>
      rw [h] at ih
      change depth (n+1) x = some n at ih
      simp [iterateStep,h,law,depth,ih]

theorem generatedStep (c : K7.Code) (v : K7.Value) (h : prepare c = some v)
    (n : Nat) : ((iterateStep v n).bind (depth (n+1))) = some n := by
  rw [prepare_exact c v h]
  exact counted witness (fun _ => rfl) n

end Yuta.K11.Fold
