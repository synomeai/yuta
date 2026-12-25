import research.B53.Examples

namespace B53.Capture
open Examples
-- The argument of a lambda occupies slot zero. Branches are ordinary terms.
def reads : Code → Nat → Bool
  | .skip,_ => false
  | .var i,j => i == j
  | .lam b,i => reads b (i+1)
  | .app f x,i | .pair f x,i => reads f i || reads x i
  | .split x b,i => reads x i || reads b (i+2)
  | .node k j xs,i => (List.finRange (YutaRun.Direct.row k.decl j).length).any fun a => reads (xs a) i
  | .fold k _ arms x,i => reads x i ||
    (List.finRange k.decl.shape.rows.length).any fun a => reads (arms a) i

def mask (p : Nat → Bool) : List Value → List Value
  | [] => []
  | x::xs => (if p 0 then x else .skip)::mask (p ∘ Nat.succ) xs

def trim (b : Code) := mask fun i => reads b (i+1)

theorem slot (g : List Value) (p : Nat → Bool) (i : Nat) :
    (mask p g)[i]? = g[i]?.map (fun v => if p i then v else .skip) := by
  induction g generalizing p i with
  | nil => simp [mask]
  | cons x xs ih =>
    cases i with
    | zero => simp [mask]
    | succ i => exact ih (p ∘ Nat.succ) i

theorem visible (g : List Value) (x : Value) (b : Code) (i : Nat) (h : reads b i) :
    (x::trim b g)[i]? = (x::g)[i]? := by
  cases i with
  | zero => rfl
  | succ i => simp [trim,slot,h]

-- A reference retained by a closure need not be consumed on every execution.
theorem hidden (g : List Value) (b : Code) (i : Nat) (v : Value)
    (h : reads b (i+1) = false) (e : g[i]? = some v) :
    (trim b g)[i]? = some .skip := by simp [trim,slot,e,h]

def F : Term n := .pi .once lin N N
def pairClos : Term 0 := .lam .many lin N
  (.pack (.sigma lin lin F F)
    (.lam .once lin N (.app (.app plus (.var 1)) (.var 0)))
    (.lam .once lin N (.var 0)))

def probe (tight : Bool) : E Unit := do
  let save := if tight then trim else fun _ g => g
  let a ← checked [natK.decl] (.app pairClos (num 5))
  let .pair l@(.closure _ g) r@(.closure _ h) ← Eval.run save 256 [] a.code | throw "shape"
  let some x := g[0]? | throw "left"
  unless (← quoteData 32 x) == num 5 do throw "lost"
  let some y := h[0]? | throw "right"
  if tight then
    let .skip := y | throw "retained"
  else unless (← quoteData 32 y) == num 5 do throw "baseline"
  for n in List.range 8 do
    let z ← Eval.run save 256 [] (← checked [natK.decl] (num n)).code
    for (f,w) in [(l,n+5),(r,n)] do
      unless (← quoteData 64 (← Eval.call save 256 f z)) == num w do throw "call"

#guard (probe false).isOk && (probe true).isOk
#guard reads (.lam (.split .skip (.var 4))) 1
#guard !(reads (.lam (.split .skip (.var 2))) 0)
end B53.Capture

namespace B53.Capture
open Examples
-- Same overall free use, different destination. Inspect before the binder
-- discharges the obligation, so neither measurement is vacuously closed.
def destination (left : Bool) : E (YutaUsage.D × Bool × Bool) := do
  let grab : Term 1 := .lam .once lin N (.app (.app plus (.var 1)) (.var 0))
  let ignore : Term 1 := .lam .once lin N (.var 0)
  let t := Term.pack (.sigma lin lin F F)
    (if left then grab else ignore) (if left then ignore else grab)
  let a ← infer [natK.decl] true (empty.push lin N) t
  let .pair (.lam f) (.lam g) := a.code | throw "pair"
  return (a.use 0,reads f 1,reads g 1)

def counterexample : E Unit := do
  let (d,a,b) ← destination true
  let (e,c,f) ← destination false
  unless d.get 0 == 1 && d.get 1 == 1 && e.get 0 == 1 && e.get 1 == 1 && a && !b && !c && f do throw "destination"
#guard counterexample.isOk
end B53.Capture
