import research.UK2.Request
/-! Recursion that may use the result at every smaller part, written with the
kernel's direct recursion alone. The results are kept in `below`, a type that a
match computes. While the part is a variable that match waits, and a waiting
type may not be copied; but a function that may be called many times always may,
so the results are passed as `held`. The recursive branch has its part only as
an index, so the value is given again, with a proof that it is the same. -/
namespace DeepRecursion
open UK2 UK2.Expr
open YutaUsage (Mode Calls)

/-- Terms under `n` binders; a variable remembers its level. -/
abbrev H := Nat → Expr
def reuse := Mode.pass .reuse
def vr (l : Nat) : H := fun n => .var (n-1-l)
def lam' (k : Calls) (b : Mode) (a : H) (e : H → H) : H := fun n => .lam k b (a n) (e (vr n) (n+1))
def pi' (k : Calls) (b : Mode) (a : H) (e : H → H) : H := fun n => .pi k b (a n) (e (vr n) (n+1))
def ap (f : H) (xs : List H) : H := fun n => apps (f n) (xs.map (· n))
def fam' (k : String) (xs : List H := []) : H := fun n => .fam k (xs.map (· n))
def con (k : String) (j : Nat) (xs : List H := []) : H := fun n => .intro k j (xs.map (· n))
def cases (k : String) (p : List (List Bool)) (m : H) (bs : List H) (x : H) : H := fun n =>
  .elim k p (m n) (bs.map (· n)) (x n)
def type : H := fun _ => .univ 0

def N := fam' "N"
def U := fam' "U"
def B := fam' "B"
def Z := con "N" 0
def S (x : H) := con "N" 1 [x]
def eq (a b : H) := fam' "=N" [a,b]
def env : E Env := do
  let d ← declareData {} "N" ⟨[],[⟨[],[]⟩,⟨[.child reuse []],[]⟩]⟩
  let d ← declareData d "U" ⟨[],[⟨[],[]⟩]⟩
  let d ← declareData d "B" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
  let d ← declare d "R" ⟨[],[⟨[.stored ⟨lin,.fam "N" []⟩],[]⟩]⟩
  declareData d "=N" ⟨[.fam "N" [],.fam "N" []],[⟨[.stored (.index (.fam "N" []))],[.var 0,.var 0]⟩]⟩

/-- Both of two types, as one function from their number. It may be copied. -/
def both (a b : H) : H := pi' .many reuse B fun c => cases "B" [[],[]] (lam' .many .index B fun _ => type) [a,b] c
def nat (m : H → H) (z : H) (s : H → H) (x : H) : H :=
  cases "N" [[],[false]] (lam' .many .index N m) [z,lam' .once reuse N s] x

/-- `P k` for every `k` smaller than `x`. -/
def below (P : H → H) (x : H) : H := cases "N" [[],[true]] (lam' .many .index N fun _ => type)
  [U,lam' .once .index N fun k => lam' .once reuse type fun ih => both (P k) ih] x
def held (P : H → H) (x : H) : H := pi' .many reuse U fun _ => below P x

/-- `e : S(a) == S(b)` gives `a == b`. -/
def inj (e : H) : H :=
  let pred := nat (fun _ => N) Z id
  cases "=N" [[false]] (lam' .many .index N fun a => lam' .many .index N fun b => lam' .many .index (eq a b) fun _ => eq (pred a) (pred b))
    [lam' .once .index N fun i => con "=N" 0 [pred i]] e
/-- `e : Z == S(b)` gives anything. -/
def absurd (t e : H) : H :=
  let look := cases "N" [[],[false]] (lam' .many .index N fun _ => type) [pi' .once lin t fun _ => t,lam' .once reuse N fun _ => t]
  ap (cases "=N" [[false]] (lam' .many .index N fun a => lam' .many .index N fun b => lam' .many .index (eq a b) fun _ =>
      pi' .once lin (look a) fun _ => look b)
    [lam' .once .index N fun i => lam' .once lin (look i) id] e) [lam' .once lin t id]
/-- `e : a == b` moves `t b` to `t a`. -/
def move (t : H → H) (e x : H) : H :=
  ap (cases "=N" [[false]] (lam' .many .index N fun a => lam' .many .index N fun b => lam' .many .index (eq a b) fun _ =>
      pi' .once reuse (t b) fun _ => t a)
    [lam' .once .index N fun i => lam' .once reuse (t i) id] e) [x]

/-- Recursion where `step y h` may use the result at every part of `y`. -/
def all (P : H → H) (step : H → H → H) (x : H) : H :=
  let goal := fun x => pi' .many reuse N fun y => pi' .many reuse (eq y x) fun _ => held P x
  cases "N" [[],[true]] (lam' .many .index N goal)
    [lam' .many reuse N fun y => lam' .many reuse (eq y Z) fun _ => lam' .many reuse U id,
     lam' .once .index N fun k => lam' .once reuse (goal k) fun ih => lam' .many reuse N fun y => lam' .many reuse (eq y (S k)) fun e =>
      ap (nat (fun z => pi' .once reuse (eq z (S k)) fun _ => held P (S k))
        (lam' .once reuse (eq Z (S k)) fun e => absurd (held P (S k)) e)
        (fun k' => lam' .once reuse (eq (S k') (S k)) fun e =>
          let h := ap ih [k',inj e]
          lam' .many reuse U fun u => lam' .many reuse B fun c =>
            cases "B" [[],[]] (lam' .many .index B fun c => cases "B" [[],[]] (lam' .many .index B fun _ => type) [P k,below P k] c)
              [ap (cases "=N" [[false]] (lam' .many .index N fun a => lam' .many .index N fun b => lam' .many .index (eq a b) fun _ =>
                  pi' .once reuse (P a) fun _ => P b) [lam' .once .index N fun i => lam' .once reuse (P i) id] (inj e))
                [step k' (move (held P) (inj e) h)],
               ap h [u]] c) y) [e]] x
def rec_ (P : H → H) (step : H → H → H) (x : H) : H := step x (ap (all P step x) [x,con "=N" 0 [x]])

def one (h : H) : H := ap h [con "U" 0]
def here (h : H) : H := ap h [con "B" 0]
def deeper (h : H) : H := ap h [con "B" 1]
def Nat' : H → H := fun _ => N

/-- `half(S(S(k))) = S(half(k))`. -/
def half := rec_ Nat' fun y h =>
  ap (nat (fun x => pi' .once reuse (held Nat' x) fun _ => N) (lam' .once reuse (held Nat' Z) fun _ => Z)
    (fun k => lam' .once reuse (held Nat' (S k)) fun h =>
      ap (nat (fun x => pi' .once reuse (held Nat' (S x)) fun _ => N) (lam' .once reuse (held Nat' (S Z)) fun _ => Z)
        (fun j => lam' .once reuse (held Nat' (S (S j))) fun h => S (here (deeper (one h)))) k) [h]) y) [h]

def num : Nat → H | 0 => Z | n+1 => S (num n)
def fn (f : H → H) : Expr := lam' .many reuse N f 0
def ask (t a : Expr) (g : Ctx := []) : E Unit := do Request.check ⟨g,a⟩ (← env) t
def arrow : Expr := .pi .many reuse (.fam "N" []) (.fam "N" [])
#guard (ask (fn half) arrow).isOk
#guard (List.range 8).all fun n => (compute (half (num n) 0)).toOption == some (num (n/2) 0)
-- The equation of the source holds by computation, at an open `k`.
#guard (do return (← compute (half (S (S (vr 0))) 1)) == (← compute (S (half (vr 0)) 1)) : E Bool).toOption == some true

def add (a b : H) : H := cases "N" [[],[true]] (lam' .many .index N fun _ => N) [b,lam' .once .index N fun _ => lam' .once reuse N S] a
/-- A match on the two outer constructors of `y`, where `h` follows. -/
def two (P : H → H) (y h : H) (z o : H) (s : H → H → H) : H :=
  ap (nat (fun x => pi' .once reuse (held P x) fun _ => P x) (lam' .once reuse (held P Z) fun _ => z)
    (fun k => lam' .once reuse (held P (S k)) fun h =>
      ap (nat (fun x => pi' .once reuse (held P (S x)) fun _ => P (S x)) (lam' .once reuse (held P (S Z)) fun _ => o)
        (fun j => lam' .once reuse (held P (S (S j))) (s j)) k) [h]) y) [h]
/-- Two recursive calls, at different depths. -/
def fib := rec_ Nat' fun y h => two Nat' y h Z (S Z) fun _ h => add (here (one h)) (here (deeper (one h)))
#guard (ask (fn fib) arrow).isOk
#guard (List.range 9).all (fun n => (compute (fib (num n) 0)).toOption == some (num ([0,1,1,2,3,5,8,13,21][n]!) 0))
#guard (do return (← compute (fib (S (S (vr 0))) 1)) == (← compute (add (fib (S (vr 0))) (fib (vr 0)) 1)) : E Bool).toOption == some true
/-- Two arguments that go down together, two steps at a time. -/
def Fun : H → H := fun _ => pi' .many reuse N fun _ => N
def minus := rec_ Fun fun y h => two Fun y h (lam' .many reuse N fun _ => Z) (lam' .many reuse N fun _ => S Z) fun j h =>
  lam' .many reuse N fun b => nat (fun _ => N) (S (S j)) (fun b => nat (fun _ => N) (S j) (fun b => ap (here (deeper (one h))) [b]) b) b
#guard (ask (lam' .many reuse N minus 0) (.pi .many reuse (.fam "N" []) (.pi .many reuse (.fam "N" []) (.fam "N" [])))).isOk
#guard (do return (← compute (ap (minus (num 7)) [num 3] 0)) == num 4 0 : E Bool).toOption == some true
/-- A result that depends on the argument, and one that is a resource. -/
def Same : H → H := fun x => eq (half x) (half x)
#guard (ask (fn (rec_ Same fun y h => two Same y h (con "=N" 0 [Z]) (con "=N" 0 [Z]) fun j _ => con "=N" 0 [half (S (S j))]))
  (pi' .many reuse N (fun x => Same x) 0)).isOk
def Res : H → H := fun _ => pi' .many reuse U fun _ => fam' "R"
#guard (ask (fn (rec_ Res fun y h => two Res y h (lam' .many reuse U fun _ => con "R" 0 [Z]) (lam' .many reuse U fun _ => con "R" 0 [Z]) fun _ h => here (deeper (one h))))
  (pi' .many reuse N Res 0)).isOk
-- Wrong: a call at the whole value has no result.
#guard (match ask (fn (rec_ Nat' fun y h => ap (nat (fun x => pi' .once reuse (held Nat' x) fun _ => N) (lam' .once reuse (held Nat' Z) fun _ => Z)
  (fun k => lam' .once reuse (held Nat' (S k)) fun h => here (deeper (one h))) y) [h])) arrow with | .error m => m == "expected pi" | _ => false)
end DeepRecursion
