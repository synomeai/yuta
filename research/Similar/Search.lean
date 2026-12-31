import Tests.SourceSearch

/- Run with "source" to check generated programs. Otherwise compare all three
   searches on open terms, including deliberately small bounds. -/
open Yuta.Term Yuta.Metatheory.Names Tests.SourceSearch

def tree : Expr := .fam "T" []
def lam (t : Expr) : Expr := .lam .many (.pass .reuse) tree t
def repeatTerm (n : Nat) (f : Expr → Expr) (x : Expr) :=
  (List.range n).foldl (fun x _ => f x) x

def wrap (k : Nat) (x : Expr) : Expr :=
  match k with
  | 0 => lam x
  | 1 => .pack tree x (.var 0)
  | 2 => .intro "T" 1 [x,x]
  | 3 => .app (.var 0) x
  | 4 => .split x tree (.var 0)
  | 5 => .elim "T" [[],[false,false]] tree [.var 0,.var 1] x
  | _ => x

abbrev Probe := Bodies × Expr × Expr

def gen (kind : Nat) : G Probe := do
  let depth ← pick [1,2,3,5,8,12]
  let width ← pick [1,2,2,3]
  let body := lam (.intro "T" 1 (List.replicate width (.var 0)))
  let mut defs := [("f", (0,body)), ("g",(1,body)), ("id",(2,lam (.var 0)))]
  let mut name := "id"
  for i in List.range (depth-1) do
    let rhs := if ← chance 2 then Expr.global name else lam (.app (.global name) (.var 0))
    name := s!"a{i}"
    defs := (name,(i+3,rhs))::defs
  let δ : Bodies := fun k => defs.lookup k
  let x ← pick [Expr.var 0,.global "$x",.intro "T" 0 []]
  let k ← pick [Expr.global "?hole",.var 1]
  let h := Expr.app (.global name) k
  let mut a := x
  let mut b := x
  match kind with
  | 0 =>
    for _ in List.range (← pick [1,4,6,8,9,10,11,14,16]) do
      a := .app (.global "f") a
      b := .app (.global (← pick ["g","g","f"])) b
  | 1 =>
    let n ← pick [1,2,12,36,37,50,100,198,199,200,201,399,400]
    a := repeatTerm n (.app h) x
    b := repeatTerm n (.app k) x
  | 2 =>
    a := .app (.global name) x
    for _ in List.range (← pick [1,2,3,4]) do
      let w ← pick [0,1,2,3]
      a := wrap w a
      b := wrap w b
  | 3 =>
    a := .app (.global name) k
    b := .app (.global "id") k
    for _ in List.range (← pick [2,4,6]) do
      let w ← pick [4,5]
      a := wrap w a
      b := wrap w b
  | _ =>
    a := .app h x
    b := .app k (if ← chance 2 then x else .var 3)
    if ← chance 2 then b := .app (.global "otherHole") x
  if ← chance 2 then return (δ,b,a)
  return (δ,a,b)

def probe (id : String) (p : Probe) (depth steps : Nat) : IO Unit := do
  let (δ,a,b) := p
  let old := similarBy (fun _ _ => true) δ depth a b steps
  let guarded := similarBy (fun x y => blocks x == blocks y) δ depth a b steps
  let (ok,left) := similar δ depth a b steps
  unless (ok,left) == (if guarded.1 then guarded else old) do
    throw (IO.userError s!"unexpected retry result at {id}, depth {depth}, steps {steps}")
  IO.println s!"{id} {depth} {steps} {ok} {left} {old.1} {old.2} {guarded.1} {guarded.2}"

def main (args : List String) : IO Unit := do
  if args == ["source"] then
    for i in List.range 1200 do
      let src := ((if i < 1000 then program else Tests.SourceSearch.parts).run (mkStdGen i)).1
      let r := do
        let all ← Surface.parse "" src
        let b ← Surface.build all
        pure (Surface.Reread.everything all b).isOk
      IO.println s!"{i} {r.toOption}"
    return
  for i in List.range 2000 do
    let (p,g) := (gen (i%5)).run (mkStdGen i)
    for steps in [1000,budget] do probe s!"r{i}" p 400 steps
    let ((d,s),_) := (do
      let d ← pick [0,1,2,3,8,399,400,401]
      let s ← pick [0,1,2,3,9,999,1000,1001,19999,20000,20001]
      pure (d,s) : G (Nat × Nat)).run g
    probe s!"b{i}" p d s
  let dup := lam (.intro "T" 1 [.var 0,.var 0])
  let δ : Bodies := fun k => [("f",(0,dup)),("g",(1,dup))].lookup k
  let side := fun k n => repeatTerm n (.app (.global k)) (.var 0)
  for n in [1,8,9,12,13,24] do
    for s in [1000,budget] do probe s!"dup{n}" (δ,side "f" n,side "g" n) 400 s
  let alias : Bodies := fun k => if k == "id" then some (0,lam (.var 0)) else none
  for n in [198,199,200,201,398,399,400] do
    let arg := fun k => repeatTerm n (.app k) (.var 0)
    for d in [399,400,401] do
      probe s!"alias{n}" (alias,arg (.app (.global "id") (.global "$k")),arg (.global "$k")) d 1000
  -- A group of 99 beta redexes and its enclosing node need exactly 100 ticks.
  for n in [1000,budget] do
    let wide := fun (x : Expr) =>
      let xs := List.replicate 99 x
      Expr.fam "W" (List.replicate (n/100-1) (.fam "W" xs) ++ xs)
    let a := wide (.app (lam (.var 0)) (.var 0))
    let b := wide (.var 0)
    for s in [n-1,n,n+1] do
      probe s!"ticks{n}" (none_,a,b) 400 s
      let (ok,left) := similar none_ 400 a b s
      unless ok == decide (n ≤ s) && left == s-n do
        throw (IO.userError s!"wrong tick count at {s}")
  -- Exercise the fuel boundary on the very pair that loses the 1000-tick search.
  let defs := [("f",dup),("g",dup)]
  let a := side "f" 9
  let b := side "g" 9
  let guarded := (similarBy (fun x y => blocks x == blocks y) δ 400 a b 1000).1
  let combined := (similar δ 400 a b 1000).1
  for fuel in [9,10,11,12,limit] do
    let matchNF := ((computeAt fuel (expand defs a)).toOption.any fun x =>
      (computeAt fuel (expand defs b)).toOption == some x)
    IO.println s!"fallback {fuel} {matchNF} {guarded || matchNF} {combined || matchNF}"
  for n in [1,8,24,399,400] do
    let t := repeatTerm n (.app (lam (.var 0))) (.var 0)
    for fuel in [n,n+1,limit] do
      IO.println s!"compute{n} {fuel} {(computeAt fuel t).toOption == some (.var 0)}"
