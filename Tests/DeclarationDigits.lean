import Tests.DeclarationState

/-! Digits given to another function, checked by names in one column and by the
present kernel, which normalizes both sides. `declaration-digits <by|full> n`. -/
namespace DeclarationDigits
open Decl
open UK2 (Expr E lin apps lift)
open UK2.Expr
open YutaUsage (Mode)

def reuse := Mode.pass .reuse
def Num := fam "Num" []
def Hex := fam "Hex" []
def even (x : Expr) := intro "Num" 1 [x]
def odd (x : Expr) := intro "Num" 2 [x]
def hex (i : Nat) := intro "Hex" i []
def eqn (a b : Expr) := fam "=" [a,b]
def pis (as : List Expr) (t : Expr) := as.foldr (.pi .many reuse) t
def lams (as : List Expr) (t : Expr) := as.foldr (.lam .many reuse) t

/-- The four binary places of `i`, the lowest outermost. -/
def places (i : Nat) (r : Expr) : Expr :=
  (List.range 4).foldr (fun p t => if i.testBit p then odd t else even t) r

def digit : Expr := lams [Hex,Num] (elim "Hex" (List.replicate 16 []) (.lam .many .index Hex Num)
  ((List.range 16).map (places · (var 0))) (var 1))
def choose : Expr := lams [Hex,Num] (elim "Hex" (List.replicate 16 []) (.lam .many .index Hex Num)
  ((List.range 16).map fun i => if i == 0 then var 0 else odd (var 0)) (var 1))
/-- `digit(d_n, digit(…, digit(d_1, Null)))`, with the digits as variables from `k` on. -/
def folded (k n : Nat) : Expr :=
  (List.range n).foldl (fun t i => apps (global "digit") [var (k+n-1-i),t]) (intro "Num" 0 [])

def families : List Item :=
  [.data "Num" true ⟨[],[⟨[],[]⟩,⟨[.child reuse []],[]⟩,⟨[.child reuse []],[]⟩]⟩,
   .data "Hex" true ⟨[],List.replicate 16 ⟨[],[]⟩⟩,
   .data "=" true ⟨[Num,Num],[⟨[.stored (.index Num)],[var 0,var 0]⟩]⟩]

def entries (n : Nat) : List Item :=
  let ds := List.replicate n Hex
  let code := (List.range n).reverse.map var
  [given "digit" reuse (pis [Hex,Num] Num) digit,
   given "choose" reuse (pis [Hex,Num] Num) choose,
   -- What the example in `.yuta` does.
   given "code" reuse (pis ds Num) (lams ds (folded 0 n)),
   given "pick" reuse (pis (ds ++ [Hex]) Num) (lams (ds ++ [Hex]) (apps (global "choose") [var 0,folded 1 n])),
   -- The same digits on both sides, folded and unfolded once.
   given "law" reuse (pis ds (eqn (apps (global "code") code) (folded 0 n)))
     (lams ds (intro "=" 0 [folded 0 n])),
   -- An argument that differs only below names.
   given "inner" reuse (pis (Hex::ds) (eqn (apps (global "choose") [var n,apps (global "code") code]) (apps (global "choose") [var n,folded 0 n])))
     (lams (Hex::ds) (intro "=" 0 [apps (global "choose") [var n,folded 0 n]])),
   -- Closed digits compute to a number.
   given "number" reuse (eqn (apps (global "code") ((List.range n).map hex)) ((List.range n).foldl (fun t i => places i t) (intro "Num" 0 [])))
     (intro "=" 0 [apps (global "code") ((List.range n).map hex)])]

def timed (name : String) (x : Unit → E α) : IO (Option α) := do
  let t ← IO.monoMsNow
  let r ← IO.lazyPure x
  let u ← IO.monoMsNow
  match r with
  | .ok a => IO.println s!"  {name}: {u-t} ms"; return some a
  | .error m => IO.println s!"  {name}: refused, {m.take 200}"; return none

end DeclarationDigits

open DeclarationDigits Decl in
def main (args : List String) : IO UInt32 := do
  let [mode,n] := args | return 2
  let n := n.toNat!
  if mode == "by" then
    let mut s : State := {}
    for x in families do
      let some s' ← timed "data" fun _ => s.add x true | return 1
      s := s'
    for x in entries n do
      let .const a _ := x | return 1
      let some s' ← timed a.name fun _ => s.add x true | return 1
      s := s'
  else
    let mut e : UK2.Env := {}
    let mut s : List Item := []
    for x in families do
      let .data k b f := x | return 1
      let .ok e' := if b then UK2.declareData e k f else UK2.declare e k f | return 1
      e := e'
    for x in entries n do
      let .const a _ := x | return 1
      let θ := full (env s).globals
      let some e' ← timed a.name fun _ => e.extend {a with binding := θ.binder a.binding, source := match body a with | some t => .definition (θ.act t) | none => .external} | return 1
      e := e'; s := x::s
  return 0
