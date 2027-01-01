import Yuta.Ownership_ExecutionGenerate
namespace Generate.Tests
open Yuta.Term Yuta.Memory
open YutaUsage (Grant)

def d : Surface.Kernel := default
def U := Expr.univ 0
def A := Expr.univ 1
def pairTy (b : Grant) := Expr.sigma b linear A A
def pairV (b : Grant) := Expr.pack (pairTy b) U U
def modes := [Grant.index,.copied,.erased,.ghostReuse,linear,reuse]

-- The logical index of the second component stays 0. Physical arity varies.
def pairOK (b : Grant) : Bool :=
  match generate d (pairV b) (pairTy b) with
  | some r =>
    match run 10 (init r.lower.program) with
    | .done [some box] (.ptr 0) =>
      box.kind == .pair && box.fields == (if b.live then [⟨b,.unit⟩] else []) ++ [⟨linear,.unit⟩]
    | _ => false
  | _ => false

#guard modes.all pairOK
#guard match generate d (.split (pairV .index) A (.var 0)) A with
  | some r => match run 20 (init r.lower.program) with
    | .done [none] .unit => true
    | _ => false
  | _ => false

def higher (m : Grant) : Option Tree :=
  let f := Expr.pi .once m A A
  generate d (.lam .once linear f (.app (.var 0) U)) (.pi .once linear f A)
#guard match higher linear, higher .index with
  | some (.fn _ _ _ _ (.call (.var 0) (.cons .imm .nil))),
    some (.fn _ _ _ _ (.call (.var 0) .nil)) => true
  | _,_ => false

-- Type-dependent second field, with the first field erased.
def dep := Expr.sigma .index linear (.univ 2) (.var 0)
#guard match generate d (.pack dep A U) dep with
  | some (.pair .index _ (.cons .imm .nil)) => true
  | _ => false

def bitD := d.push (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
def bit : Expr := .fam "Bit" []
def flipBit : Expr := .elim "Bit" [[],[]] (.lam .many .index bit bit)
  [.intro "Bit" 1 [],.intro "Bit" 0 []] (.intro "Bit" 0 [])

-- Compare the real Surface view with the final node of the generated program.
def agrees (dk : Option Surface.Kernel) (t a : Expr) (tag : Nat) : Bool := Id.run do
  let some k := dk | return false
  let some r := generate k t a | return false
  let .ok v := k.load t | return false
  let .ok (.node name j []) := Surface.Machine.view k.families v | return false
  let .done h (.ptr i) := run 4096 (init r.lower.program) | return false
  let some (some box) := h[i]? | return false
  return j == tag && box.kind == .node name j && box.fields.isEmpty &&
    (h.filterMap id).length == 1
#guard agrees bitD flipBit bit 1

def natD := d.push (.data "N" false false ⟨[],[⟨[],[]⟩,⟨[.child linear []],[]⟩]⟩ none)
def nty : Expr := .fam "N" []
def z : Expr := .intro "N" 0 []
def numeral : Nat → Expr
  | 0 => z
  | n+1 => .intro "N" 1 [numeral n]
def foldN (n : Nat) : Expr :=
  .elim "N" [[],[true]] (.lam .many .index nty nty)
    [z,.lam .once .index nty (.lam .once linear nty (.var 0))] (numeral n)
#guard [0,1,2,5,16].all fun n => agrees natD (foldN n) nty 0

#guard (generate d U U).isNone
#guard (generate d (.lam .once linear A U) (.pi .once linear A A)).isNone
#guard match d.push (.const "hole" ⟨linear,A⟩ none) with
  | some k => (generate k U A).isNone
  | _ => false
#guard match d.push (.const "value" ⟨linear,A⟩ (some U)) with
  | some k => match generate k (.global "value") A with
    | some .imm => true
    | _ => false
  | _ => false
-- A captured variable is still visible past a nested binder.
def capture := Expr.lam .once linear A (.lam .once .index A (.var 1))
#guard match generate d capture (.pi .once linear A (.pi .once .index A A)) with
  | some (.fn _ _ _ _ body) => body.reads 0 && !(body.reads 1)
  | _ => false
#guard (generate d (.lam .once linear A (.pack (pairTy linear) (.var 0) (.var 0)))
  (.pi .once linear A (pairTy linear))).isNone
end Generate.Tests
