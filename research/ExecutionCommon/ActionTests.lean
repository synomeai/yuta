import ActionSurface

namespace Yuta.Admission.Actions.Tests
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine
open YutaUsage (Mode Q)

-- The general action laws recover both channels of a consumed slot,
-- for any issued payload and an arbitrary residual action.
example {d : Fams} {s : Scope} {t : Expr} {α : Type} (q : Issued d s t α)
    {i : Nat} (hit : q.consume = some i) (a : Actions.Action) :
    Action.draw q.cost.den = (Action.one i).add a ↔ a = Action.draw q.remaining := by
  rw [Action.split_iff,Action.denOne,q.residual_iff hit,eq_comm (a := a),Action.draw_eq,eq_comm]

example (s t : Sparse) : (s.add t).action = s.action.add t.action := by
  rw [Sparse.action_eq,Action.denAdd,Sparse.denAdd]
  simp only [Sparse.action,Action.drawDen]

def D : Fams := {sig := {}}
theorem ready : Ready D.sig := Tabled.nil.table.2.ready
def U := Expr.univ 0
def A := Expr.univ 1
def lin := Mode.pass .linear
def loan := Mode.pass .reuse
def modes := [Mode.index,.copied,.pass .erased,.pass .ghostReuse,lin,loan]
def ty := Expr.sigma lin lin A A
def twice := Expr.pack ty (.var 0) (.var 0)
def cmp (t a : Expr) :=
  accepts (D := D) ready Known.empty t a ==
    @decide _ (termR (D := D) ready Known.empty t a)
def ok (t a : Expr) := accepts (D := D) ready Known.empty t a

#guard ok U A
#guard !ok U U
#guard !ok (.var 0) A
#guard ok (.lam .once lin A (.var 0)) (.pi .once lin A A)
#guard !ok (.lam .once lin A U) (.pi .once lin A A)
#guard !ok (.lam .once lin A twice) (.pi .once lin A ty)
#guard ok (.lam .once loan A twice) (.pi .once loan A ty)

def examples (b : Mode) : List (Expr × Expr) :=
  [(.lam .once b A (.var 0),.pi .once b A A),
   (.lam .once b A U,.pi .once b A A),
   (.lam .once b A twice,.pi .once b A ty),
   (.app (.lam .once b A (.var 0)) U,A),
   (.lam .many b A (.var 0),.pi .many b A A),
   (.pack (.sigma b lin A A) U U,.sigma b lin A A),
   (.lam .once b A (.lam .many lin A (.pack ty (.var 1) (.var 0))),
      .pi .once b A (.pi .many lin A ty))]

#guard modes.all fun b => (examples b).all fun (t,a) => cmp t a

def issued (t a : Expr) : Option Code :=
  (check (D := D) ready Known.empty t a).map Issuance.code

#guard (issued (.pack ty U U) ty).any fun c =>
  [false,true].all fun rev => match parallelAt rev 12 [] c with
    | .ok (.pair true true .absent .absent) => true
    | _ => false

#guard (issued (.app (.lam .once loan A twice) U) ty).any fun c =>
  [false,true].all fun rev => match parallelAt rev 12 [] c with
    | .ok (.pair true true .absent .absent) => true
    | _ => false

-- Support alone cannot tell one use from two, even in a one-slot frame.
def single : Scope := {names := [lin]}
def once := Action.one 0
def dup := once.add once
theorem lostMultiplicity :
    (∀ j, used once.den j ↔ used dup.den j) ∧
    Budget single.frame once.den ∧ ¬ Budget single.frame dup.den := by
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [show dup.den = plus once.den once.den from Action.denAdd ..]
    change _ ↔ (once.den j).get 1 + (once.den j).get 1 ≠ 0
    unfold used
    cases (once.den j).get 1 <;> decide
  · intro j b h
    cases j with
    | zero => cases h; decide
    | succ => cases h
  · intro h
    have k : 2 ≤ 1 := (h 0 ⟨lin,U⟩ rfl 1).2
    contradiction

-- Same apparent availability after one or two draws. Keeping only the
-- final availability bit would silently accept the second draw.
theorem lostOverflow :
    left single once 0 = left single dup 0 ∧
    (once.den 0).get 1 ≠ (dup.den 0).get 1 := by decide

-- The same one draw may transfer a name, or consume its outer shell.
theorem transferOrOpen :
    single.consume (.var 0) = none ∧
    single.consume (.app (.var 0) U) = some 0 ∧
    ({names := [loan]} : Scope).consume (.app (.var 0) U) = none ∧
    plus (delta 0) zero = delta 0 := ⟨rfl,rfl,rfl,plusZero _⟩

-- A branch join is not sequential addition.
theorem exclusiveAlternatives :
    (spent [([],delta 0),([],delta 0)] 0).get 1 = .once ∧
    (plus (delta 0) (delta 0) 0).get 1 = .many := ⟨rfl,rfl⟩

-- Even the same runtime count need not satisfy the logical channel.
theorem erasedChannel :
    ((Mode.pass .erased).weight.get 1 = (0 : Count).get 1) ∧
    YutaUsage.Fits (.pass .erased) (Mode.pass .erased).weight ∧
    ¬ YutaUsage.Fits (.pass .erased) 0 := by decide

def base : Surface.Kernel := default
def bitD := base.push (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)
def bit : Expr := .fam "Bit" []
def flipBit : Expr := .elim "Bit" [[],[]] (.lam .many .index bit bit)
  [.intro "Bit" 1 [],.intro "Bit" 0 []] (.intro "Bit" 0 [])
def natD := base.push (.data "N" false false ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩ none)
def nty : Expr := .fam "N" []
def z : Expr := .intro "N" 0 []
def numeral : Nat → Expr
  | 0 => z
  | n+1 => .intro "N" 1 [numeral n]
def foldN (n : Nat) : Expr :=
  .elim "N" [[],[true]] (.lam .many .index nty nty)
    [z,.lam .once .index nty (.lam .once lin nty (.var 0))] (numeral n)

def result (k : Surface.Kernel) (t a : Expr) (tag : Nat) := Id.run do
  let some (c,_) := emit k t a | return false
  return k.accepts t a && [true,false].all fun rev =>
    match parallelAt rev 1024 [] c with
    | .ok (.node _ j []) => j == tag
    | _ => false

#guard bitD.any fun d => result d flipBit bit 1
#guard natD.any fun d => [0,1,2,5,16].all fun n => result d (foldN n) nty 0

#guard (emit base (.split (.pack (.sigma .index lin A A) U U) A (.var 0)) A).isSome
#guard (emit base (.var 0) A).isNone
#guard (base.push (.const "hole" ⟨lin,A⟩ none)).any fun k =>
  (emit k U A).isNone && (emit k (.global "hole") A).isSome

def fnTy := Expr.pi .once lin A A
#guard (base.push (.const "f" ⟨lin,fnTy⟩ none)).any fun k =>
  (emit k (.app (.global "f") U) A).any (fun p => p.2 == some 0) &&
  (emit k (.global "f") fnTy).any (fun p => p.2 == none)

#print axioms lostMultiplicity
#print axioms lostOverflow
#print axioms transferOrOpen
#print axioms exclusiveAlternatives
#print axioms erasedChannel
end Yuta.Admission.Actions.Tests
