import Yuta.Ownership_ExecutionIssuedParallel

namespace Yuta.Admission.IssuedOnly.Tests
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine Yuta.Admission.Fork
open YutaUsage (Grant Q)

def D : Fams := {sig := {}}
theorem ready : Ready D.sig := Tabled.nil.table.2.ready
def U := Expr.univ 0
def A := Expr.univ 1
def lin := Grant.linear
def loan := Grant.reuse
def modes := [Grant.index,.copied,.erased,.ghostReuse,lin,loan]
def ty := Expr.sigma lin lin A A
def twice := Expr.pack ty (.var 0) (.var 0)
def ok (t a : Expr) := (Direct.checked (D := D) ready Known.empty t a).isSome
def cmp (t a : Expr) :=
  let accepted := @decide _ (termR (D := D) ready Known.empty t a)
  ok t a == accepted && (checkedOutput (D := D) ready Known.empty t a).isSome == accepted

#guard ok U A
#guard !ok U U
#guard !ok (.var 0) A
#guard ok (.lam .once lin A (.var 0)) (.pi .once lin A A)
#guard !ok (.lam .once lin A U) (.pi .once lin A A)
#guard !ok (.lam .once lin A twice) (.pi .once lin A ty)
#guard ok (.lam .once loan A twice) (.pi .once loan A ty)

def examples (b : Grant) : List (Expr × Expr) :=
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
  (Direct.checked (D := D) ready Known.empty t a).map code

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
def once := delta 0
def dup := plus once once
theorem lostMultiplicity :
    (∀ j, used once j ↔ used dup j) ∧
    Budget single.frame once ∧ ¬ Budget single.frame dup := by
  refine ⟨?_,?_,?_⟩
  · intro j
    change _ ↔ (once j).get 1 + (once j).get 1 ≠ 0
    unfold used
    cases (once j).get 1 <;> decide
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
    (once 0).get 1 ≠ (dup 0).get 1 := by decide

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
    ((Grant.erased).weight.get 1 = (0 : Count).get 1) ∧
    YutaUsage.Fits (.erased) (Grant.erased).weight ∧
    ¬ YutaUsage.Fits (.erased) 0 := by decide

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

-- An actual checked transfer and an actual elimination can have the same
-- entire usage function but different consume instructions.
theorem sameBillDifferentInstruction (k : Fams) (s : Scope)
    (slot : s.names[0]? = some lin)
    (f : Issued k s (.var 0)) (call : Issued k s (.app (.var 0) U)) :
    f.cost.den = call.cost.den ∧ f.consume = none ∧ call.consume = some 0 := by
  have a : Admit k s true (.var 0) f.cost.den := f.admit
  have b : Admit k s true (.app (.var 0) U) call.cost.den := call.admit
  generalize e : f.cost.den = u at a
  generalize h : call.cost.den = v at b
  refine ⟨?_,rfl,Scope.consume_iff.mpr ⟨rfl,slot⟩⟩
  cases a
  cases b with
  | useApp _ _ l r _ =>
    cases l
    cases r
    funext j
    simp only [Demand.app,plus,times,Yuta.Metatheory.zero,timesNone,plusNone]

-- Witness the premises in a checked module, not just raw syntax.
#guard (base.push (.const "f" ⟨lin,fnTy⟩ none)).any fun k =>
  (k.compileCall (.global "f") fnTy).any fun f =>
    (k.compileCall (.app (.global "f") U) A).any fun c =>
      f.issued.consume == none && c.issued.consume == some 0 &&
      (f.issued.cost.den 0).get 1 == .once && (c.issued.cost.den 0).get 1 == .once

-- No total decoder can recover which child owned a linear ticket from
-- the sum alone. This does not apply when the premises are available.
theorem cannotRecoverLeft :
    ¬ ∃ getLeft : Uses → Bool, ∀ x y, Budget single.frame (plus x y) →
      (getLeft (plus x y) = true ↔ used x 0) := by
  rintro ⟨get,h⟩
  have ok : Budget single.frame (plus once zero) := by rw [plusZero]; exact lostMultiplicity.2.1
  have a := (h once zero ok).mpr (by unfold used; decide)
  have b := h zero once (by rw [plusComm]; exact ok)
  rw [plusComm] at b
  exact (b.mp a) rfl

#print axioms sameBillDifferentInstruction
#print axioms cannotRecoverLeft
#print axioms lostMultiplicity
#print axioms lostOverflow
#print axioms transferOrOpen
#print axioms exclusiveAlternatives
#print axioms erasedChannel
end Yuta.Admission.IssuedOnly.Tests
