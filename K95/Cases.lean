import K95.Environment

namespace Yuta.K95.Cases
open K92 K92.Examples K93 K93.Examples Contract

def single (p : T) (a : T) : Assembly :=
  [(10,shared),(20,{imports := [bPin,ePin],exports := [⟨a,p⟩]})]
def choice : Selection := ⟨[⟨20,0⟩],[]⟩
def unused (m : Mixed.Mode) : Client := {
  imports := [bPin],ports := [⟨m,.u 0⟩],body := bit true,result := B }

def tagged (b : Bool) (x : Val) : Bool :=
  match x with | .tag j [] => j == b.toNat | _ => false

-- Compare finite observable data, never compare closure representations.
def observe (v : Val) : Nat → Option (List Nat)
  | 0 => none
  | n+1 => match v with
    | .empty => some [0]
    | .closure .. => none
    | .tag j xs => do
      let parts ← xs.mapM fun x => observe x n
      return [1,j,xs.length] ++ parts.flatten
termination_by n => n

def compareThree (ps : Assembly) (c : Client) (s : Selection) (n := 160) : Check Bool := do
  let a ← resolveClient ps c s n
  let x ← kernel (run n [] (← emitClosed a n))
  let y ← kernel (run n [] (← emitApplied a n))
  let z ← kernel (evaluate (← emitOpen a n) n)
  let some v := observe x n | return false
  return observe y n == some v && observe z n == some v

-- One reusable import with multiple occurrences; the provider is a
-- computed function. Initialization is repeated by textual substitution.
def iterate (f : T) : Nat → T → T
  | 0,x => x
  | n+1,x => .app f (iterate f n x)
def factory (depth : Nat) : T :=
  iterate (.lam .once .linear (arrow B) (.v 0)) depth neg
def repeatClient (count : Nat) : Client := {
  imports := [bPin], ports := [⟨.reuse,arrow B⟩],
  body := iterate (.v 0) count (bit true), result := B }
def workload (depth count : Nat) :=
  resolveClient (single (factory depth) (arrow B)) (repeatClient count) choice 512

-- A closure that outlives its link frame. Calling after a replacement
-- must still use the implementation with which it was created.
def saved : Client := {
  imports := [bPin],ports := [⟨.reuse,arrow B⟩],
  body := T.lam .many .linear B (.app (.v 1) (.v 0)), result := arrow B}
def call (v : Val) (b : Bool) : Result Val :=
  run 160 [v] (.app (.v 0) (.tag b.toNat []))

-- Three slots force an order-sensitive check; the middle port is erased.
def mixed : Client := {
  imports := [bPin],ports :=
  [⟨.linear,B⟩,⟨.ghostReuse,.u 0⟩,⟨.linear,B⟩],
  body := .pack (.sigma .linear .linear B B) (.v 2) (.v 0),
  result := .sigma .linear .linear B B}
def three : Assembly := [(10,shared),(20,{
  imports := [bPin], exports := [⟨B,bit true⟩,⟨.u 0,B⟩,⟨B,bit false⟩]})]
def slots : Selection := ⟨[⟨20,0⟩,⟨20,1⟩,⟨20,2⟩],[]⟩

-- K9.5d. The representation is chosen once by the shared signature.
-- The two independent packages use different local declaration numbers.
def optionF : Family := ⟨.transparent,optionD⟩
def optionPin : Pin := ⟨⟨50,0⟩,optionF⟩
def optAt (i : Nat) := T.fam i [B] []
def writerOpt : Package := {
  imports := [bPin,optionPin],
  exports := [⟨.pi .many .linear B (optAt 1),
    .lam .many .linear B (.mk 1 1 [B] [.v 0])⟩]}
def readerOpt : Package := {
  imports := [bPin,ePin,optionPin],
  exports := [⟨.pi .many .linear opt B,project⟩]}
def sharedOpt : Assembly := [(10,shared),(50,{families := [optionF]}),
  (51,writerOpt),(52,readerOpt)]
def optUser : Client := {client with
  imports := [bPin,ePin,optionPin],
  ports := [⟨.reuse,.pi .many .linear B opt⟩,⟨.reuse,.pi .many .linear opt B⟩]}
def linkedOpt : Selection := ⟨[⟨51,0⟩,⟨52,0⟩],proofs⟩
def foreignOpt : Assembly := sharedOpt ++ [(53,{families := [optionF]}),
  (54,{readerOpt with imports := [bPin,ePin,⟨⟨53,0⟩,optionF⟩]})]

-- K9.5e. A reusable extra operation can be forgotten. A linear one
-- requires an explicit disposition before exposing the old interface.
def v2 (m : Mixed.Mode) := T.sigma .linear m spec (arrow B)
def forgetExtra (m : Mixed.Mode) := T.lam .once .linear (v2 m)
  (.split (.v 0) spec (.v 1))
def upgradeBundle (t : T) := T.app (forgetExtra .reuse) (.pack (v2 .reuse) t neg)
end Yuta.K95.Cases
