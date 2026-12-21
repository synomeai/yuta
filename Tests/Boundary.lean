import K11.H.Boundary

namespace Yuta.K11.H.Boundary.Tests

-- Host protocol. Unknown operations have no successful reply.
abbrev Reply : Nat → Type
  | 1 => Bool
  | 2 => Nat
  | 3 => Unit
  | _ => Empty

inductive Wire
  | flag (b : Bool)
  | count (n : Nat)
  | ack
  | fail

def parse (t : Ticket) : (c : Nat) → Wire → Option (Message Reply)
  | 1,.flag b => some ⟨t,1,some b⟩
  | 2,.count n => some ⟨t,2,some n⟩
  | 3,.ack => some ⟨t,3,some ()⟩
  | c,.fail => some ⟨t,c,none⟩
  | _,_ => none

def ticket : Ticket := ⟨12,0⟩
def second := next ticket
def token := 47
def selectYes : Message Reply := ⟨ticket,1,some true⟩
def selectNo : Message Reply := ⟨ticket,1,some false⟩
def count : Message Reply := ⟨second,2,some (71 : Nat)⟩
def ack : Message Reply := ⟨second,3,some ()⟩
def fail : Message Reply := ⟨second,2,none⟩

-- Native dependent task, retaining all bits of the Nat response.
def read : Task Reply Nat :=
  .ask 1 fun b => if (b : Bool) then .ask 2 fun n => .done n else .ask 3 fun _ => .done 0

def outcome (ms : List (Message Reply)) :=
  (deliver (advance ticket token read) ms).2

#guard (parse ticket 1 (.count 1)).isNone
#guard (parse second 2 (.flag true)).isNone
#guard (parse second 3 (.count 0)).isNone
#guard (parse second 2 (.count 71)).isSome
#guard outcome [selectYes,count] == [(some 71,token)]
#guard outcome [selectNo,ack] == [(some 0,token)]
#guard outcome [selectYes,ack] == []
#guard outcome [selectYes,ack,count] == [(some 71,token)]
#guard outcome [selectYes,selectNo,fail,count,fail] == [(none,token)]
#guard outcome [selectYes,count,fail] == [(some 71,token)]
#guard outcome [⟨⟨13,0⟩,1,some true⟩,count] == []
#guard outcome [count,selectYes] == []
#guard outcome [⟨ticket,1,none⟩,selectYes,count] == [(none,token)]
#guard held (deliver (advance ticket token read) [selectYes,ack]).1 == [token]

-- Same command twice: checking just the operation cannot prevent replay.
def twice : Task Reply Nat := .ask 2 fun x => .ask 2 fun y => .done (Nat.add x y)
def first : Message Reply := ⟨ticket,2,some (9 : Nat)⟩
#guard (deliver (advance ticket token twice) [first,first]).2 == []
#guard (deliver (advance ticket token twice) [first,first,count]).2 == [(some 80,token)]

-- Re-evaluating the original immutable state forks control.
#guard outcome [selectYes,count] ++ outcome [selectNo,ack] == [(some 71,token),(some 0,token)]

def bit : (c : Nat) → Reply c → Bool
  | 1,b => b
  | 2,n => !(Nat.beq n 0)
  | 3,_ => true
  | _,_ => false

def src := include_str "../Examples/Environment/Dialog.yuta"
def sample : Dialog.Session :=
  match build src with
  | .ok o => Dialog.drive 2 (Dialog.start o)
  | .error _ => .ret .invalid

def actual (ms : List (Message Reply)) :=
  (deliver (advance ticket token (adapt (A := Reply) bit sample)) ms).2

#guard actual [selectYes,count] == [(some (.ok 1),token)]
#guard actual [selectYes,⟨second,2,some (0 : Nat)⟩] == [(some (.ok 0),token)]
#guard actual [selectNo,ack] == [(some (.ok 1),token)]
#guard actual [selectYes,fail,count] == [(none,token)]
#guard actual [selectYes,selectNo,ack,count] == [(some (.ok 1),token)]

end Yuta.K11.H.Boundary.Tests

namespace Yuta.K11.H.Boundary.Tests
-- Keep both binders, the body and usage identical. Only the reply index changes.
def indexed := ((include_str "../Examples/Environment/Request.yuta").replace
  "pi many index X:U0." "pi many index X:U0. pi many index other:C.").replace
  "lam many index X:U0." "lam many index X:U0. lam many index other:C."
#guard (build indexed).toOption.isSome
#guard (build (indexed.replace "r:R(c)" "r:R(other)")).toOption.isNone
end Yuta.K11.H.Boundary.Tests
