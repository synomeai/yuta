import research.K710

namespace Research.K710.Tests
open K78
def all : Policy := fun _ _ => 2
def yes : Permit := fun _ _ => true
def no : Permit := fun _ _ => false
def boot := init (empty : Heap)
def write (b : Bool) (generation : Nat := 0) : Src :=
  ask (.put b (b,generation)) fun _ => ret b
def cmd (b : Bool) (n : Nat) := Request.mk b n .advance
def back (b : Bool) (n : Nat) := Request.mk b n .collect
def start (b : Bool) (n : Nat) (x : Src) := Request.mk b n (.start x)
def first := start false 0 (write false 0)
def rival := start true 0 (write false 0)
def one := [first,cmd false 1,cmd false 2,back false 3]
def run (qs : List Request) := feed direct all yes boot qs
def events (qs : List Request) := trace direct all yes boot qs

-- Two admissible snapshot decisions, one accepted serial reservation.
example : events [first] = [.reserved] ∧ events [rival] = [.reserved] ∧
    events [first,rival] = [.reserved,.blocked] ∧
    events [rival,first] = [.reserved,.blocked] := ⟨rfl,rfl,rfl,rfl⟩
example : events [first,start false 1 (write true 0),cmd false 1,cmd false 1,
    cmd false 2,start true 0 (write false 1),back false 3,back false 3] =
    [.reserved,.blocked,.stepped (some true),.blocked,.stepped none,.blocked,
     .returned (payload 1),.blocked] := rfl

-- A stale ticket and an old channel command fail for different reasons.
example : events (one ++ [first,rival,start true 0 (write false 1)]) =
    [.reserved,.stepped (some true),.stepped none,.returned (payload 1),
     .blocked,.blocked,.reserved] := rfl
example : (run one).mem.gen false = 1 ∧ (run one).mem.time = 1 ∧
    pool (run one) false = 2 := ⟨rfl,rfl,rfl⟩

-- No collect after delivery loss. The stored result and the reservation
-- remain; the old update command cannot execute again.
def waiting := run [first,cmd false 1,cmd false 2]
example : waiting.slot false = .ready (K79.demand (write false 0)) (payload 1) ∧
    pool waiting false = 0 ∧
    dispatch direct all yes waiting (cmd false 1) = (waiting,.blocked) := ⟨rfl,rfl,rfl⟩

-- An ordinary provider refusal consumes one permit position, no epoch.
def retry := one ++ [start false 4 (write false 0), cmd false 5,cmd false 6,back false 7]
example : trace direct all (recoverAt 0) boot retry =
    [.reserved,.stepped (some false),.stepped none,.returned (payload 0),
     .reserved,.stepped (some true),.stepped none,.returned (payload 1)] := rfl
example : (feed direct all no boot one).mem.time = 1 ∧
    (feed direct all no boot one).mem.gen false = 0 := ⟨rfl,rfl⟩

-- Both cells can be in flight. The first external grant follows tick order.
def interleave := [first,start true 0 (write true 0),cmd true 1,cmd false 1,
  cmd false 2,cmd true 2,back true 3,back false 3]
def grantOne : Permit := fun n _ => decide (n = 0)
example : trace direct all grantOne boot interleave =
    [.reserved,.reserved,.stepped (some true),.stepped (some false),
     .stepped none,.stepped none,.returned (payload 1),.returned (payload 0)] := rfl
example (qs : List Request) : Safe direct empty all (run qs) :=
  history direct all yes qs (initial direct empty all)
example (qs : List Request) : trace packed all grantOne (init (migrate empty)) qs =
    trace direct all grantOne boot qs :=
  by
    have e : project packed (init (migrate empty)) = boot := by
      simp [project,abstractMem,init,boot,migration]
    rw [(simulation packed all grantOne (init (migrate empty)) qs).2,e]

-- Two readers of the same cell receive distinct named shares.
def reads := [start false 0 (ret false),start true 0 (ret false)]
example : holder (run reads) false 0 = some false ∧
    holder (run reads) false 1 = some true ∧ pool (run reads) false = 0 := ⟨rfl,rfl,rfl⟩
example : trace direct (fun _ _ => 1) yes boot [first,start false 0 (ret false)] =
    [.blocked,.reserved] := rfl

-- A K78 client performs peek, refusal, update of the other cell, retry, return.
def complex := [start false 0 (client empty),cmd false 1,cmd false 2,cmd false 3,
  cmd false 4,cmd false 5,back false 6]
example : trace direct all (recoverAt 0) boot complex =
    [.reserved,.stepped (some false),.stepped (some false),.stepped (some true),
     .stepped (some true),.stepped none,.returned (payload 1)] := rfl
example : (feed packed all (recoverAt 0) (init (migrate empty)) complex).mem.store.count = 2 := rfl

-- A blocked command was not consumed. A delayed copy can become admissible.
example : events [start false 0 (ret false),rival,cmd false 1,back false 2,rival] =
  [.reserved,.blocked,.stepped none,.returned (payload 0),.reserved] := rfl
end Research.K710.Tests

namespace Research.K710.Tests
open K78
-- After collection, retransmitting the collection command does not
-- recover a lost output. Restarting the service loses replay protection.
example : events (one ++ [back false 3]) =
    [.reserved,.stepped (some true),.stepped none,.returned (payload 1),.blocked] := rfl
example : events (one ++ [first]) =
    [.reserved,.stepped (some true),.stepped none,.returned (payload 1),.blocked] ∧
    serve direct all yes (run one).mem.store [first] = [.reserved] := ⟨rfl,rfl⟩
end Research.K710.Tests
