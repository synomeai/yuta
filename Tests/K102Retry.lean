import K10.RetryDemo
namespace Yuta.K10.Retry.Tests
open Research K81 K81.Ticket

def src := include_str "../Examples/Retry/Retry.yuta"
def once := include_str "../Examples/Retry/Once.yuta"

def accepts (s : String) (d := fixed) := (certify s d).toOption.isSome
def mutate (old new : String) :=
  let s := src.replace old new
  s != src && !(launch s fixed (scripted .accepted .accepted)).toOption.isSome

#guard accepts src
#guard accepts once
#guard mutate "submit(next)" "submit(ticket)"
#guard mutate "submit(next)" "submit(next, next)"
#guard mutate "submit(next)" "submit(missing)"
#guard mutate "return(last)" "return(next)"
#guard mutate "return(last)" "return(last, last)"
#guard mutate "return(last)" "done"
#guard mutate "accepted => done" "accepted => return(ticket)"
#guard mutate "refused(next)" "refused(ticket)"
#guard mutate "submit(ticket)" "submit(next)"
#guard mutate "submit(next)" "submit(next); submit(next)"
#guard !accepts (src ++ "extra")
-- Independent low-level regression, bypassing the name resolver.
#guard !audit (lower (translate fresh) (body true 0))

def checkpoint (p : Checkpoint) := {switched with transfer := some p}
def cp := expected fixed
#guard accepts src switched
#guard !accepts src {switched with transfer := none}
#guard !accepts src (checkpoint {cp with key := fixed.key})
#guard !accepts src (checkpoint {cp with key := {cp.key with world := 4}})
#guard !accepts src (checkpoint {cp with key := {cp.key with address := 43}})
#guard !accepts src (checkpoint {cp with key := {cp.key with generation := 9}})
#guard !accepts src (checkpoint {cp with request := {cp.request with id := 18}})
#guard !accepts src (checkpoint {cp with request := {cp.request with content := 601}})
#guard !accepts src (checkpoint {cp with history := [true]})
#guard !accepts src {fixed with keepResponse := false}
#guard accepts once {switched with transfer := none}

def changed (s : String) (d : Deployment) : Bool :=
  (do
    let b ← certify src fixed
    bindImage b (← parseClient.run s) d : Except String Certificate).toOption.isNone

#guard changed once fixed
#guard changed (src.replace "Retry" "Other") fixed
#guard changed src switched
#guard changed src {fixed with first := .green}
#guard changed src {fixed with request := {fixed.request with content := 1}}
#guard !changed src fixed

def checkRun (s : String) (d : Deployment) (host : Host) (rs : List Reply)
    (dest : List Provider) (epoch : Nat) (held : Bool) (journal : List Request) : Bool :=
  match launch s d host with
  | .error _ => false
  | .ok r =>
    r.trace.map (·.reply) == rs && r.trace.map (·.provider) == dest &&
    r.trace.all (fun e => e.request == d.request) && r.epoch == epoch &&
    r.held == (if held then some {d.key with epoch} else none) && r.journal == journal

#guard checkRun src fixed (scripted .accepted .refused) [.accepted] [.blue] 8 false [fixed.request]
#guard checkRun once fixed (scripted .refused .accepted) [.refused] [.blue] 8 true []
#guard checkRun src fixed (scripted .refused .accepted) [.refused,.accepted]
  [.blue,.blue] 9 false [fixed.request]
#guard checkRun src switched (scripted .refused .refused) [.refused,.refused]
  [.blue,.green] 9 true []
#guard checkRun src switched (scripted .lost .accepted) [.lost] [.blue] 8 false [fixed.request]
#guard checkRun src switched (scripted .refused .lost) [.refused,.lost]
  [.blue,.green] 9 false [fixed.request]

-- Same external environment. Only the actual second operation assignment changes.
def services : Host := fun p _ req =>
  if p == .green && req == fixed.request then .accepted else .refused
#guard checkRun src fixed services [.refused,.refused] [.blue,.blue] 9 true []
#guard checkRun src switched services [.refused,.accepted] [.blue,.green] 9 false [fixed.request]
#guard appendOnce (committed fixed.request) {fixed.request with content := 0} == none
#guard appendOnce (committed fixed.request) {fixed.request with id := 18} != none

end Yuta.K10.Retry.Tests
