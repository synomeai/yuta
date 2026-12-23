import research.B57.Service
namespace B57
open Provider
open Yuta.K11.H.Authority (Action)
open Yuta.K11.H.Boundary (Ticket)

def words (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: (words xs n).flatMap fun ys => xs.map (·::ys)

def small : B53.E Nat := do
  let mut count := 0
  let bin ← B54.compile B56.ds B56.worker
  for xs in words [0,2] 3 do
    for rs in words [.grant,.deny,.revoked] 4 do
      let w : World := ⟨7,rs,[]⟩
      let q := Cursor.more xs
      let target := run 5 w q
      unless execute bin 128 5 w q == some target do throw "VM"
      let cut := Service.pump Service.poll 5 w q
      unless Snapshot.mk cut.world cut.state cut.spare == target do throw "machine"
      for i in [:rs.length+1] do
        let pre := run 5 {w with replies := rs.take i} q
        unless refill pre (rs.drop i) == target do throw "response split"
        count := count + 1
  unless count == 8205 do throw "cursor coverage"
  let xs := 0 :: List.replicate 64 0
  unless (B56.execute bin (B56.encode xs) 32).isNone do throw "missing strict cost"
  unless execute bin 32 2 ⟨7,[.deny,.grant],[]⟩ (.more xs) ==
    some ⟨⟨7,[.grant],[(1,.deny)]⟩,.halt (.denied xs),1⟩ do throw "early exit"
  return count

def t : Ticket := ⟨1,0⟩
def start := initial t [2,5,1] 9
def busy : List Event := [⟨t,.submit,true⟩,⟨t,.start,true⟩]
def cancel := busy ++ [⟨t,.cancel,true⟩]
def revoke := cancel ++ [⟨t,.fence,true⟩,⟨t,.recover,true⟩]
def race := cancel ++ [⟨t,.commit,true⟩,⟨t,.timeout,true⟩,⟨t,.recover,true⟩]
def release : Event := ⟨t,.resume,false⟩

#guard (exec start cancel).gate.phase == .stopping
#guard exec start (cancel ++ [⟨t,.recover,true⟩]) == exec start cancel
#guard (exec start revoke).cursor == .halt (.canceled [2,5,1])
#guard exec start (revoke ++ [⟨t,.commit,true⟩]) == exec start revoke
#guard (exec start race).cell == 3 && (exec start race).gate.phase == .committed
#guard exec start (race ++ [release,release]) == exec start (race ++ [release])
#guard (exec start (race ++ [release])).cursor == .more [5,1]
#guard (exec start (race ++ [release])).gate.ticket == ⟨1,1⟩

-- Identical public observations can hide different resume rights.
example : observe (exec start race) = observe (exec start (race ++ [release])) ∧
    (check (exec start race) release).isSome = true ∧
    check (exec start (race ++ [release])) release = none := by decide

-- Forking an authoritative snapshot allows incompatible final decisions
-- at the very same session and generation.
example :
    let s := exec start cancel
    let a := exec s [⟨t,.commit,true⟩, release]
    let b := exec s [⟨t,.fence,true⟩, ⟨t,.recover,true⟩]
    a.gate = b.gate ∧ a.cell ≠ b.cell ∧ a.cursor ≠ b.cursor := by decide

-- A finite execution budget cannot cure a permanently silent provider.
example (n : Nat) : exec start (List.replicate n ⟨t,.timeout,true⟩) = start := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,exec,List.foldl_cons,timeout]
    exact ih

def choices : List (Action × Bool) := [(.submit,true),(.start,true),(.commit,true),
  (.commit,false),(.cancel,true),(.fence,true),(.recover,true),(.resume,true),(.timeout,true)]
def adversarial : B53.E Nat := do
  let mut count := 0
  for path in words choices 5 do
    let mut s := start
    let mut es := []
    for (a,b) in path do
      let e : Event := ⟨s.gate.ticket,a,b⟩
      es := e::es
      s := attempt s e
      if (attempt s ⟨⟨2,s.gate.ticket.generation⟩,a,b⟩) != s then throw "other job"
      if s.gate.ticket.generation > 0 && (attempt s ⟨t,a,b⟩) != s then throw "old ticket"
    let rs := answers start es.reverse
    unless model start rs == observe s do throw "projection"
    unless paid s.log ++ remaining s.cursor == [2,5,1] do throw "loss"
    unless s.log.length == s.gate.ticket.generation + pending s.gate.phase do throw "generation"
    count := count+1
  unless count == 66430 do throw "path coverage"
  return count

#eval small
#guard small.isOk
#eval adversarial
#guard adversarial.isOk
end B57
