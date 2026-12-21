import K11.H.Authority

namespace Yuta.K11.H.Authority.Tests
open Boundary (Ticket Message Pending State next)
def t : Ticket := ⟨17,0⟩
def busy : Cell := ⟨t,.busy⟩
def path (xs : List Action) := exec busy (xs.map (t,·))

#guard path [.cancel,.timeout,.recover] == ⟨t,.stopping⟩
#guard path [.cancel,.commit,.fence,.recover] == ⟨t,.committed⟩
#guard path [.cancel,.fence,.commit,.resume] == ⟨t,.revoked⟩
#guard path [.cancel,.fence,.recover,.commit,.resume] == ⟨next t,.owned⟩
#guard path [.commit,.resume,.cancel,.fence,.recover] == ⟨next t,.owned⟩
#guard move ⟨t,.ready⟩ t .cancel == some ⟨t,.revoked⟩
#guard move ⟨t,.ready⟩ ⟨18,0⟩ .start == none
#guard move ⟨next t,.ready⟩ t .start == none

-- Count actual accepted exits. No retries for rejected early deliveries.
def insertAll (a : Action) : List Action → List (List Action)
  | [] => [[a]]
  | b::bs => (a::b::bs) :: (insertAll a bs).map (b::·)
def orders : List Action → List (List Action)
  | [] => [[]]
  | a::xs => (orders xs).flatMap (insertAll a)

def exits (s : Cell) : List Action → List Action
  | [] => []
  | a::xs => match move s t a with
    | none => exits s xs
    | some u => if terminal a then a :: exits u xs else exits u xs

def races := (orders [.cancel,.commit,.fence,.resume,.recover]).map (exits busy)
#guard races.length == 120
#guard races.all (fun xs => xs.length ≤ 1)
#guard (races.count [.resume],races.count [.recover],races.count []) == (55,10,55)

-- An unsafe timeout policy: return the escrow while a worker still runs.
def early : List Action → Bool
  | [] => false
  | a::xs => a == .timeout || early xs
#guard early [.cancel,.timeout] && (move (path [.cancel,.timeout]) t .commit).isSome

abbrev R (_ : Nat) := Bool
def waiting : State R Nat Nat := ⟨t,some ⟨1,fun b =>
  if b then .ask 2 fun _ => .done 42 else .done 0,47⟩⟩
def fail : Message R := ⟨t,1,none⟩
def yes : Message R := ⟨t,1,some true⟩
def outcome (s : Cell) (m : Message R) :=
  (gate s waiting m).map fun (z,r) => (z,Boundary.held r.1,r.2)

#guard (outcome busy fail).isNone
#guard (outcome (path [.cancel,.timeout]) fail).isNone
#guard (outcome (path [.commit]) fail).isNone
#guard (outcome (path [.cancel,.fence]) yes).isNone
#guard (outcome (path [.commit]) ⟨t,2,some true⟩).isNone
#guard outcome (path [.cancel,.fence]) fail == some (⟨next t,.owned⟩,[],[(none,47)])
#guard outcome (path [.cancel,.commit]) yes == some (⟨next t,.ready⟩,[47],[])
#guard outcome (path [.commit]) ⟨t,1,some false⟩ == some (⟨next t,.owned⟩,[],[(some 0,47)])

def chain : Bool := Id.run do
  let some (z,b,[]) := gate (path [.commit]) waiting yes | return false
  let some u := move z (next t) .start | return false
  let some v := move u (next t) .commit | return false
  let some (w,c,out) := gate v b ⟨next t,2,some true⟩ | return false
  return out == [(some 42,47)] && c.slot.isNone && w == ⟨next (next t),.owned⟩
#guard chain

-- A single extra check of the authoritative outcome after these five
-- events suffices for this finite model; it assumes no crash or lost record.
def retry (xs : List Action) : List Action :=
  match (path xs).phase with
  | .committed => xs ++ [.resume]
  | .revoked => xs ++ [.recover]
  | _ => xs
#guard (orders [.cancel,.commit,.fence,.resume,.recover]).all fun xs =>
  (exits busy (retry xs)).length == 1

-- Matching flags alone allow two different payloads on separate snapshots.
#guard (outcome (path [.commit]) yes).isSome &&
  (outcome (path [.commit]) ⟨t,1,some false⟩).isSome
#guard (install busy 1 fail).isNone
#guard (install busy 1 (A := R) ⟨t,2,some true⟩).isNone

def recorded : Bool := Id.run do
  let some (s,d) := install (path [.cancel]) 1 yes | return false
  if (install s 1 fail).isSome then return false
  let some (u,b,out) := deliverDecision t d waiting | return false
  return (deliverDecision t d b).isNone && out.isEmpty && u == ⟨next t,.ready⟩
#guard recorded

end Yuta.K11.H.Authority.Tests
