import research.B56.Machine
namespace B56

-- A denial consumes a reply and its ticket. Silence consumes neither.
structure State where
  cell : Nat
  epoch : Nat
  pending : List Nat
  history : List (Nat × Nat × Bool) := [] -- newest first
  deriving Repr, DecidableEq

def next (s : State) (b : Bool) : State :=
  match s.pending with
  | [] => s
  | x::xs => ⟨if b then x else s.cell, s.epoch+1, xs, (s.epoch,x,b)::s.history⟩

def drive (s : State) (rs : List Bool) := rs.foldl next s

theorem resume (s : State) (a b : List Bool) :
    drive (drive s a) b = drive s (a++b) := by simp [drive]

theorem done (c g : Nat) (h) (rs : List Bool) :
    drive ⟨c,g,[],h⟩ rs = ⟨c,g,[],h⟩ := by
  induction rs with
  | nil => rfl
  | cons _ _ ih => exact ih

def write (c : Nat) (p : Nat × Bool) := if p.2 then p.1 else c

-- Independent specification: pair each request with at most one response.
theorem ledger (c g : Nat) (xs : List Nat) (h) (rs : List Bool) :
    let r := drive ⟨c,g,xs,h⟩ rs
    let pairs := xs.zip rs
    r.cell = pairs.foldl write c ∧
    r.epoch = g + pairs.length ∧
    r.pending = xs.drop rs.length ∧
    r.history.reverse = h.reverse ++
      (pairs.zipIdx g).map (fun (p,i) => (i,p)) := by
  induction rs generalizing c g xs h with
  | nil => simp [drive]
  | cons b rs ih =>
    cases xs with
    | nil => simp [done]
    | cons x xs =>
      simpa [drive,next,List.zipIdx,List.zipIdx_cons,write,List.append_assoc,Nat.add_assoc,
        Nat.add_comm,Nat.add_left_comm] using
        ih (if b then x else c) (g+1) xs ((g,x,b)::h)

-- IDs denote distinct active jobs. The host serializes the compare and update.
structure Ticket where
  job : Nat
  epoch : Nat
  deriving DecidableEq, Repr
def submit (owner : Nat) (s : State) (t : Ticket) (b : Bool) : Option State :=
  if t = ⟨owner,s.epoch⟩ ∧ s.pending ≠ [] then some (next s b) else none

theorem advance {owner s t b u} (h : submit owner s t b = some u) :
    t = ⟨owner,s.epoch⟩ ∧ u.epoch = s.epoch + 1 ∧
    u.pending.length + 1 = s.pending.length ∧ u = next s b := by
  unfold submit at h
  split at h
  · rename_i a
    obtain ⟨e,f⟩ := a
    cases s with
    | mk c g xs hist =>
      cases xs with
      | nil => contradiction
      | cons => cases h; exact ⟨e,rfl,rfl,rfl⟩
  · contradiction

theorem monotone (s : State) (rs : List Bool) : s.epoch ≤ (drive s rs).epoch := by
  obtain ⟨c,g,xs,h⟩ := s
  have e := (ledger c g xs h rs).2.1
  simp [e]

theorem stale {owner s t b u} (h : submit owner s t b = some u)
    (rs : List Bool) (reply : Bool) : submit owner (drive u rs) t reply = none := by
  obtain ⟨e,f,_⟩ := advance h
  have m := monotone u rs
  have ne : s.epoch ≠ (drive u rs).epoch := by omega
  simp [submit,e,ne]

theorem foreign (a b : Nat) (s : State) (r : Bool) (h : a ≠ b) :
    submit b s ⟨a,s.epoch⟩ r = none := by simp [submit,h]

-- Every consumed response can pass through the ticket guard.
def guarded (owner : Nat) (s : State) : List Bool → Option State
  | [] => some s
  | b::bs => if s.pending.isEmpty then some s else do
    let u ← submit owner s ⟨owner,s.epoch⟩ b
    guarded owner u bs

theorem guarded_ok (owner : Nat) (s : State) (rs : List Bool) :
    guarded owner s rs = some (drive s rs) := by
  induction rs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨c,g,xs,h⟩ := s
    cases xs with
    | nil => rw [done]; rfl
    | cons => simpa [guarded,submit,drive] using ih (next ⟨c,g,_,h⟩ b)

end B56

namespace B56
def numeral : Nat → YutaRun.Value
  | 0 => nilV []
  | n+1 => succV [] (numeral n)
def encode : List Nat → YutaRun.Value
  | [] => nilV []
  | n::ns => consV [] (numeral n) (encode ns)

theorem numeral_ok (n : Nat) : Num (numeral n) n := by
  induction n with | zero => exact .zero | succ _ ih => exact .add ih
theorem encode_ok (xs : List Nat) : Seq (encode xs) xs := by
  induction xs with | nil => exact .nil | cons n _ ih => exact .cons (numeral_ok n) ih

def run (bin : YutaRun.Code) (inputValue : YutaRun.Value) (fuel owner c g : Nat)
    (a b : List Bool) : Option State := do
  let requests ← execute bin inputValue fuel
  let u ← guarded owner ⟨c,g,requests,[]⟩ a
  guarded owner u b

def expected (xs : List Nat) (rs : List Bool) (c g : Nat) : State :=
  let ws := xs.map Nat.succ
  let ps := ws.zip rs
  ⟨ps.foldl write c,g+ps.length,ws.drop rs.length,
    ((ps.zipIdx g).map (fun (p,i) => (i,p))).reverse⟩

theorem combined (h : Seq v xs) :
    ∃ m, ∀ k ≥ m, ∀ owner c g a b,
      run binary v k owner c g a b = some (expected xs (a++b) c g) := by
  obtain ⟨m,ok⟩ := correct h
  refine ⟨m,fun k hk owner c g a b => ?_⟩
  simp only [run,ok k hk,bind,Option.bind,guarded_ok,resume]
  obtain ⟨hc,hg,hp,hh⟩ := ledger c g (xs.map Nat.succ) [] (a++b)
  simp only [List.reverse_nil,List.nil_append] at hh
  have e := congrArg List.reverse hh
  rw [List.reverse_reverse] at e
  generalize drive _ _ = z at hc hg hp e ⊢
  cases z
  simp_all only [expected]

theorem pipeline :
    ∃ bin, B54.compile ds worker = .ok bin ∧ B55.nodes bin = 62 ∧
    ∀ xs, ∃ m, ∀ k ≥ m, ∀ owner c g a b,
      run bin (encode xs) k owner c g a b = some (expected xs (a++b) c g) :=
  ⟨binary,compiled,size,fun xs => combined (encode_ok xs)⟩

-- The same snapshot accepts two mutually exclusive transitions. A pure
-- generation comparison alone cannot give atomicity to a duplicated host.
example :
    let s : State := ⟨0,4,[7],[]⟩
    submit 1 s ⟨1,4⟩ true = some ⟨7,5,[],[(4,7,true)]⟩ ∧
    submit 1 s ⟨1,4⟩ false = some ⟨0,5,[],[(4,7,false)]⟩ := by decide

-- Losing the pending suffix and starting the full request sequence again
-- writes the first value twice even if the epoch is correctly updated.
example :
    let s : State := ⟨0,0,[1,2],[]⟩
    let u := drive s [true]
    (drive {u with pending := s.pending} [true]).cell ≠ (drive u [true]).cell := by decide

-- A terminal cell alone cannot tell two writes from one.
example : (expected [1,2] [true,true] 0 0).cell = (expected [2] [true] 0 0).cell ∧
    expected [1,2] [true,true] 0 0 ≠ expected [2] [true] 0 0 := by decide
end B56
