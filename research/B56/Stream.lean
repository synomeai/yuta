import research.B56.Transfer
namespace B56

-- The pending slot in this alternative stores raw inputs, never a full
-- materialized list of write requests. view is used only in the proof.
def view (s : State) : State := {s with pending := s.pending.map Nat.succ}
def tick (s : State) (b : Bool) : State :=
  match s.pending with
  | [] => s
  | x::xs =>
    let y := x+1
    ⟨if b then y else s.cell, s.epoch+1, xs, (s.epoch,y,b)::s.history⟩

def stream (s : State) (rs : List Bool) := rs.foldl tick s
theorem fuse (s : State) (rs : List Bool) :
    view (stream s rs) = drive (view s) rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    change view (stream (tick s b) bs) = drive (next (view s) b) bs
    rw [ih]
    obtain ⟨c,g,xs,h⟩ := s
    cases xs <;> rfl

theorem online (a : Seq v xs) :
    ∃ m, ∀ k ≥ m, ∀ owner c g r t,
      run binary v k owner c g r t =
        some (view (stream (stream ⟨c,g,xs,[]⟩ r) t)) := by
  obtain ⟨m,h⟩ := correct a
  refine ⟨m,fun k hk owner c g r t => ?_⟩
  simp only [run,h k hk,bind,Option.bind,guarded_ok,fuse]
  rfl

-- Even an empty reply prefix does not bypass a malformed later item in
-- the strict pipeline. The online identity requires a well-formed input.
def bad : YutaRun.Value := consV [] (numeral 0) .absent
#guard (execute binary bad 128).isNone

-- Sharing a state-transforming function is safe here. Reusing its old
-- result across distinct input cells is not (the first write is denied).
example : (stream ⟨3,0,[0],[]⟩ [false]).cell ≠
    (stream ⟨5,0,[0],[]⟩ [false]).cell := by decide
end B56
