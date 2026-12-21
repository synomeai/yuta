import YutaRun.Store

namespace YutaRun.V2

-- The low byte is the public left cell. The last displaced byte is a
-- historical observation, not another live allocation.
structure Packed where
  tag : Ticket
  word : Nat
  previous : Option UInt8
  deriving DecidableEq, Repr

def encode (s : Store) (previous : Option UInt8 := none) : Packed :=
  ⟨s.tag, s.cells.left.toNat + 256 * s.cells.right.toNat, previous⟩

def view (p : Packed) : Store :=
  ⟨p.tag, UInt8.ofNat p.word, UInt8.ofNat (p.word / 256)⟩

@[simp] theorem view_encode (s : Store) (prev : Option UInt8) :
    view (encode s prev) = s := by
  rcases s with ⟨tag,l,r⟩
  simp [view,encode]
  apply UInt8.toNat_inj.mp
  simp
  have hl : l.toNat < 256 := l.toBitVec.isLt
  have hr : r.toNat < 256 := r.toBitVec.isLt
  omega

def advance (p : Packed) (grant : Bool) (v : UInt8) : Packed :=
  if grant then
    ⟨{p.tag with generation := p.tag.generation + 1},
      v.toNat + 256 * (p.word / 256), some (UInt8.ofNat p.word)⟩
  else p

theorem simulation (p : Packed) (grant : Bool) (v : UInt8) :
    view (advance p grant v) = target (view p) grant v := by
  cases grant
  · rfl
  · have hv : v.toNat < 256 := v.toBitVec.isLt
    have hi : (v.toNat + 256 * (p.word / 256)) / 256 = p.word / 256 := by omega
    simp [advance,target,view,hi]

-- The receiver accepts a VM result only with this postcondition. The
-- independently computed packed update must agree with its public cells.
theorem receipt_agrees (p : Packed) (grant : Bool) (v : UInt8)
    (r : {r // r = expected grant v (view p).cells}) :
    (view (advance p grant v)).cells = r.val.cells := by
  rw [simulation,r.property]
  cases grant <;> rfl

def history {α} (step : α → Bool → UInt8 → α) (initial : α) (events : List (Bool × UInt8)) :=
  events.foldl (fun s e => step s e.1 e.2) initial

theorem history_simulation (events : List (Bool × UInt8)) (p : Packed) :
    view (history advance p events) = history target (view p) events := by
  induction events generalizing p with
  | nil => rfl
  | cons e es ih =>
    simp only [history,List.foldl_cons] at *
    rw [ih,simulation]

inductive Status where
  | uncommitted
  | committed (oldLeft : UInt8)
  | unknown
  deriving DecidableEq, Repr

def status (p : Packed) (t : Ticket) (v : UInt8) : Status :=
  if p.tag = t then .uncommitted
  else if p.tag = {t with generation := t.generation + 1} ∧ (view p).cells.left = v then
    match p.previous with
    | some old => .committed old
    | none => .unknown
  else .unknown

theorem denied (p : Packed) (v : UInt8) :
    advance p false v = p ∧ status (advance p false v) p.tag v = .uncommitted := by
  simp [advance,status]

theorem committed (p : Packed) (v : UInt8) :
    status (advance p true v) p.tag v = .committed (view p).cells.left ∧
    (advance p true v).tag ≠ p.tag := by
  have h : ({p.tag with generation := p.tag.generation + 1} : Ticket) ≠ p.tag :=
    fun eq => Nat.succ_ne_self _ (congrArg Ticket.generation eq)
  simp [advance,status,view,h]

theorem migrated_history (s : Store) (events : List (Bool × UInt8)) :
    view (history advance (encode s) events) = history target s events := by
  rw [history_simulation,view_encode]

theorem committed_matches (p : Packed) (t : Ticket) (v old : UInt8)
    (h : status p t v = .committed old) :
    p.tag = {t with generation := t.generation + 1} ∧
    (view p).cells.left = v ∧ p.previous = some old := by
  unfold status at h
  split at h
  · contradiction
  split at h
  · rename_i he
    obtain ⟨htag,hv⟩ := he
    cases hp : p.previous <;> simp [hp] at h
    exact ⟨htag,hv,by rw [h]⟩
  · contradiction

end YutaRun.V2
