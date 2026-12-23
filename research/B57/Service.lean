import research.B57.Execution
namespace B57.Service

-- One total observation per request. S may recur, unlike an inductive tree.
inductive Pulse (S : Type) where
  | done (out : Exit)
  | ask (x : Nat) (k : Answer → S)

abbrev Machine (S : Type) := S → Pulse S
variable {S : Type}

def poll : Machine Cursor
  | .more [] => .done .done
  | .halt e => .done e
  | .more (x::xs) => .ask (x+1) (advance (.more (x::xs)))

-- Any implementation of the same next observation reuses the logical laws.
def Realizes (m : Machine S) (f : S → Cursor) :=
  ∀ s, (match m s with
    | .done e => Pulse.done e
    | .ask x k => Pulse.ask x (f ∘ k)) = poll (f s)

structure Cut (S : Type) where
  world : World
  state : S
  spare : Nat

def pump (m : Machine S) : Nat → World → S → Cut S
  | 0,w,s => ⟨w,s,0⟩
  | n+1,w,s => match m s,w.replies with
    | .ask x k,r::_ => pump m n (update x r w) (k r)
    | _,_ => ⟨w,s,n+1⟩

theorem pause (m : Machine S) (a b : Nat) (s : S) (w : World) :
    let q := pump m a w s
    pump m (q.spare+b) q.world q.state = pump m (a+b) w s := by
  induction a generalizing s w with
  | zero => simp [pump]
  | succ a ih =>
    obtain ⟨c,rs,h⟩ := w
    cases eq : m s with
    | done => simp [pump,Nat.succ_add,eq]
    | ask x k =>
      cases rs with
      | nil => simp [pump,Nat.succ_add,eq]
      | cons r rs =>
        simpa only [pump,Nat.succ_add,eq] using ih (k r) (update x r ⟨c,r::rs,h⟩)

theorem finite (m : Machine S) (f : S → Cursor) (ok : Realizes m f)
    (n : Nat) (w : World) (s : S) :
    let q := pump m n w s
    Snapshot.mk q.world (f q.state) q.spare = run n w (f s) := by
  induction n generalizing w s with
  | zero => rfl
  | succ n ih =>
    have h := ok s
    obtain ⟨c,rs,l⟩ := w
    cases e : m s <;> cases a : f s with
    | halt => simp [e,a,poll] at h <;> simp [pump,run,e,a,request]
    | more xs =>
      cases xs with
      | nil => simp [e,a,poll] at h <;> simp [pump,run,e,a,request]
      | cons x xs =>
        simp [e,a,poll] at h <;> skip
        all_goals cases rs with
        | nil => simp [pump,run,e,a,request]
        | cons r rs =>
          rename_i y k
          have b := congrFun h.2 r
          simp only [Function.comp_apply] at b
          simpa only [pump,run,e,a,request,h.1,b] using ih (update (x+1) r ⟨c,r::rs,l⟩) (k r)

theorem cursorOK : Realizes poll id := by
  intro s
  cases s with
  | halt => rfl
  | more xs => cases xs <;> rfl

-- A genuinely cyclic service. Its control is constant. World is threaded
-- through the request; the grant never recreates the input world.
def forever : Machine Unit := fun _ => .ask 1 fun _ => ()

theorem productive (rs : List Answer) (c : Nat) (h : List (Nat × Answer)) :
    let q := pump forever rs.length ⟨c,rs,h⟩ ()
    q.state = () ∧ q.world.replies = [] ∧ q.world.log.length = h.length + rs.length := by
  induction rs generalizing c h with
  | nil => simp [pump]
  | cons r rs ih =>
    simpa [pump,forever,update,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (if r = .grant then 1 else c) ((1,r)::h)

variable {T : Type}
def liftR : Pulse T → Pulse (Sum S T)
  | .done e => .done e
  | .ask x k => .ask x (Sum.inr ∘ k)

def seq (m : Machine S) (f : Exit → T) (l : Machine T) : Machine (Sum S T)
  | .inr t => liftR (l t)
  | .inl s => match m s with
    | .done e => liftR (l (f e))
    | .ask x k => .ask x (Sum.inl ∘ k)

-- A transition between parts does not spend a reply. Until the first
-- part returns, the scheduler can stay entirely within the left machine.
def continueWith (m : Machine S) (f : Exit → T) (l : Machine T) (q : Cut S) :=
  pump (seq m f l) q.spare q.world (.inl q.state)

theorem sequential (m : Machine S) (f : Exit → T) (l : Machine T) (n : Nat)
    (w : World) (s : S) :
    pump (seq m f l) n w (.inl s) = continueWith m f l (pump m n w s) := by
  induction n generalizing w s with
  | zero => rfl
  | succ n ih =>
    cases e : m s with
    | done => simp [pump,continueWith,e]
    | ask x k =>
      obtain ⟨c,rs,h⟩ := w
      cases rs with
      | nil => simp [pump,continueWith,seq,e]
      | cons r rs =>
        simpa only [pump,seq,e,Function.comp_apply] using ih (update x r ⟨c,r::rs,h⟩) (k r)

-- Transfer a local resource equation to all finite prefixes, even in a cycle.
theorem preserve (m : Machine S) (P : S → World → Prop)
    (step : ∀ s x k c r rs h, m s = .ask x k → P s ⟨c,r::rs,h⟩ →
      P (k r) (update x r ⟨c,r::rs,h⟩))
    (n : Nat) (w : World) (s : S) (ok : P s w) :
    let q := pump m n w s
    P q.state q.world := by
  induction n generalizing w s with
  | zero => exact ok
  | succ n ih =>
    obtain ⟨c,rs,h⟩ := w
    rw [pump]
    cases e : m s with
    | done => exact ok
    | ask x k =>
      cases rs with
      | nil => exact ok
      | cons r rs => exact ih _ _ (step _ _ _ _ _ _ _ e ok)
end B57.Service

namespace B57.Service
open Yuta.K11.H.Authority
open Yuta.K11.H.Boundary (Ticket next)

-- A complete round, including denial or authenticated cancellation.
-- Unlike Authority.exec, this interpreter fails on any invalid edge.
def path : Answer → List Action
  | .grant | .deny => [.submit,.start,.commit,.resume]
  | .revoked => [.submit,.start,.cancel,.fence,.recover]

def round (s : Cell) (a : Answer) : Option Cell :=
  (path a).foldlM (fun u act => move u s.ticket act) s

theorem renew (t : Ticket) (r : Answer) :
    round ⟨t,.owned⟩ r = some ⟨next t,.owned⟩ := by
  cases r <;> simp [round,path,List.foldlM,move,edge,terminal,bind,Option.bind]

def serve : List Answer → Cell → World → Option (Cell × World)
  | [],s,w => some (s,w)
  | a::as,s,w => do
    let u ← round s a
    serve as u (update 1 a w)

theorem cyclic (rs : List Answer) (t : Ticket) (c : Nat) (h : List (Nat × Answer)) :
    serve rs ⟨t,.owned⟩ ⟨c,rs,h⟩ =
      some (⟨⟨t.session,t.generation+rs.length⟩,.owned⟩,
        (pump forever rs.length ⟨c,rs,h⟩ ()).world) := by
  induction rs generalizing t c h with
  | nil => rfl
  | cons r rs ih =>
    rw [serve,renew]
    simpa [bind,Option.bind,update,pump,forever,next,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using ih (next t) (if r = .grant then 1 else c) ((1,r)::h)
end B57.Service
