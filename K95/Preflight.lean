import K95.Sharing
import K95.Bridge

namespace Yuta.K95.Preflight
open K92 K93

-- Conservative policy for executable boundaries, not a formation rule.
-- A vacant field in a tag is permitted. A live expression is not a hole.
-- Visit delayed bodies and unchosen alternatives as well.
def clean : Nat → IR → Result Unit
  | 0,_ => .error .budget
  | n+1,b => do
    match b with
    | .typeOnly | .hole => throw .erased
    | .v _ => pure ()
    | .ghost x | .lam x | .capture _ x => clean n x
    | .app f x => clean n f; clean n x
    | .tag _ xs =>
      let _ ← xs.mapM fun x => if x matches .hole then pure () else clean n x
      pure ()
    | .cases _ x bs =>
      clean n x
      let _ ← bs.mapM fun x => clean n x.2
      pure ()

inductive Failure where
  | link (e : Problem)
  | port (key : Key) (e : Error)
  | client (e : Error)
  | startup (e : Error)
  | resource (e : K93.Failure)
  | body (e : Error)
  deriving BEq

-- Use the same selection, proof obligations and closed recheck as audit.
-- Re-emit both client and closed providers so nested closures are covered.
def emit (a : Prepared) (n : Nat) : Check Image := do
  let _ ← emitClosed a n
  let g := context a.user
  let p ← kernel (judgeWith a.registry.publicEnv true n g a.user.body)
  let _ ← kernel (discharge g p.uses g.length)
  kernel (equal a.registry.publicEnv n p.ty a.user.result)
  if a.keys.length != a.user.ports.length then throw .arity
  let slots ← (a.keys.zip a.user.ports).mapM fun (k,port) => do
    if !K7.live port.mode then return SlotCode.mk k none
    let x ← choose a.registry k
    let q ← kernel (judgeWith a.registry.full true n [] x.term)
    kernel (equal a.registry.full n q.ty port.ty)
    return SlotCode.mk k (some q.ir)
  return ⟨slots,p.ir⟩

def inspect (x : Image) (n : Nat) : Except Failure Unit := do
  let _ ← x.slots.mapM fun s => match s.code with
    | some b => (clean n b).mapError (Failure.port s.key)
    | none => pure ()
  (clean n x.body).mapError Failure.client

-- Values are built once by the pure reference machine. Drop the cache
-- after initialization. No external effects are permitted at this stage.
structure Ready where
  code : IR
  values : List Val

def startFrame (x : Image) (n : Nat) : Except Failure Ready := do
  inspect x n
  let frame ← (install n x.slots).mapError Failure.startup
  return ⟨x.body,frame.values⟩

def launch (ps : Assembly) (c : Client) (s : Selection) (w : World) (g : Grants)
    (n := 160) : Except Failure (World × Val) := do
  let a ← (resolveClient ps c s n).mapError Failure.link
  let im ← (emit a n).mapError Failure.link
  let r ← startFrame im n
  let w' ← (admit w g s.binding).mapError Failure.resource
  let v ← (run n r.values r.code).mapError Failure.body
  return (w',v)

theorem initialized {x n r} (h : startFrame x n = .ok r) :
    inspect x n = .ok () ∧ ∃ f, install n x.slots = .ok f ∧
    r.values = f.values ∧ r.code = x.body := by
  unfold startFrame at h
  cases i : inspect x n <;> rw [i] at h
  · contradiction
  cases j : install n x.slots <;> rw [j] at h
  · contradiction
  cases h
  exact ⟨rfl,_,rfl,rfl,rfl⟩
end Yuta.K95.Preflight

namespace Yuta.K95.Preflight
open K92 K93

-- Every syntactic path, including a branch that will never be selected.
inductive ContainsType : IR → Prop where
  | here : ContainsType .typeOnly
  | lam : ContainsType b → ContainsType (.lam b)
  | cap : ContainsType b → ContainsType (.capture m b)
  | ghost : ContainsType b → ContainsType (.ghost b)
  | arg : ContainsType b → ContainsType (.app f b)
  | fn : ContainsType f → ContainsType (.app f b)
  | field : x ∈ xs → ContainsType x → ContainsType (.tag j xs)
  | value : ContainsType b → ContainsType (.cases k b bs)
  | branch : (i,b) ∈ bs → ContainsType b → ContainsType (.cases k x bs)

private theorem step {a : Except ε α} {f : α → Except ε β} {b : β}
    (h : a >>= f = .ok b) : ∃ x, a = .ok x ∧ f x = .ok b := by
  cases a with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩

private theorem allOk {f : α → Except ε Unit} {xs : List α} {ys}
    (h : xs.mapM f = .ok ys) {x : α} (mem : x ∈ xs) : f x = .ok () := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨⟨⟩,ha,h⟩ := step h
    obtain ⟨_,ht,_⟩ := step h
    rcases List.mem_cons.mp mem with rfl|t
    · exact ha
    · exact ih ht t

theorem cleanSound {n b} (h : clean n b = .ok ()) : ¬ ContainsType b := by
  intro t
  induction t generalizing n with
  | here => cases n <;> rw [clean] at h <;> contradiction
  | lam _ ih | cap _ ih | ghost _ ih =>
    cases n <;> rw [clean] at h
    · contradiction
    exact ih h
  | arg _ ih | fn _ ih | value _ ih =>
    cases n <;> rw [clean] at h
    · contradiction
    obtain ⟨⟨⟩,u,v⟩ := step h
    first | exact ih u | exact ih v
  | @field xs x j mem t ih =>
    cases n <;> rw [clean] at h
    · contradiction
    obtain ⟨_,a,_⟩ := step h
    have u := allOk a mem
    cases x <;> first | exact ih u | cases t
  | branch mem _ ih =>
    cases n <;> rw [clean] at h
    · contradiction
    obtain ⟨_,_,u⟩ := step h
    obtain ⟨_,a,_⟩ := step u
    exact ih (allOk a mem)

theorem readyClean {n im r} (h : startFrame im n = .ok r) :
    ¬ ContainsType r.code ∧
    ∀ k b, SlotCode.mk k (some b) ∈ im.slots → ¬ ContainsType b := by
  obtain ⟨ins,_,_,_,body⟩ := initialized h
  unfold inspect at ins
  obtain ⟨_,slots,hb⟩ := step ins
  rw [body]
  constructor
  · apply cleanSound (n := n)
    cases z : clean n im.body <;> rw [z] at hb <;> cases hb
  · intro k b mem
    have u := allOk slots mem
    change (clean n b).mapError (Failure.port k) = .ok () at u
    apply cleanSound (n := n)
    cases z : clean n b <;> rw [z] at u <;> cases u
end Yuta.K95.Preflight
