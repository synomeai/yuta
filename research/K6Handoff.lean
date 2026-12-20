import research.K6Binding

namespace Research.K6.Handoff
open Yuta.K2 Yuta.K2.Conv Yuta.K2.Conv.Strategy Encoded Linked K5 Ownership

-- The host supplies an opaque length and an opaque handle. No allocator
-- or second handle is in the consumer's environment.
def direct : Term 4 := Encoded.split
def viaRelay : Term 4 :=
  .app (.app (wk (wk (relay .linear))) (.var 1)) (.var 0)

def checked (t : Term 4) := (verify 12 (consumerCtx .linear) t (.var 1)).isSome

-- Two live input slots, in de Bruijn order. A lambda makes a reference a
-- value for strictStep. Its body never evaluates during this protocol.
def refSlot (i : Fin 2) : Code 2 := .lam (.var i.succ)
def collect : Code 2 := .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1))))

-- Same strict steps as strictRun, with the input slots left open.
def strictOpen : Nat → Code 2 → Option (Code 2)
  | 0, t => if (strictStep t).isNone then some t else none
  | f+1, t => match strictStep t with
    | none => some t
    | some u => strictOpen f u

def evaluate (s : Policy) (t : Term 4) : Option (Code 2) := do
  guard (checked t)
  let p ← generate s 12 (fields .linear) (pack .linear)
  let c ← generate s 12 (consumerCtx .linear) t
  let packed := p.replace (fun i => refSlot i)
  let body := c.replace (fun i => if i.val == 0 then collect else packed)
  match s with
  | .name => Code.run 16 body
  | .value => strictOpen 16 body

-- Decode the two returned references, never an operation.
abbrev Refs := Fin 2 × Fin 2
def decode : Code 2 → Option Refs
  | .lam (.app (.app (.var k) (.lam (.var i))) (.lam (.var j))) =>
    if k.val = 0 ∧ i.val ≥ 2 ∧ j.val ≥ 2 then
      some (if i.val = 2 then 0 else 1, if j.val = 2 then 0 else 1)
    else none
  | _ => none

def route (s : Policy) (t : Term 4) := (evaluate s t).bind decode

theorem directOK (s : Policy) : route s direct = some (1,0) := by cases s <;> rfl
theorem relayOK (s : Policy) : route s viaRelay = some (1,0) := by cases s <;> rfl

-- Preflight the pure symbolic consumer before acquisition. References are
-- local to this call. A consumer never supplies the table or the handler.
structure Receiver (s : Policy) (t : Term 4) where
  refs : Refs
  generated : route s t = some refs
  exactSlots : refs = (1,0)

def prepare (s : Policy) (t : Term 4) : Option (Receiver s t) :=
  match h : route s t with
  | none => none
  | some r => if e : r = (1,0) then some ⟨r,h,e⟩ else none

inductive Field where
  | length (n : Nat)
  | right (h : Handle)

def table (n : Nat) (h : Handle) (i : Fin 2) : Field :=
  if i.val = 0 then .right h else .length n

def resolve (r : Refs) (env : Fin 2 → Field) : Option (Nat × Handle) :=
  match env r.1, env r.2 with
  | .length n, .right h => some (n,h)
  | _, _ => none

-- Retain the outstanding packet on any dynamic fault.
inductive Result where
  | done (output : Output)
  | fault (outstanding : Packet 2)

def discharge (b : Provider) (a : Packet 2) (n : Nat)
    (reply : Option (Nat × Handle)) : Result := Id.run do
  let some (m,h) := reply | return .fault a
  if m ≠ n ∨ (a.heap h.addr).value ≠ some m then return .fault a
  let some out := dropHead b a h | return .fault a
  return .done ([.alloc b h.addr n (some h),.free b h],out)

variable {s : Policy} {t : Term 4} {b : Provider} {g : Goal}

def run (binding : Binding g b) (c : Receiver s t) (a : Packet 1) (p n : Nat) : Result :=
  match request binding.entry a p n with
  | .denied old => .done ([.alloc binding.entry p n none],old)
  | .granted d =>
    discharge binding.entry d n (resolve c.refs (table n (d.slots 0)))

theorem returned (c : Receiver s t) {d : Packet 2} {p : Nat} (q : Buffer.Parcel d p) :
    resolve c.refs (table q.1 (d.slots 0)) = some (q.1,d.slots 0) := by
  rw [c.exactSlots]; rfl

theorem agrees (binding : Binding g b) (c : Receiver s t)
    {a : Packet 1} {f} (valid : Backed (ctx 0) a f) (p n : Nat) :
    ∃ o, run binding c a p n = .done o ∧ exec b id (scratch p n) a = some o := by
  have law : Laws g b := binding.selected ▸ binding.laws
  have post := grantOK valid (A := slotTy) (S := .univ 1)
    (Conv.sound (fuel := 8) rfl) (Path.refl (a := .univ 1)) p n
  rw [run,binding.selected,scratch,exec]
  simp only [id]
  cases e : request b a p n with
  | denied old => exact ⟨_,rfl,rfl⟩
  | granted d =>
    have eq := law.alloc a p n
    rw [e] at eq
    rcases eq with eq|⟨_,eq⟩
    · rw [← eq] at post
      obtain ⟨ok,head,_,size,_⟩ := post
      have loc : (d.slots 0).addr = p := by rw [head]
      have rel := law.release ok
      refine ⟨([.alloc b p n (some (d.slots 0)),.free b (d.slots 0)],pop d),?_,?_⟩
      · rw [c.exactSlots]
        change discharge b d n (some (n,d.slots 0)) = _
        simp [discharge,loc,size,rel]
      · simp [exec,recordEvent,rel]
    · contradiction

theorem swap (binding : Binding g b) (left : Receiver s t)
    {s' : Policy} {t' : Term 4} (right : Receiver s' t')
    {a : Packet 1} {f} (valid : Backed (ctx 0) a f) (p n : Nat) :
    run binding left a p n = run binding right a p n := by
  obtain ⟨_,l,el⟩ := agrees binding left valid p n
  obtain ⟨_,r,er⟩ := agrees binding right valid p n
  rw [l,r,Option.some.inj (el.symm.trans er)]

theorem restores (binding : Binding g b) (c : Receiver s t)
    {a : Packet 1} {f} (valid : Backed (ctx 0) a f) (p n : Nat) :
    ∃ tr out, run binding c a p n = .done (tr,out) ∧
      Backed (ctx 0) out f ∧ out.slots 0 = a.slots 0 := by
  obtain ⟨o,done,eq⟩ := agrees binding c valid p n
  obtain ⟨tr,out,execOk,backed,old,_⟩ := safe binding id (scratch p n) valid
  rw [binding.selected] at execOk
  rw [Option.some.inj (eq.symm.trans execOk)] at done
  exact ⟨tr,out,done,backed,old⟩

theorem wrongHandle {a : Packet 2} {h : Handle} (ne : h ≠ a.slots 0) (m n : Nat) :
    discharge b a n (some (m,h)) = .fault a := by
  by_cases check : m ≠ n ∨ (a.heap h.addr).value ≠ some m
  · simp [discharge,check]
  · simp [discharge,check,dropHead,ne]

theorem parcelRun (binding : Binding .available b) (c : Receiver s t)
    {a : Packet 1} {f} (valid : Backed (ctx 0) a f) (p : Nat) {n}
    (bytes : Vector UInt8 n) (vacant : (a.heap p).value = none) :
    ∃ d : Packet 2, ∃ buf : Buffer.Owned d p n,
      request b a p n = .granted d ∧ buf.bytes = bytes ∧
      run binding c a p n = .done ([.alloc b p n (some (d.slots 0)),.free b (d.slots 0)],pop d) ∧
      (pop d).localRights p = none ∧ ((pop d).heap p).gen = (a.heap p).gen + 1 := by
  have law : Laws .available b := binding.selected ▸ binding.laws
  have post := Buffer.deliver law valid p bytes
  rw [run,binding.selected]
  cases e : request b a p n with
  | denied old =>
    rw [e] at post
    have busy := post.2
    simp [vacant] at busy
  | granted d =>
    rw [e] at post
    obtain ⟨buf,data,rel,_,gone,gen⟩ := post
    refine ⟨d,buf,rfl,data,?_,gone,gen⟩
    have response := returned c (d := d) (p := p) ⟨n,buf⟩
    change resolve c.refs (table n (d.slots 0)) = some (n,d.slots 0) at response
    simp [response,discharge,buf.head,buf.size,rel]

end Research.K6.Handoff
