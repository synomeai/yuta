import research.K6Branch

namespace Research.K6.Evidence
open K5 Linked Handoff Branch.Client Yuta.K2 Yuta.K2.Conv.Strategy

-- Numeric bounds can be reused. A claim about the current allocation also
-- requires that the slot, address, generation and stored length agree.
def Current (d : Packet 2) (h : Handle) (n : Nat) :=
  h = d.slots 0 ∧ d.localRights h.addr = some h.gen ∧
  (d.heap h.addr).gen = h.gen ∧ (d.heap h.addr).value = some n

instance (d : Packet 2) (h : Handle) (n : Nat) : Decidable (Current d h n) := by
  unfold Current; infer_instance

theorem unique {d h h' n n'} (a : Current d h n) (b : Current d h' n') :
    h = h' ∧ n = n' := by
  have e := a.1.trans b.1.symm
  subst h'
  exact ⟨rfl,Option.some.inj (a.2.2.2.symm.trans b.2.2.2)⟩

def read {n : Nat} (bytes : Vector UInt8 n) : Observation :=
  if h : 0 < n then .byte (bytes[0]'h) else .skipped

-- The executable observation has no proof parameter.
def erased (bytes : Array UInt8) : Observation :=
  match bytes[0]? with
  | none => .skipped
  | some v => .byte v

theorem eraseRead {n} (v : Vector UInt8 n) : read v = erased v.toArray := by
  cases n with
  | zero => simp [read,erased]
  | succ n => simp [read,erased]

theorem expected {n} (v : Vector UInt8 n) : read v = expectedByte v := by
  cases n <;> simp [read,expectedByte]

-- The returned cell supplies the length. Failure retains the packet.
def openReply (b : Provider) (d : Packet 2) (refs : Refs) (bytes : Array UInt8) :
    Option (Observation × Result) := do
  let some n := (d.heap (d.slots 0).addr).value | return (.denied,.fault d)
  let some (k,h) := resolve refs (table n (d.slots 0)) | return (.denied,.fault d)
  if fit : bytes.size = k ∧ Current d h k then
    let v : Vector UInt8 k := ⟨bytes,fit.1⟩
    return (read v, discharge b d k (some (k,h)))
  else return (.denied,.fault d)

variable {b : Provider} {g : Goal} {s : Policy} {t : Term 4}

def execute (link : Binding g b) (c : Receiver s t) (a : Packet 1) (p : Nat)
    (bytes : Array UInt8) : Option (Observation × Result) :=
  match request link.entry a p bytes.size with
  | .denied old => some (.denied,.done ([.alloc link.entry p bytes.size none],old))
  | .granted d => openReply link.entry d c.refs bytes

theorem agrees (link : Binding g b) (c : Receiver s t)
    {a : Packet 1} {f} (valid : Backed (ctx 0) a f) (p : Nat) (bytes : Array UInt8) :
    execute link c a p bytes =
      Branch.Client.run link c readFirst a p (⟨bytes,rfl⟩ : Vector UInt8 bytes.size) := by
  rw [runRead]
  unfold execute Handoff.run
  rw [link.selected,c.exactSlots]
  have law : Laws g b := link.selected ▸ link.laws
  have post := grantOK valid (A := slotTy) (S := .univ 1)
    (Conv.sound (fuel := 8) rfl) (Path.refl (a := .univ 1)) p bytes.size
  cases e : request b a p bytes.size with
  | denied => rfl
  | granted d =>
    have eq := law.alloc a p bytes.size
    rw [e] at eq
    rcases eq with eq|⟨_,eq⟩
    · rw [← eq] at post
      obtain ⟨ok,head,_,size,_⟩ := post
      have here : (d.heap (d.slots 0).addr).value = some bytes.size := by rw [head]; exact size
      have live : Current d (d.slots 0) bytes.size :=
        ⟨rfl,ok.holds 0,(Ownership.current ok.valid (ok.holds 0)).1,here⟩
      have fields : resolve (1,0) (table bytes.size (d.slots 0)) =
          some (bytes.size,d.slots 0) := rfl
      simp [openReply,here,fields,live,expected]
    · contradiction

-- The K5 heap stores a length only. A payload store indexed by the complete
-- handle is a separate assumption for authentication of content.
abbrev Store := Handle → Option (Array UInt8)
def fetch (store : Store) (d : Packet 2) (h : Handle) : Option (Array UInt8) := do
  let bytes ← store h
  guard (Current d h bytes.size)
  return bytes

theorem fetchSound {store d h bytes} (got : fetch store d h = some bytes) :
    store h = some bytes ∧ Current d h bytes.size := by
  unfold fetch at got
  cases e : store h <;> simp [e,guard] at got
  split at got <;> first | contradiction | simp_all

theorem payloadUnique {store d h h' x y} (l : fetch store d h = some x)
    (r : fetch store d h' = some y) : x = y := by
  obtain ⟨a,b⟩ := fetchSound l
  obtain ⟨c,e⟩ := fetchSound r
  obtain ⟨rfl,_⟩ := unique b e
  exact Option.some.inj (a.symm.trans c)

def openErased (b : Provider) (d : Packet 2) (refs : Refs) (bytes : Array UInt8) :
    Option (Observation × Result) := do
  let some n := (d.heap (d.slots 0).addr).value | return (.denied,.fault d)
  let some (k,h) := resolve refs (table n (d.slots 0)) | return (.denied,.fault d)
  if bytes.size = k ∧ Current d h k then
    return (erased bytes, discharge b d k (some (k,h)))
  else return (.denied,.fault d)

theorem eraseReply (provider : Provider) (d : Packet 2) (refs : Refs) (bytes : Array UInt8) :
    openReply provider d refs bytes = openErased provider d refs bytes := by
  unfold openReply openErased
  cases (d.heap (d.slots 0).addr).value with
  | none => rfl
  | some n =>
    simp only
    cases resolve refs (table n (d.slots 0)) with
    | none => rfl
    | some pair =>
      obtain ⟨k,h⟩ := pair
      by_cases fit : bytes.size = k ∧ Current d h k
      · simp [fit,eraseRead]
      · simp [fit]

end Research.K6.Evidence
