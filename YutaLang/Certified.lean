import YutaLang.Rows

namespace YutaLang.Rows
open YutaRun.Direct YutaRun.Direct.Elim YutaRun.Meaning
private abbrev V := YutaRun.Value

-- The payload budget is fixed independently of the remaining recursive depth,
-- just as in Rows.basic. Keep the full nominal key even for identical layouts.
def pay (k : Key) (b : Nat) (v : V) :=
  match k.arg with
  | none => false
  | some a => accepts a.decl (fun _ => false) b v

structure Seal (k : Key) (b : Nat) where
  val : V
  height : Nat
  exactAt : ∀ n, accepts k.root.decl (pay k b) n val = true ↔ height ≤ n

variable {k : Key} {b : Nat}

def Seal.packet (s : Seal k b) (plain : k.root.envelope = none) : E (Packet k) :=
  if h : s.height ≤ b then
    have sound : ∀ x, pay k b x = true → k.payload x := by
      intro x
      unfold pay Key.payload
      cases k.arg with
      | none => simp
      | some a => exact accepts_sound (fun _ e => Bool.false_ne_true e) b x
    .ok ⟨s.val,.plain plain (accepts_sound sound b s.val ((s.exactAt b).mpr h))⟩
  else .error "depth exceeded"

theorem Seal.same (s : Seal k b) (p : k.root.envelope = none) :
    (s.packet p).isOk = accepts k.root.decl (pay k b) b s.val := by
  unfold Seal.packet
  split
  · exact ((s.exactAt b).mpr ‹_›).symm
  · exact (Bool.eq_false_iff.mpr (mt (s.exactAt b).mp ‹_›)).symm

theorem Seal.full (s : Seal k b) (p : k.root.envelope = none) :
    (s.packet p).isOk = (certify k b s.val).isOk := by
  rw [s.same p, certify_plain k b s.val p]
  rfl

inductive Piece (k : Key) (b : Nat) where
  | child (s : Seal k b)
  | param (x : V)

def okAt (k : Key) (b n : Nat) : YutaRun.Direct.Field × V → Bool
  | (.param,x) => pay k b x && live x
  | (.child,x) => accepts k.root.decl (pay k b) n x

structure Parts (k : Key) (b : Nat) (fs : List YutaRun.Direct.Field) where
  vs : List V
  height : Nat
  len : vs.length = fs.length
  spec : ∀ n, ((fs.zip vs).all (okAt k b n) = true ↔ height ≤ n)

def combine : (fs : List YutaRun.Direct.Field) → List (Piece k b) → E (Parts k b fs)
  | [],[] => .ok ⟨[],0,rfl,by simp⟩
  | .child::fs,.child s::rest => do
    let t ← combine fs rest
    .ok ⟨s.val::t.vs,max s.height t.height,by simp [t.len],by
      intro n
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true,t.spec,Nat.max_le]
      exact and_congr (s.exactAt n) Iff.rfl⟩
  | .param::fs,.param x::rest => do
    if h : (pay k b x && live x) then
      let t ← combine fs rest
      return ⟨x::t.vs,t.height,by simp [t.len],by
        intro n
        have good : okAt k b n (.param,x) = true := h
        simp [good,t.spec]⟩
    else throw "invalid payload"
  | _,_ => .error "wrong field role or count"

def enclose (j : Tag k.root.decl) (pieces : List (Piece k b)) : E (Seal k b) := do
  let a ← combine (row k.root.decl j) pieces
  return ⟨node k.root.decl j a.vs,a.height+1,by
    intro n
    cases n with
    | zero => simp [accepts]
    | succ n =>
      rw [accepts,unpackNode j a.vs a.len]
      exact (a.spec n).trans Nat.succ_le_succ_iff.symm⟩

-- Transport is conservative: keys include owner, constructor order and parameter.
def Seal.move (dst : Key) (s : Seal k b) : E (Seal dst b) :=
  if h : k = dst then .ok (h ▸ s) else .error "incompatible family"

-- A bare Packet need not satisfy any particular budget, so the boundary
-- accepts raw values or a matching depth witness, never a bare Packet.
inductive Input (n : Nat) where
  | raw (v : YutaRun.Value)
  | checked (key : Key) (s : Seal key n)

private def inputsAt (o : String) (n : Nat) : (as' : List Atom) → List (Input n) →
    E {xs : List YutaRun.Value // Fits o as' xs}
  | [],[] => .ok ⟨[],.nil⟩
  | a::as',x::xs => do
    let k := a.asKey o
    let p ← match x with
      | .raw v => certify k n v
      | .checked _ s => do
        if h : k.root.envelope = none then
          (← s.move k).packet h
        else throw "expected plain certified field"
    let t ← inputsAt o n as' xs
    return ⟨p.val::t.val,.cons p.property t.property⟩
  | _,_ => .error "field count mismatch"

def groupAt {n : Nat} (k : Key) (j : Tag k.root.decl) (xs : List (Input n)) :
    E (Packet k) := do
  match h : k.root.envelope with
  | none => throw "expected envelope"
  | some rows =>
    match e : rows[j.val]? with
    | none => throw "missing field types"
    | some fields =>
      let t ← inputsAt k.owner n fields xs
      if len : t.val.length = (row k.root.decl j).length then
        return ⟨node k.root.decl j t.val,.group (j := j) h rfl e len t.property⟩
      else throw "wrong arity"

end YutaLang.Rows
