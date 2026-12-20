import research.K6Evidence

namespace Research.K6.Native
open Linked Branch.Client

-- A standalone primitive dependent pair. Both components and the result can
-- live in the same universe. The motive may depend on the entire input.
universe u v
inductive Pair {A : Type u} (B : A → Type u) : Type u where
  | pack (x : A) (y : B x)

variable {A : Type u} {B : A → Type u}

def split (M : Pair B → Sort v) (k : ∀ x y, M (.pack x y)) (p : Pair B) : M p :=
  match p with
  | .pack x y => k x y

theorem beta (M : Pair B → Sort v) (k : ∀ x y, M (.pack x y)) (x : A) (y : B x) :
    split M k (.pack x y) = k x y := rfl

def repack := split (fun _ : Pair B => Pair B) Pair.pack
theorem eta (p : Pair B) : repack p = p := by cases p; rfl

def reindex {C : Type u} {D : C → Type u} (f : A → C) (g : ∀ x, B x → D (f x)) :
    Pair B → Pair D := split (fun _ => Pair D) (fun x y => .pack (f x) (g x y))

theorem compose {C E : Type u} {D : C → Type u} {F : E → Type u}
    (f : A → C) (g : ∀ x, B x → D (f x)) (j : C → E) (k : ∀ z, D z → F (j z))
    (p : Pair B) : reindex j k (reindex f g p) =
      reindex (j ∘ f) (fun x y => k (f x) (g x y)) p := by cases p; rfl

-- One linear register. Opening moves the components into the register;
-- both components must still be present for a subsequent pack.
inductive Phase where
  | sealed | fields
  deriving DecidableEq

inductive Op where
  | pack | split
  deriving DecidableEq

inductive Register (B : A → Type u) : Phase → Type u where
  | sealed (p : Pair B) : Register B .sealed
  | fields (x : A) (y : B x) : Register B .fields

def Register.value {s} : Register B s → Pair B
  | .sealed p => p
  | .fields x y => .pack x y

def step : Phase → Op → Option Phase
  | .sealed, .split => some .fields
  | .fields, .pack => some .sealed
  | _, _ => none

def check (s : Phase) : List Op → Option Phase
  | [] => some s
  | o :: os => (step s o).bind fun q => check q os

def execute {s : Phase} (r : Register B s) : List Op → Option (Σ q, Register B q)
  | [] => some ⟨s,r⟩
  | o :: os =>
    match r, o with
    | .sealed (.pack x y), .split => execute (.fields x y) os
    | .fields x y, .pack => execute (.sealed (.pack x y)) os
    | _, _ => none

theorem preservation {s q : Phase} (r : Register B s) (os : List Op)
    (ok : check s os = some q) :
    ∃ out : Register B q, execute r os = some ⟨q,out⟩ ∧ out.value = r.value := by
  induction os generalizing s with
  | nil => simp [check] at ok; subst q; exact ⟨r,rfl,rfl⟩
  | cons o os ih =>
    cases r with
    | sealed p =>
      cases p with
      | pack x y =>
        cases o with
        | pack => contradiction
        | split => exact ih (.fields x y) ok
    | fields x y =>
      cases o with
      | pack => exact ih (.sealed (.pack x y)) ok
      | split => contradiction

-- Erase the pack/split instructions for a consumer insensitive to layout.
theorem eraseSteps {s q : Phase} (r : Register B s) (os : List Op)
    (ok : check s os = some q) (observe : Pair B → Observation) :
    (execute r os).map (fun out => observe out.2.value) = some (observe r.value) := by
  obtain ⟨out,e,v⟩ := preservation r os ok
  rw [e]; simp [v]

abbrev Payload (d : Packet 2) (p : Nat) := Pair (Buffer.Owned d p)
def observe {d p} : Payload d p → Observation :=
  split (fun _ => Observation) (fun _ buf => Evidence.read buf.bytes)

theorem agrees {d p n} (buf : Buffer.Owned d p n) :
    observe (repack (.pack n buf)) = expectedByte buf.bytes := Evidence.expected _

-- A genuinely dependent result. Its vector length is the first field
-- of the original pair, without re-running an acquisition.
def length {d p} : Payload d p → Nat :=
  split (fun _ => Nat) (fun n _ => n)
def contents {d p} (q : Payload d p) : Vector UInt8 (length q) :=
  split (fun r : Payload d p => Vector UInt8 (length r)) (fun _ buf => buf.bytes) q

open K5 Handoff
def finish (b : Provider) {d p} (q : Payload d p) :=
  split (fun _ : Payload d p => Observation × Result)
    (fun n buf => (Evidence.read buf.bytes,discharge b d n (some (n,d.slots 0)))) q

theorem finishSteps {d p} (b : Provider) (q : Payload d p) (os : List Op)
    (ok : check .sealed os = some .sealed) :
    (execute (.sealed q) os).map (fun x => finish b x.2.value) = some (finish b q) := by
  obtain ⟨out,e,v⟩ := preservation (.sealed q) os ok
  rw [e]; change some (finish b out.value) = _; rw [v]; rfl

-- Compare with any preflighted five-constructor receiver on a valid
-- packet. Both paths use the same K5 release operation.
theorem sameReceiver {d : Packet 2} {p n f} (b : Provider)
    {s t} (c : Receiver s t) (valid : Backed (ctx 1) d f)
    (buf : Buffer.Owned d p n) :
    Evidence.openReply b d c.refs buf.bytes.toArray =
      some (finish b (repack (.pack n buf))) := by
  have here : (d.heap (d.slots 0).addr).value = some n := by rw [buf.head]; exact buf.size
  have live : Evidence.Current d (d.slots 0) n :=
    ⟨rfl,valid.holds 0,(Ownership.current valid.valid (valid.holds 0)).1,here⟩
  have fields : resolve (1,0) (table n (d.slots 0)) = some (n,d.slots 0) := rfl
  rw [c.exactSlots]
  simp [Evidence.openReply,here,fields,live,finish,split,eta]
  <;> rfl

end Research.K6.Native
