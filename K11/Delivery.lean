import Lean.Data.Json
import K11.Linker

namespace Yuta.K11.Delivery
open Lean

-- Complete source snapshots avoid an assumption about external identifiers.
-- A part lists its entire dependency closure, in declaration order.
structure Node where
  label : String
  needs : List String
  source : String
  deriving ToJson, FromJson, DecidableEq

structure Part where
  format : String
  inputs : List Node
  body : Node
  deriving ToJson, FromJson, DecidableEq

def version := "yuta-k11-source-1"

-- Installation order must extend every local order. Comparing full nodes
-- detects two versions of a common import even when their labels agree.
def aligned (prior : List Part) (p : Part) : Prop :=
  p.format = version ∧ p.body.label ∉ prior.map (·.body.label) ∧
  p.body.needs = p.inputs.map (·.label) ∧
  p.inputs = (prior.filter (fun q => p.body.needs.contains q.body.label)).map (·.body) ∧
  ∀ q ∈ prior, q.body.label ∈ p.body.needs → ∀ d ∈ q.inputs, d ∈ p.inputs

instance (prior : List Part) (p : Part) : Decidable (aligned prior p) := by
  unfold aligned
  infer_instance

theorem pinned {prior : List Part} {p : Part} (h : aligned prior p)
    {q : Part} (hq : q ∈ prior) (need : q.body.label ∈ p.body.needs) :
    q.body ∈ p.inputs ∧ ∀ d ∈ q.inputs, d ∈ p.inputs := by
  refine ⟨?_,h.2.2.2.2 q hq need⟩
  rw [h.2.2.2.1]
  exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by simpa using need⟩,rfl⟩

def verifyPart (prior : List Part) (p : Part) : Except String Unit := do
  if p.body.label.trimAscii.isEmpty then throw "empty part name"
  unless aligned prior p do throw s!"{p.body.label}: dependency snapshot or order mismatch"
  if p.body.label == "base" then
    unless prior.isEmpty do throw "base must be first"
    Linker.fragment p.body.source []
  else
    let base :: deps := p.inputs | throw "missing base"
    unless base.label == "base" do throw "base not declared"
    Linker.fragment base.source (deps.map (·.source) ++ [p.body.source])

def verifyAll (parts : List Part) : Except String Unit := do
  let mut prior := []
  for p in parts do
    verifyPart prior p
    prior := prior ++ [p]

def pack (label source : String) (deps : List Part) : Except String Part := do
  verifyAll deps
  let p : Part := ⟨version,deps.map (·.body),⟨label,deps.map (·.body.label),source⟩⟩
  verifyPart deps p
  return p

-- A structural, version-specific representation of projected K7 code.
inductive Wire
  | slot (i : Nat)
  | lam (b : Wire)
  | app (f x : Wire)
  | empty
  | first (x : Wire)
  | second (y : Wire)
  | both (x y : Wire)
  | split (p b : Wire)
  deriving ToJson, FromJson, DecidableEq

def encode : K7.Code → Wire
  | .var i => .slot i
  | .lam b => .lam (encode b)
  | .app f x => .app (encode f) (encode x)
  | .pack none none => .empty
  | .pack (some x) none => .first (encode x)
  | .pack none (some y) => .second (encode y)
  | .pack (some x) (some y) => .both (encode x) (encode y)
  | .split p b => .split (encode p) (encode b)

def decode : Wire → K7.Code
  | .slot i => .var i
  | .lam b => .lam (decode b)
  | .app f x => .app (decode f) (decode x)
  | .empty => .pack none none
  | .first x => .pack (some (decode x)) none
  | .second y => .pack none (some (decode y))
  | .both x y => .pack (some (decode x)) (some (decode y))
  | .split p b => .split (decode p) (decode b)

theorem roundTrip (c : K7.Code) : decode (encode c) = c := by
  fun_induction encode c <;> simp_all [decode]

-- Policy comes from the consumer, never from an image.
structure Policy where
  foundation : String
  entry : String
  required : List Linker.Goal

structure Image where
  format : String
  entry : String
  required : List Linker.Goal
  nodes : List Node
  code : Wire
  deriving ToJson, FromJson, DecidableEq

def rebuild (policy : Policy) (parts : List Part) : Except String Linker.Artifact := do
  let base :: rest := parts | throw "empty installation"
  unless base.body.label == "base" && base.body.source == policy.foundation do
    throw "foundation differs from consumer policy"
  verifyAll parts
  let link ← Linker.prepare policy.foundation policy.entry policy.required
  link (String.intercalate "\n" (rest.map (·.body.source)))

def describe (p : Policy) (parts : List Part) (a : Linker.Artifact) : Image :=
  ⟨version,p.entry,p.required,parts.map (·.body),encode a.code⟩

def issue (p : Policy) (parts : List Part) : Except String Image :=
  describe p parts <$> rebuild p parts

-- Return only the locally regenerated artifact. No executable from the wire
-- is admitted on the strength of a producer's success flag.
def receive (p : Policy) (parts : List Part) (image : Image) : Except String Linker.Artifact :=
  match rebuild p parts with
  | .error msg => .error msg
  | .ok a => if image = describe p parts a then .ok a else .error "image mismatch"

theorem accepted {p : Policy} {parts : List Part} {image : Image} {a : Linker.Artifact}
    (h : receive p parts image = .ok a) :
    rebuild p parts = .ok a ∧ image = describe p parts a ∧
    K10.Z.executable a.term = some (decode image.code) := by
  cases e : rebuild p parts with
  | error msg => simp [receive,e] at h
  | ok u =>
    by_cases eq : image = describe p parts u
    · simp [receive,e,eq] at h
      subst u
      exact ⟨rfl,eq,by rw [eq]; simpa [describe,roundTrip] using a.projected⟩
    · simp [receive,e,eq] at h

theorem sameImage {p q : Policy} {xs ys : List Part} {i : Image} {a b : Linker.Artifact}
    (h : receive p xs i = .ok a) (k : receive q ys i = .ok b) :
    p.entry = q.entry ∧ p.required = q.required ∧
    xs.map Part.body = ys.map Part.body ∧ a.code = b.code := by
  have e := (accepted h).2.1.symm.trans (accepted k).2.1
  refine ⟨congrArg Image.entry e, congrArg Image.required e, congrArg Image.nodes e, ?_⟩
  have c := congrArg (fun z : Image => decode z.code) e
  simpa [describe, roundTrip] using c

theorem reissue {p : Policy} {parts : List Part} {a : Linker.Artifact}
    (h : rebuild p parts = .ok a) :
    receive p parts (describe p parts a) = .ok a := by simp [receive,h]

end Yuta.K11.Delivery
