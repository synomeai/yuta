import YutaRun.Machine
import YutaLang.Resolve

namespace YutaRun
open YutaCore YutaUsage

def contract := include_str "../Examples/A6/Buffer.yuta"

structure Program where
  edit : Code
  yes : Code
  no : Code
  deriving Repr

private def reply (ds : YutaLang.Defs) (x : String) : E Code := do
  let some t := ds.lookup x | throw "missing reply"
  let some ty := ds.lookup "Reply" | throw "missing Reply"
  let p ← (YutaCheck.check 16 .nil t ty).mapError reprStr
  let some c := emit p | throw "reply not executable"
  return c

-- The receiver fixes the contract and entry. No code from the wire is evaluated.
def build (impl proof : String) : E Program := do
  let [.provider i] ← YutaLang.parse impl | throw "expected one implementation"
  let [.provider p] ← YutaLang.parse proof | throw "expected one proof"
  unless i.role == .impl && p.role == .proof do throw "wrong provider roles"
  let pkg ← YutaLang.load 16 ((← YutaLang.parse contract) ++ [.provider i,.provider p]) "Store"
  let out ← YutaLang.assemble 16 pkg ["Impl.Write","Proof.Guarantees"]
  let some (.pair op .absent) := emit out.plan | throw "invalid edit entry"
  return ⟨op,← reply pkg.spec.defs "Granted",← reply pkg.spec.defs "Denied"⟩

structure Ticket where
  world : Nat
  key : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure Cells where
  left : UInt8
  right : UInt8
  deriving DecidableEq, Repr

structure Receipt where
  spare : UInt8
  cells : Cells
  deriving DecidableEq, Repr

def expected (grant : Bool) (v : UInt8) (s : Cells) : Receipt :=
  if grant then ⟨s.left,v,s.right⟩ else ⟨v,s⟩

def execute (p : Program) (grant : Bool) (v : UInt8) (s : Cells) (fuel := 128) :
    E {result // result = expected grant v s} := do
  let replyCode := if grant then p.yes else p.no
  let call := [Code.absent,.absent,replyCode,.absent,.slot 0,.slot 1].foldl Code.app p.edit
  let args := [Value.atom .request v,.pair (.atom .left s.left) (.atom .right s.right)]
  let .pair .absent (.pair (.atom spare a) (.pair (.atom l b) (.atom r c))) ← eval fuel args call
    | throw "wrong result shape"
  let sources := if grant then (Origin.left, Origin.request) else (.request,.left)
  unless (spare,l) == sources && r == .right do throw "wrong cell provenance"
  let got : Receipt := ⟨a,b,c⟩
  if h : got = expected grant v s then return ⟨got,h⟩
  throw "unexpected receipt"

structure Store where
  tag : Ticket
  cells : Cells
  deriving DecidableEq, Repr

-- Host policy rotates its external epoch on commit, independently of the
-- erased, intra-call ticket. Denial returns the same live allocation.
def target (before : Store) (grant : Bool) (v : UInt8) : Store :=
  if grant then
    ⟨{before.tag with generation := before.tag.generation + 1},v,before.cells.right⟩
  else before

def observe (before : Store) (requested : Ticket) (grant : Bool) (v : UInt8)
    (actual : Store) : E {s // requested = before.tag ∧ s = target before grant v} := do
  if auth : requested = before.tag then
    if h : actual = target before grant v then return ⟨actual,auth,h⟩
    if grant && actual == before then throw "missing write"
    throw "write observation mismatch"
  throw "wrong world, key or generation"

theorem verified {before : Store} {ticket : Ticket} {grant : Bool} {v : UInt8}
    {actual : Store} {s} (h : observe before ticket grant v actual = .ok s) :
    ticket = before.tag ∧ actual = target before grant v := by
  unfold observe at h
  split at h
  · split at h
    · exact ⟨by assumption,by assumption⟩
    · split at h <;> contradiction
  · contradiction

end YutaRun
