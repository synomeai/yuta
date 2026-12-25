import research.UK35.Bridge
import YutaLang.Rows

/-! Experiment only: a Lean traversal calling the Stage that the old kernel
    emits for a verified source. The fixture fixes the layouts; it is not a generic linker. -/
namespace B50Replay
open YutaRun.Direct.Elim YutaLang YutaLang.Rows YutaRun.Direct YutaRun

def general := include_str "../Examples/B50/Spec.yuta"
def split := include_str "../Examples/B50/Cases.yuta"
def direct := include_str "../Examples/B50/Impl.yuta"
def byBit := include_str "../Examples/B50/Split.yuta"
def proof := include_str "../Examples/B50/Proof.yuta"
def casesProof := include_str "../Examples/B50/CasesProof.yuta"

def getStage (s i p : String) : Except String Stage := do
  let f := (← UK35.Bridge.verify s i (some p)).source.file
  lookup (← compileProject 256 f).library "join"

def make (d : Decl) (tag : Nat) (xs : List Value) : Except String Value := do
  if h : tag < d.shape.rows.length then return node d ⟨tag,h⟩ xs
  throw "missing tag"

inductive Tree where
  | empty
  | node (l : Tree) (x : Bool) (r : Tree)

  deriving BEq

def all : Nat → List Tree
  | 0 => [.empty]
  | n+1 => (List.finRange (n+1)).flatMap fun i =>
    (all i.val).flatMap fun l => [false,true].flatMap fun x =>
      (all (n-i.val)).map fun r => .node l x r
termination_by n => n
decreasing_by
  all_goals omega

def encode (s : Stage) : Tree → Except String Value
  | .empty => make s.cod.root.decl 0 []
  | .node l x r => do
    let some b := s.cod.arg | throw "missing label declaration"
    let v ← make b.decl x.toNat []
    make s.cod.root.decl 1 [← encode s l,v,← encode s r]

def visit (s : Stage) : Nat → Value → Except String Value
  | 0,_ => throw "depth"
  | n+1,v => do
    let (j,xs) ← unpack s.cod.root.decl v
    match j.val,xs with
    | 0,[] => return v
    | 1,[l,x,r] =>
      let arg ← make s.dom.root.decl 0 [← visit s n l,x,← visit s n r]
      let pkt ← certify s.dom 256 arg
      return (← s.call pkt 1).1.val
    | _,_ => throw "unexpected tree"

def decode (s : Stage) : Nat → Value → Except String Tree
  | 0,_ => throw "depth"
  | n+1,v => do
    let (j,xs) ← unpack s.cod.root.decl v
    match j.val,xs with
    | 0,[] => return .empty
    | 1,[l,x,r] =>
      let some b := s.cod.arg | throw "missing label"
      let (bit,[]) ← unpack b.decl x | throw "bad label"
      unless bit.val < 2 do throw "bad bit"
      return .node (← decode s n l) (bit.val == 1) (← decode s n r)
    | _,_ => throw "unexpected tree"

def expected : Tree → Tree
  | .empty => .empty
  | .node l x r => .node (expected r) x (expected l)

def test : Except String Nat := do
  let a ← getStage general direct proof
  let b ← getStage split byBit casesProof
  unless a.dom = b.dom ∧ a.cod = b.cod do throw "different declarations"
  let trees := (List.range 4).flatMap all
  for t in trees do
    let v ← encode a t
    let target := expected t
    for s in [a,b] do
      let w ← visit s 256 v
      unless (← decode s 256 w) == target do throw "not mirrored"
      for u in [a,b] do
        let back ← visit u 256 w
        unless (← decode u 256 back) == t do throw "not restored"
  return trees.length

#guard (match test with | .ok 51 => true | _ => false)
end B50Replay
