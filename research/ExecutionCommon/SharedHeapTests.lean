import SharedHeap
import WeaveTests

namespace SharedHeap.Tests
open UK2 Yuta.Memory Arena.Pop

-- Two distinct inputs, one reusable pair and one private pair.
-- Their children are the same immutable values.
def box : Arena.Row := (.pair,[⟨linear,.ptr 0⟩,⟨linear,.ptr 1⟩])
def base : Store := ⟨4,[(3,box),(2,box),(1,.node "Bit" 1,[]),(0,.node "Bit" 0,[])]⟩
def blocks (_ : Bool) : Blocks := []
def copyPair (s : Store) (_ : Bool) := startAt s [⟨reuse,.ptr 2⟩]
  [.load 0,.split linear linear,.pack linear linear,.drop 1]

def shuffles : Nat → Nat → List (List Bool)
  | 0,n => [List.replicate n true]
  | n+1,0 => [List.replicate (n+1) false]
  | n+1,m+1 =>
    (shuffles n (m+1)).map (false :: ·) ++ (shuffles (n+1) m).map (true :: ·)

def joined (s : Store) (l r : Local) : Bool := Id.run do
  let pool := fun k : Bool => if k then r else l
  if address s.next false 4 == address s.next true 4 then return false
  if address s.next false 0 != address s.next true 0 then return false
  return [false,true].all fun k => Id.run do
    let ⟨_,⟨_,.ptr 4⟩::_,[]⟩ := pool k | return false
    let some (.pair,[⟨_,.ptr i⟩,⟨_,.ptr j⟩]) := lookup s pool (address s.next k 4) | return false
    let some (.node _ 0,[]) := lookup s pool (address s.next k i) | return false
    let some (.node _ 1,[]) := lookup s pool (address s.next k j) | return false
    return true

#guard (shuffles 4 4).length == 70
#guard (shuffles 4 4).all fun w => Id.run do
  let out := drive base blocks (copyPair base) w
  let some l := out false | return false
  let some r := out true | return false
  return joined base l r

-- A opens the private pair while B borrows the shared one. Free the shell
-- from the common store before B opens its input. Its children must survive.
def first (k : Bool) := if k then copyPair base k else
  startAt base [⟨linear,.ptr 3⟩] [.split linear linear,.pack linear linear]

def resumeAt (i : Nat) (w : List Bool) : Bool := Id.run do
  let mid := drive base blocks first [false,true]
  let some x := mid false | return false
  let some y := mid true | return false
  let s := Arena.Live.release base i
  if (Arena.Pop.get s.rows i).isSome then return false
  let out := drive s blocks (fun k => if k then y else x) w
  let some l := out false | return false
  let some r := out true | return false
  return joined s l r

#guard (shuffles 1 3).all (resumeAt 3)
#guard (shuffles 1 3).all fun w => !(resumeAt 2 w) && !(resumeAt 0 w) && !(resumeAt 1 w)

-- A dangling descendant may only be noticed during readback.
#guard (drive (Arena.Live.release base 2) blocks (copyPair base) [true,true] true).isNone


open Generate.Tests Arena.Flow.Tests Schedule.Tests

-- Exercise the ordinary checker and generated closures, blocks and recursion
-- with a nonempty input prefix reserving offsets 0..3.
def compiled (n : Nat) : Bool := Id.run do
  let some k := mixedK | return false
  let some x := input k (foldN n) nty | return false
  let some y := input k flipBit bit | return false
  let px := batch k [linear] [x]
  let py := batch k [linear] [y]
  let cut := Arena.Live.retire k.fams.sig
  let some nx := Weave.Tests.length? cut px (Weave.init px) 4096 | return false
  let some ny := Weave.Tests.length? cut py (Weave.init py) 4096 | return false
  let ids := (List.range (max nx ny)).flatMap fun i =>
    (if i < nx then [false] else []) ++ (if i < ny then [true] else [])
  let p := fun j : Bool => if j then py else px
  return [ids,ids.reverse].all fun w => Id.run do
    let out := drive base (fun j => (p j).blocks) (fun j => startAt base [] (p j).entry) w
    return [false,true].all fun j => Id.run do
      let some l := out j | return false
      return l.code.isEmpty && Weave.Tests.tag (view base l) == some j.toNat

#guard [0,1,5,16].all compiled

-- Compile two consumers of the same shared input. The context contains
-- only one reusable slot. This is a code generation fixture, not a typing proof.
open UK3 OneContext Schedule
def rho : Rho := [some ⟨reuse,.ptr 2⟩]
def useBox : Tree := .split linear linear (.var 0)
  (.pair linear linear (.cons (.var 1) (.cons (.var 0) .nil)))
def tasks (_ : Bool) : List Job := [⟨linear,U,some useBox,zero⟩]

#guard Id.run do
  let (bs,starts) := table rho tasks [false,true] []
  let pool := fun j => beginAt base (entry [] rho (tasks j) (starts j))
  let n := (pool false).code.length
  let alt := (List.replicate n [false,true]).flatten
  return [alt,alt.reverse].all fun w => Id.run do
    let out := drive base (fun _ => bs) pool w
    let some l := out false | return false
    let some r := out true | return false
    return joined base l r && l.stack.drop 1 == [⟨reuse,.ptr 2⟩] && r.stack.drop 1 == [⟨reuse,.ptr 2⟩]

end SharedHeap.Tests
