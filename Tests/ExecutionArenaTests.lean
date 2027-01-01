import Yuta.Ownership_ExecutionPop
import Tests.ExecutionGenerateTests
namespace Arena.Tests
open Yuta.Term Yuta.Memory Generate Generate.Tests

def sample (m : YutaUsage.Grant) (body : Expr) (ty := bit) : Option Program := do
  let k ← bitD
  let pair := Expr.pack (.sigma m .index bit A) (.intro "Bit" 0 []) U
  let r ← generate k (.split pair ty body) ty
  return r.lower.program

def pair := Expr.sigma linear linear bit bit
def duplicate := sample reuse (.pack pair (.var 1) (.var 1)) pair
def closure := sample reuse (.lam .once .index A (.var 2)) (.pi .once .index A bit)
def applyCapture := sample reuse (.app (.lam .once .index A (.var 2)) U)

def stats (q : Option Program) := do
  let p ← q
  let dense ← evaluate p 4096
  let (s,v) ← Pop.evaluate p 4096
  return (s.next,dense.arena.length,s.rows.map Prod.fst,v)
def recP (n : Nat) : Option Program := do
  let k ← natD
  let r ← generate k (foldN n) nty
  return r.lower.program

def freshPair := sample reuse
  (.pack pair (.intro "Bit" 0 []) (.intro "Bit" 1 [])) pair

#guard stats (sample linear (.var 1)) == some (2,1,[0],.ptr 0)
#guard stats (sample reuse (.var 1)) == some (2,1,[0],.ptr 0)
#guard stats (sample reuse U A) == some (2,0,[],.unit)
#guard stats (sample reuse (.intro "Bit" 1 [])) == some (3,3,[2],.ptr 2)
#guard stats applyCapture == some (2,1,[0],.ptr 0)
#guard (sample linear (.pack pair (.var 1) (.var 1)) pair).isNone

-- Two aliases in one returned pair. Both refer to the original, still present.
#guard Id.run do
  let some p := duplicate | return false
  let some (s,.ptr 2) := Pop.evaluate p 64 | return false
  let [(2,.pair,fs),(0,.node _ 0,[])] := s.rows | return false
  return Yuta.Memory.Model.vals fs == [.ptr 0,.ptr 0] && (Pop.evaluate p 0).isNone

-- The captured pointer survives past the lexical scope.
#guard Id.run do
  let some p := closure | return false
  let some (s,.ptr 2) := Pop.evaluate p 64 | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]

-- Known retention: row zero survives below two freshly allocated children.
#guard stats freshPair == some (5,5,[4,3,2,0],.ptr 4)
#guard Id.run do
  let some p := freshPair | return false
  let some (s,.ptr 4) := Pop.evaluate p 64 | return false
  let some (.pair,fs) := Pop.get s.rows 4 | return false
  return (Yuta.Memory.Model.vals fs).all (· != .ptr 0)

#guard [0,1,2,5,16,32].all fun n => Id.run do
  let some p := recP n | return false
  let some (s,.ptr i) := Pop.evaluate p 4096 | return false
  let [(j,.node _ 0,[])] := s.rows | return false
  return i == j && s.next == 3*n+2

-- No new mode or mode filter is required.
#guard modes.all fun m => Id.run do
  let some r := generate d (pairV m) (pairTy m) | return false
  let some (s,.ptr 0) := Pop.evaluate r.lower.program 10 | return false
  let [(0,.pair,fs)] := s.rows | return false
  return fs == (if m.live then [⟨m,.unit⟩] else []) ++ [⟨linear,.unit⟩]

end Arena.Tests
