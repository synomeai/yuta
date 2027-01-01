import Yuta.Ownership_ExecutionFlow
import Tests.ExecutionArenaTests
namespace Arena.Flow.Tests
open Yuta.Term Yuta.Memory Generate Generate.Tests Arena.Tests

def both (k : Surface.Kernel) (t ty : Expr) := do
  let r ← Residual.compile k t ty
  let p := r.lower.program
  let (old,v) ← Pop.evaluate p 8192
  let (s,u) ← Pop.evaluateWith (retireTop k.fams.sig) p 8192
  return (old.next,old.rows.map Prod.fst,s.rows.map Prod.fst,v,u)

def wrap (n : Nat) := do
  let k ← natD
  let a := Expr.sigma linear linear nty nty
  both k (.pack a (foldN n) z) a

def usingBit (a body : Expr) :=
  Expr.split (.pack (.sigma reuse .index bit A) (.intro "Bit" 0 []) U) a body
def invert (x : Expr) := Expr.elim "Bit" [[],[]] (.lam .many .index bit bit)
  [.intro "Bit" 1 [],.intro "Bit" 0 []] x
def aliasTerm := usingBit pair (.pack pair (.var 1) (invert (.var 1)))
def mixedK := do
  let k ← bitD
  k.push (.data "N" false false ⟨[],[⟨[],[]⟩,⟨[.child linear []],[]⟩]⟩ none)
def mixTy := Expr.sigma linear linear nty bit
def mix (n : Nat) := usingBit mixTy (.pack mixTy (foldN n) (.var 1))

-- A dangerous variant which confuses linear stack mode with private type.
def blind : Pop.Cut := fun code stack s =>
  match code,stack,s.rows with
  | .elim .. :: _,⟨_,.ptr i⟩::_,(j,.node ..,_)::_ =>
      if i = j then ⟨s.next,Pop.pop i s.rows⟩ else s
  | _,_,_ => s

def failedAlias := do
  let k ← bitD
  let r ← Residual.compile k aliasTerm pair
  let (s,v) ← Pop.evaluateWith blind r.lower.program 128
  return (s.rows,v)
#guard match failedAlias with
  | some ([(3,.pair,fs),(2,.node _ 1,[])],.ptr 3) =>
      Model.vals fs == [.ptr 0,.ptr 2]
  | _ => false

-- The real rule retains the first Bit for the continuation.
#guard Id.run do
  let some k := bitD | return false
  let some (s,.ptr 3) := execute k aliasTerm pair 128 | return false
  let [(3,.pair,fs),(2,.node _ 1,[]),(0,.node _ 0,[])] := s.rows | return false
  return Model.vals fs == [.ptr 0,.ptr 2]

-- A reusable field and a private recursive computation in the same frame.
#guard mixedK.bind (fun k => both k (mix 2) mixTy) ==
  some (11,[10,9,8,7,6,5,4,3,2,0],[10,9,8,7,6,5,3,2,0],.ptr 10,.ptr 10)
#guard Id.run do
  let some k := mixedK | return false
  let some (s,.ptr 10) := execute k (mix 2) mixTy 1024 | return false
  let some (.pair,fs) := Pop.get s.rows 10 | return false
  let some (.node _ 0,[]) := Pop.get s.rows 9 | return false
  let some (.node _ 0,[]) := Pop.get s.rows 0 | return false
  return Model.vals fs == [.ptr 9,.ptr 0] && (Pop.get s.rows 4).isNone

#guard [1,2,5,16,32].all fun n => Id.run do
  let some (num,before,after,v,u) := wrap n | return false
  return num == 3*n+4 && before.length == after.length + 1 && v == u

#guard Id.run do
  let some k := bitD | return false
  let t := usingBit (.pi .once .index A bit) (.lam .once .index A (.var 2))
  let some (s,.ptr 2) := execute k t (.pi .once .index A bit) 64 | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]

#guard modes.all fun m => Id.run do
  let some (s,.ptr 0) := execute d (pairV m) (pairTy m) 32 | return false
  let [(0,.pair,fs)] := s.rows | return false
  return fs == (if m.live then [⟨m,.unit⟩] else []) ++ [⟨linear,.unit⟩]

#guard (execute d (.lam .once linear A U) (.pi .once linear A A) 16).isNone
#guard (execute d U A 0).isNone
end Arena.Flow.Tests
