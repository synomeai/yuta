import Transfer
import LiveTests
namespace Arena.Transfer.Tests
open UK2 Yuta.Memory Generate Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests

def off := Expr.intro "Bit" 0 []
def onBit := Expr.intro "Bit" 1 []
def twice (ty v body : Expr) :=
  Expr.split (.pack (.sigma reuse .index ty A) v U) pair (.pack pair body body)
def inner := Expr.sigma linear .index bit A
def twiceSplit := twice inner (.pack inner off U)
  (.split (.var 1) bit (invert (.var 1)))
def twiceCall := twice (.pi .many .index A bit) (.lam .many .index A off)
  (.app (.var 1) U)
def oneCall := Expr.split
  (.pack (.sigma linear .index (.pi .once linear bit bit) A)
    (.lam .once linear bit (invert (.var 0))) U) pair
  (.pack pair (.app (.var 1) off) off)
def unused := usingBit pair (.pack pair onBit onBit)

def compareRuns (dk : Option Surface.Kernel) (x ty : Expr) (passes := 0) := do
  let k ← dk
  let (s,v) ← Live.execute k x ty 8192 passes
  let (t,u) ← Transfer.execute k x ty 8192 passes
  return (s.next,s.rows.map Prod.fst,t.rows.map Prod.fst,v,u)


-- The caller still has operands. Inspect the exact dispatch boundary.
def snapshot (x ty : Expr) (n : Nat) := do
  let k ← bitD
  let r ← Residual.compile k x ty 0
  let p := r.lower.program
  let f ← Transfer.loop p.blocks ⟨(⟨0,[]⟩,[]),[],p.entry⟩ n
  return (f.code.head?,f.store.1.rows.map Prod.fst,f.store.2,Model.vals f.stack)

#guard match snapshot oneCall pair 6, snapshot oneCall pair 7 with
  | some (some .app,[3,2,0],[],.ptr 0 :: _), some (_, [3,2],[],.ptr 3 :: _) => true
  | _,_ => false

#guard match snapshot unused pair 6, snapshot unused pair 7 with
  | some (some (.drop 1),[4,3,2,0],[],_), some (none,[4,3,2],[],_) => true
  | _,_ => false

-- A copied pair has a linear field. Opening the pair borrows that field.
#guard match snapshot twiceSplit pair 5, snapshot twiceSplit pair 6 with
  | some (some (.split ..),[1,0],[1],_), some (_,[1,0],marks,[.ptr 0,.ptr 1]) =>
    marks.contains 0 && marks.contains 1
  | _,_ => false

#guard compareRuns bitD oneCall pair ==
  some (6,[5,4,3,2,0],[5,4,2],.ptr 5,.ptr 5)
#guard compareRuns bitD unused pair ==
  some (5,[4,3,2,0],[4,3,2],.ptr 4,.ptr 4)
#guard compareRuns natD stale tyN ==
  some (5,[4,3,2,0],[4,3,0],.ptr 4,.ptr 4)
#guard compareRuns mixedK (mix 2) mixTy 1 ==
  some (11,[10,9,8,7,6,5,0],[10,9,0],.ptr 10,.ptr 10)

#guard [0,1,2,5,16,32].all fun n => Id.run do
  let some (total,old,rows,v,u) := compareRuns natD (.pack tyN (foldN n) z) tyN 1 | return false
  return total == 3*n+4 && old.length == 2*n+3 && rows == [total-1,total-2,0] && v == u

def twoBits (x : Expr) (tag : Nat) := Id.run do
  let some k := bitD | return false
  let some (s,.ptr i) := Transfer.execute k x pair 256 0 | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr l,.ptr r] := Model.vals fs | return false
  return [l,r].all fun j => match Pop.get s.rows j with
    | some (.node _ t,[]) => t == tag
    | _ => false

#guard twoBits twiceCall 0
#guard twoBits twiceSplit 1
#guard twoBits unused 1

-- Two calls returning the same reusable capture.
def twiceCapture := usingBit pair
  (twice (.pi .many .index A bit) (.lam .many .index A (.var 2)) (.app (.var 1) U))
#guard twoBits twiceCapture 0

-- The real rule retains the first Bit for the continuation.
#guard Id.run do
  let some k := bitD | return false
  let some (s,.ptr 3) := Transfer.execute k aliasTerm pair 128 | return false
  let [(3,.pair,fs),(2,.node _ 1,[]),(0,.node _ 0,[])] := s.rows | return false
  return Model.vals fs == [.ptr 0,.ptr 2]


#guard Id.run do
  let some k := bitD | return false
  let t := usingBit (.pi .once .index A bit) (.lam .once .index A (.var 2))
  let some (s,.ptr 2) := Transfer.execute k t (.pi .once .index A bit) 64 | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]

#guard modes.all fun m => Id.run do
  let some (s,.ptr 0) := Transfer.execute d (pairV m) (pairTy m) 32 | return false
  let [(0,.pair,fs)] := s.rows | return false
  return fs == (if m.live then [⟨m,.unit⟩] else []) ++ [⟨linear,.unit⟩]

#guard (Transfer.execute d (.lam .once linear A U) (.pi .once linear A A) 16).isNone
#guard (Transfer.execute d U A 0).isNone

-- Without the distinction between a move and a copy, the second
-- application/split attempts to read an already removed row.
def unconditional : Pop.Cut := fun code stack s =>
  match code,stack with
  | .app :: _,⟨_,.ptr i⟩::_ | .split .. :: _,⟨_,.ptr i⟩::_ => Live.release s i
  | _,_ => s

#guard [twiceCall,twiceSplit].all fun x => Id.run do
  let some k := bitD | return false
  let some r := Residual.compile k x pair 0 | return false
  let p := r.lower.program
  return (Transfer.evaluate p 256).isSome && (Pop.evaluateWith unconditional p 256).isNone

end Arena.Transfer.Tests
