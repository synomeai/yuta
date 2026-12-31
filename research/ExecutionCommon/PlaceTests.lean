import ContextPlace

namespace ContextPlace.Tests
open UK2 Yuta.Memory Arena Arena.Pop YutaUsage

def base : Store := ⟨3,[(2,.node "B" 0,[]),(1,.pair,[]),(0,.node "B" 1,[])]⟩
def x : Slot := ⟨linear,.ptr 0⟩
def y : Slot := ⟨linear,.ptr 2⟩
def z : Slot := ⟨reuse,.ptr 0⟩

-- The proposed destination is occupied. Direct delivery must ignore it.
def same (i : CommonStep.Machine.Inputs) (op : Op) (args rest expected : Stack) : Bool := Id.run do
  let some f := deliver base 1 [[.unit]] i args (rest ++ [z]) [op,.swap] | return false
  return f.store.next == 3 && f.store.rows == base.rows && f.stack == expected ++ [z] &&
    (match op,f.code with
    | .split ..,[.swap] | .app,[.unit,.swap] | .elim ..,[.unit,.swap] => true
    | _,_ => false)

#guard same (.pack () reuse linear) (.split reuse linear) [x,y] [] [z,y]
#guard same (.lam .index 0 [reuse]) .app [x] [] [z]
#guard same (.lam linear 0 [reuse]) .app [x] [y] [y,z]
#guard same (.intro "D" 0 [.index,reuse,linear]) (.elim "D" [(0,2)]) [x,y] [] [z,y]
#guard (deliver base 1 [] (.pack () reuse linear) [x,y] [] []).isNone
#guard (deliver base 1 [] (.pack () reuse linear) [x] [] [.split reuse linear]).isNone
#guard Id.run do
  let some f := deliver (Live.release base 1) 1 [] (.pack () reuse linear) [x,y] [] [] | return false
  return f.store.rows.map Prod.fst == [1,2,0] && f.stack == [⟨linear,.ptr 1⟩] &&
    Pop.get f.store.rows 1 == some (.pair,[z,y])
end ContextPlace.Tests
