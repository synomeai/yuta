import Yuta.Surface.WasmMemory.MixedBank
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow

structure Image where
  w : Workers
  p : UnpackTable
  D : Schema
  env : Nat → Env
  keys : List String

def ctx (m : Image) (i : Nat) : Context := {m.w.ctx i with plan := ⟨[]⟩}

open Workers (Point Outcome)

inductive Action where
  | stop (out : Outcome)
  | go (pt : Point)
  | call (i : Nat) (s : State) (ds : List Nat) (l : List Task) (j : Nat) (vs : List Value)

def act (m : Image) (i : Nat) (s : State) : List Task → Action
  | .ins (.set d e)::l =>
    match setExp (ctx m i) s d e with
    | .ok t => .go (.run i t l)
    | .error why => .stop (.error why)
  | .join ds xs::l => .go (.run i (assign s ds (xs.map (eval s))) l)
  | .ins (.call ds j xs)::l => .call i s ds l j (xs.map (eval s))
  | .ins (.callPtr ds (.var r) xs)::l =>
    match request s r xs with
    | .ok q => .call i s ds l q.id q.args
    | .error why => .stop (.error why)
  | .ins (.switch w cs ds)::l =>
    let j := branch cs.length (eval s w).1
    match cs[j]? with
    | some (code,ys) => .go (.run i (arm (ctx m i).info s w j) (code.map Task.ins ++ .join ds ys::l))
    | none => .stop (.error (.trap s.heap))
  | [.last (.switch w cs)] =>
    let j := branch cs.length (eval s w).1
    match cs[j]? with
    | some b => .go (.run i (arm (ctx m i).info s w j) (tasks b))
    | none => .stop (.error (.trap s.heap))
  | [.last (.give xs)] => .stop (.ok (s.heap,xs.map (eval s)))
  | [.last (.again xs)] => .go (.enter i s.heap (xs.map (eval s)))
  | [.last (.call j xs)] => .go (.enter j s.heap (xs.map (eval s)))
  | [.last (.callPtr (.var r) xs)] =>
    match request s r xs with
    | .ok q => .go (.enter q.id s.heap q.args)
    | .error why => .stop (.error why)
  | _ => .stop (.error .unsupported)

def Follow (run : Point → Outcome → Prop) : Action → Outcome → Prop
  | .stop result, out => out = result
  | .go pt, out => run pt out
  | .call i s ds l j vs, out =>
    ∃ child, run (.enter j s.heap vs) child ∧
      match child with
      | .error why => out = .error why
      | .ok (h,ys) => run (.run i (resumeAt s ds h ys) l) out

-- The budget bounds depth on ordinary edges. A worker subtree must
-- account for the remaining budget with its own instruction counter.
def Eval (m : Image) : Nat → Point → Outcome → Prop
  | 0, _, out => out = .error .fuel
  | n+1, .run i s l, out => Follow (Eval m n) (act m i s l) out
  | n+1, .enter i h vs, out =>
    match m.w.fns[i]?.join with
    | none =>
      let b := m.w.body i
      Eval m n (.run i (Borrow.start b h vs) (tasks (b.code,b.last))) out
    | some _ => ∃ ev : Workers.Eval m.w m.p (.enter i h vs) out,
      Workers.cost ev ≤ n+1 ∧ (out = .error .fuel → Workers.cost ev = n+1)

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
