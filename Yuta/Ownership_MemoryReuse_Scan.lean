import Yuta.Ownership_MemoryReuse_Renew
namespace Yuta.Memory.Sized
open Model

/-- Stack-only operations may intervene between opening and rebuilding.
    A load of a reusable value would retain a reference, so stop there. -/
def shuffle (op : Op) (xs : List Slot) : Option (List Slot) :=
  match op with
  | .unit => some (⟨linear,.unit⟩ :: xs)
  | .swap => match xs with
    | x::y::zs => some (y::x::zs)
    | _ => none
  | .load i => match xs[i]? with
    | some x => if x.mode.runtime = .once then
        some (⟨linear,x.val⟩ :: xs.set i ⟨.index,tomb x.val⟩) else none
    | none => none
  | .bind m => match xs with
    | x::zs => if m.live then some (⟨m,x.val⟩::zs) else none
    | _ => none
  | _ => none

theorem shuffle_eq {op xs ys} (hit : shuffle op xs = some ys) (bs tail h) :
    Yuta.Memory.step (.active ⟨bs,op::tail,xs,h,[]⟩) =
      .active ⟨bs,tail,ys,h,[]⟩ := by
  cases op <;> simp only [shuffle] at hit <;> try contradiction
  case unit => cases hit; rfl
  case swap => split at hit <;> cases hit; rfl
  case load =>
    split at hit
    · rename_i x get
      split at hit
      · rename_i eq
        have ne : x.mode ≠ reuse := by intro e; rw [e] at eq; revert eq; decide
        cases hit
        simp [Yuta.Memory.step,Yuta.Memory.advance,Yuta.Memory.advanceWith,Yuta.Memory.execute,
          Yuta.Memory.executeWith,get,eq,ne,bind,Except.bind,pure,Except.pure]
      · contradiction
    · contradiction
  case bind =>
    split at hit
    · split at hit
      · rename_i on
        cases hit
        simp [Yuta.Memory.step,Yuta.Memory.advance,Yuta.Memory.advanceWith,Yuta.Memory.execute,
          Yuta.Memory.executeWith,on,bind,Except.bind,pure,Except.pure]
      · contradiction
    · contradiction

def creation : Op → Option (Kind × List YutaUsage.Grant)
  | .intro k j ms => some (.node k j,ms)
  | .pack l r => some (.pair,[l,r])
  | .closure m i ms => some (.fn m i,ms)
  | _ => none

structure Plan where
  preceding : Nat
  box : Box
  stack : List Slot
  code : List Op

def plan (k : Kind) (ms : List YutaUsage.Grant) (xs : List Slot) (ops : List Op) : Plan :=
  let live := ms.filter YutaUsage.Grant.live
  ⟨0,⟨k,paint live xs,none⟩,xs.drop live.length,ops⟩

def Plan.inc (p : Plan) := {p with preceding := p.preceding+1}
def Plan.result (p : Plan) (bs : List (List Op)) (h : Heap) : State :=
  .active ⟨bs,p.code,⟨linear,.ptr h.length⟩ :: p.stack,h ++ [some p.box],[]⟩

def scan : List Op → List Slot → Option Plan
  | [],_ => none
  | op :: ops,xs =>
    match creation op with
    | some (k,ms) =>
      if (ms.filter YutaUsage.Grant.live).length ≤ xs.length then some (plan k ms xs ops) else none
    | none => match shuffle op xs with
      | none => none
      | some ys => (scan ops ys).map Plan.inc

theorem creation_eq {op k ms} (hit : creation op = some (k,ms))
    {xs : List Slot} (len : (ms.filter YutaUsage.Grant.live).length ≤ xs.length) (bs tail h) :
    Yuta.Memory.step (.active ⟨bs,op::tail,xs,h,[]⟩) = (plan k ms xs tail).result bs h := by
  cases op <;> simp only [creation] at hit <;> cases hit
  all_goals
    simp [Yuta.Memory.step,Yuta.Memory.advance,Yuta.Memory.advanceWith,Yuta.Memory.execute,
      Yuta.Memory.executeWith,Yuta.Memory.alloc,Nat.not_lt_of_ge len,bind,Except.bind,pure,Except.pure]
    rfl

theorem scan_eq {ops xs p} (hit : scan ops xs = some p) (bs h) :
    run (p.preceding+1) (.active ⟨bs,ops,xs,h,[]⟩) = p.result bs h := by
  induction ops generalizing xs p with
  | nil => contradiction
  | cons op ops ih =>
    rw [scan] at hit
    split at hit
    · rename_i k ms made
      split at hit
      · rename_i len
        cases hit
        exact creation_eq made len bs ops h
      · contradiction
    · split at hit
      · contradiction
      · rename_i ys sh
        obtain ⟨q,f,rfl⟩ := Option.map_eq_some_iff.mp hit
        rw [run,shuffle_eq sh]
        exact ih f
#print axioms scan_eq
end Yuta.Memory.Sized
