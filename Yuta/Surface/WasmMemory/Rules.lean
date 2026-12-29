import Yuta.Surface.WasmMemory.Pointer
import Yuta.Surface.WasmMemory.Moving
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

-- A single focused local, with an arbitrary unchanged frame of roots.
-- After a projection the static field remains until the next barrier.
inductive Mode where
  | localAt (r : Nat) (k : Kind) (prior : Option Nat := none)
  | pending (r tag : Nat) (j : Word) (k : Kind)
  | reading (r tag dst : Nat) (j : Word) (k : Kind)

def Mode.roots (rs : List (Nat × Root)) : Mode → List (Nat × Root)
  | .localAt r k _ => names rs r k
  | _ => rs

def Mode.fields : Mode → List (Nat × Nat × Nat × Option String)
  | .reading r _ d _ k | .localAt d k (some r) => [(d,r,8,k.field)]
  | _ => []

def Align (rs : List (Nat × Root)) (a : Facts) (m : Mode) :=
  a.roots = m.roots rs ∧ a.fields = m.fields

structure Targets where
  echo : List Nat := []
  project : List Word := []

structure Protocol (abi : Targets) (api : Interface) (invoke : Invoke) : Prop where
  echo : ∀ id ∈ abi.echo, Echo api invoke id
  project : ∀ j ∈ abi.project, Projection api invoke j

-- This judgment uses syntax, local names and the checked plan only.
inductive Instruction (D : Layout) (plan : PoolPlan) (abi : Targets)
    (rs : List (Nat × Root)) (info : IR.Info) : Mode → Ins → Mode → Prop where
  | pack {r k prior j key result d} (p : Packs D j k key result) (fresh : FreshName rs d) :
      Instruction D plan abi rs info (.localAt r k prior) (mk d r j key) (.localAt d result)
  | tag {r key j k v} (hit : (widths plan v r)[j.val]? = some 2)
      (fresh : FreshName rs v) (ne : r ≠ v) :
      Instruction D plan abi rs info (.localAt r (.box key j k)) (.set v (.tag (.var r)))
        (.pending r v j k)
  | imm {r key v} (fresh : FreshName rs v) :
      Instruction D plan abi rs info (.localAt r (.imm key)) (.set v (.tag (.var r)))
        (.localAt v .num)
  | bin {r k v op x y} (fresh : FreshName rs v) (ne : r ≠ v) :
      Instruction D plan abi rs info (.localAt r k) (.set v (.bin op x y)) (.localAt r k)
  | scalar {r key v} (hit : widths plan v r = []) (fresh : FreshName rs v) (ne : r ≠ v) :
      Instruction D plan abi rs info (.localAt r (.shared key)) (.set v (.tag (.var r)))
        (.localAt r (.shared key))
  | sharedField {r key v q} (hit : widths plan v r = []) (fresh : FreshName rs v)
      (ne : r ≠ v) (safe : q ≠ v) :
      Instruction D plan abi rs info (.localAt r (.shared key) (some q)) (.set v (.tag (.var r)))
        (.localAt r (.shared key) (some q))
  | load {r v d j k} (decl : (d,1) ∈ slots info v j.val) (fresh : FreshName rs d) (ne : r ≠ d) :
      Instruction D plan abi rs info (.reading r v d j k) (.set d (.load (.var r) 8))
        (.localAt d k (some r))
  | direct {r k prior d id} (target : id ∈ abi.echo) (fresh : FreshName rs d) :
      Instruction D plan abi rs info (.localAt r k prior) (.call [d] id [.var r]) (.localAt d k)
  | ptr {r j k prior d op} (target : j ∈ abi.project) (fresh : FreshName rs d) (ne : r ≠ d)
      (hit : widths plan d r = [2]) :
      Instruction D plan abi rs info (.localAt r (.clo j k) prior) (.callPtr [d] (.var r) [op])
        (.localAt d k)

inductive Code (D : Layout) (ts : Types) (plan : PoolPlan) (abi : Targets)
    (rs : List (Nat × Root)) : Facts → Mode → List Task → Prop where
  | atom {a b m n i tail} (align : Align rs a m)
      (rule : Instruction D plan abi rs ts.info m i n)
      (ok : scan ts a i = .ok b) (next : Code D ts plan abi rs b n tail) :
      Code D ts plan abi rs a m (.ins i :: tail)
  | split {a r k w cs ds tail} (align : Align rs a (.localAt r k))
      (arms : ∀ i code ys b, cs[i]? = some (code,ys) → Pool.arm ts a w cs.length i = .ok b →
        Code D ts plan abi rs b (.localAt r k) (code.map Task.ins ++ .join ds ys :: tail)) :
      Code D ts plan abi rs a (.localAt r k) (.ins (.switch w cs ds)::tail)
  | cases {a r k w cs} (align : Align rs a (.localAt r k))
      (arms : ∀ i block b, cs[i]? = some block → Pool.arm ts a w cs.length i = .ok b →
        Code D ts plan abi rs b (.localAt r k) (tasks block)) :
      Code D ts plan abi rs a (.localAt r k) [.last (.switch w cs)]
  | choose {a b r v d j k cs ds code ys tail} (align : Align rs a (.pending r v j k))
      (hit : cs[j.val]? = some (code,ys)) (ok : Pool.arm ts a (.var v) cs.length j.val = .ok b)
      (decl : (d,1) ∈ slots ts.info v j.val)
      (next : Code D ts plan abi rs b (.reading r v d j k) (code.map Task.ins ++ .join ds ys :: tail)) :
      Code D ts plan abi rs a (.pending r v j k) (.ins (.switch (.var v) cs ds)::tail)
  | branch {a b r v d j k cs block} (align : Align rs a (.pending r v j k))
      (hit : cs[j.val]? = some block) (ok : Pool.arm ts a (.var v) cs.length j.val = .ok b)
      (decl : (d,1) ∈ slots ts.info v j.val)
      (next : Code D ts plan abi rs b (.reading r v d j k) (tasks block)) :
      Code D ts plan abi rs a (.pending r v j k) [.last (.switch (.var v) cs)]
  | join {a b r d k tail} (align : Align rs a (.localAt r k))
      (fresh : FreshName rs d) (ok : rename ts a [d] [.var r] = .ok b)
      (next : Code D ts plan abi rs b (.localAt d k) tail) :
      Code D ts plan abi rs a (.localAt r k) (.join [d] [.var r] :: tail)
  | copy {a b r k q d x tail} (align : Align rs a (.localAt r k (some q)))
      (fresh : FreshName rs d) (ne : r ≠ d) (protect : q ≠ d)
      (ok : rename ts a [d] [x] = .ok b)
      (next : Code D ts plan abi rs b (.localAt r k (some q)) tail) :
      Code D ts plan abi rs a (.localAt r k (some q)) (.join [d] [x] :: tail)
  | give {a r k prior ys} (align : Align rs a (.localAt r k prior)) :
      Code D ts plan abi rs a (.localAt r k prior) [.last (.give ys)]
  | again {a r k prior ys} (align : Align rs a (.localAt r k prior)) :
      Code D ts plan abi rs a (.localAt r k prior) [.last (.again ys)]
  | call {a r k prior id ys} (align : Align rs a (.localAt r k prior)) :
      Code D ts plan abi rs a (.localAt r k prior) [.last (.call id ys)]

def Holds (D : Layout) (info : IR.Info) (u : View) (ns : Bank) (rs : List (Nat × Root)) :
    Mode → Prop
  | .localAt r k prior => Local D u ns rs r k ∧ ∀ q, prior = some q → Field info u ns r q 8
  | .pending r v j k => Opened D u ns rs r v j k none
  | .reading r v d j k => Opened D u ns rs r v j k (some (slots info v j.val)) ∧
      (d,1) ∈ slots info v j.val

def mark (D : Layout) (ts : Types) (plan : PoolPlan) (abi : Targets)
    (rs : List (Nat × Root)) : Label := fun a tail u ns =>
  (ns.map Cell.ptr).Nodup ∧ ∃ m, Code D ts plan abi rs a m tail ∧ Holds D ts.info u ns rs m

end Surface.Wasm.Memory.Path.LinearIR
