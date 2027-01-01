import Yuta.Ownership_Memory_Tree

/-! Big steps on de Bruijn environments. Worlds grow by appending
immutable records. There are no block indices or physical heap operations. -/
namespace Yuta.Memory
open Yuta.Term
open YutaUsage (Calls)

abbrev Rho := List (Option Yuta.Memory.Slot)
inductive Object where
  | fn (k : Calls) (m : YutaUsage.Grant) (A src : Expr) (body : Tree) (captured : Rho)
  | pair (b c : YutaUsage.Grant) (fields : List Yuta.Memory.Slot)
  | node (key : String) (tag : Nat) (ms : List YutaUsage.Grant) (fields : List Yuta.Memory.Slot)
abbrev World := List Object

def Object.slots : Object → List Yuta.Memory.Slot
  | .fn _ _ _ _ _ env => env.filterMap id
  | .pair _ _ fs | .node _ _ _ fs => fs

def Clear (r : Rho) := ∀ x, some x ∈ r → x.mode = reuse ∨ x.mode = .index

def Allows (share : Nat → Prop) (m : YutaUsage.Grant) (v : Value) :=
  m = reuse → ∀ i, v = .ptr i → share i

def Grant (share : Nat → Prop) (i : Nat) (o : Object) :=
  ∀ x ∈ o.slots, share i → ∀ j, x.val = .ptr j → share j

-- Reuse is checked when the fields become stack slots.
def SlotsOK (share : Nat → Prop) (xs : List Slot) :=
  ∀ x ∈ xs, Allows share x.mode x.val

inductive Fetch : Slot → Value → Slot → Prop where
  | mixedMove : Fetch ⟨.mixed,v⟩ v ⟨.index,tomb v⟩
  | linearMove : Fetch ⟨linear,v⟩ v ⟨.index,tomb v⟩
  | shared : Fetch ⟨reuse,v⟩ v ⟨reuse,v⟩

inductive Gather : (Nat → Bool) → Rho → Rho → Rho → Prop where
  | nil : Gather f [] [] []
  | skip : f 0 = false → Gather (fun i => f (i+1)) r caps out →
      Gather f (x::r) (none::caps) (x::out)
  | take : f 0 = true → Fetch s v s' → Gather (fun i => f (i+1)) r caps out →
      Gather f (some s::r) (some s::caps) (some s'::out)

-- Include a de Bruijn hole for every erased field.
inductive Expand : List YutaUsage.Grant → List Slot → Rho → Prop where
  | nil : Expand [] [] []
  | skip : m.live = false → Expand ms fs r → Expand (m::ms) fs (none::r)
  | keep : m.live = true → Expand ms fs r →
      Expand (m::ms) (⟨m,v⟩::fs) (some ⟨m,v⟩::r)

def paintValues (ms : List YutaUsage.Grant) (vs : List Value) : List Slot :=
  (ms.filter YutaUsage.Grant.live).zipWith Slot.mk vs

def Methods.atTag : Methods → Nat → Option (List YutaUsage.Grant × List Bool × Tree)
  | .nil,_ => none
  | .cons ms bits t _,0 => some (ms,bits,t)
  | .cons _ _ _ rest,j+1 => rest.atTag j

mutual
inductive Eval (share : Nat → Prop) : World → Rho → Tree → World → Rho → Value → Prop where
  | imm : Eval share h r .imm h r .unit
  | var : r[i]? = some (some s) → Fetch s v s' →
      Eval share h r (.var i) h (r.set i (some s')) v
  | fn : Gather (fun i => body.reads (i+1)) r caps out →
      Grant share h.length (.fn k m A src body caps) →
      Eval share h r (.fn k m A src body) (h ++ [.fn k m A src body caps]) out (.ptr h.length)
  | pair : EvalArgs share h r xs u out vs → vs.length = ([b,c].filter YutaUsage.Grant.live).length →
      Grant share u.length (.pair b c (paintValues [b,c] vs)) →
      Eval share h r (.pair b c xs) (u ++ [.pair b c (paintValues [b,c] vs)]) out (.ptr u.length)
  | node : EvalArgs share h r xs u out vs → vs.length = (ms.filter YutaUsage.Grant.live).length →
      Grant share u.length (.node k j ms (paintValues ms vs)) →
      Eval share h r (.node k j ms xs) (u ++ [.node k j ms (paintValues ms vs)]) out (.ptr u.length)
  | call : EvalArgs share h r xs u r' args → Eval share u r' f w out v →
      Apply share w v args z y → Eval share h r (.call f xs) z out y
  | split : Eval share h r x u r' (.ptr i) → u[i]? = some (.pair b c fs) →
      SlotsOK share fs → Expand [b,c] fs parts → Eval share u (parts.reverse ++ r') t w (spent ++ out) v →
      spent.length = 2 → Clear spent → Eval share h r (.split b c x t) w out v
  | dispatch : Gather armsT.reads r caps r' → Eval share h r' x u out v →
      Select share k armsT u caps v w y → Eval share h r (.dispatch k x armsT) w out y
inductive EvalArgs (share : Nat → Prop) : World → Rho → Trees → World → Rho → List Value → Prop where
  | nil : EvalArgs share h r .nil h r []
  | cons : EvalArgs share h r xs u r' vs → Eval share u r' x w out v →
      EvalArgs share h r (.cons x xs) w out (v::vs)
inductive Apply (share : Nat → Prop) : World → Value → List Value → World → Value → Prop where
  | call : h[i]? = some (.fn k m A src body caps) → args.length = ([m].filter YutaUsage.Grant.live).length →
      SlotsOK share (caps.filterMap id) → Expand [m] (paintValues [m] args) param → (∀ v ∈ args, Allows share m v) →
      Eval share h (param ++ caps) body w spent v → Clear spent →
      Apply share h (.ptr i) args w v
inductive Select (share : Nat → Prop) : String → Methods → World → Rho → Value → World → Value → Prop where
  | select : h[i]? = some (.node k j ms fs) → armsT.atTag j = some (ms,bits,arm) →
      SlotsOK share fs → Expand ms fs parts → Eval share h caps arm u r method →
      Feed share k armsT u r method parts bits w spent y → Clear spent →
      Select share k armsT h caps (.ptr i) w y
inductive Feed (share : Nat → Prop) : String → Methods → World → Rho → Value →
    Rho → List Bool → World → Rho → Value → Prop where
  | done : Feed share k armsT h r f [] [] h r f
  | direct : Apply share h f (x.toList.map Slot.val) u g →
      Feed share k armsT u r g xs bs w out y →
      Feed share k armsT h r f (x::xs) (false::bs) w out y
  | erased : Apply share h f [] u g → Apply share u g [] z l →
      Feed share k armsT z r l xs bs w out y →
      Feed share k armsT h r f (none::xs) (true::bs) w out y
  | recurse : m.live = true → Apply share h f (if m == reuse then [v] else []) u g →
      Gather armsT.reads r caps r' → Select share k armsT u caps v z ih →
      Apply share z g [ih] q l → Feed share k armsT q r' l xs bs w out y →
      Feed share k armsT h r f (some ⟨m,v⟩::xs) (true::bs) w out y
end

end Yuta.Memory
