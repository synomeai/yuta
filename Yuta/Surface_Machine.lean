import Yuta.Kernel_Payload
import Yuta.Kernel_Compute
import Yuta.Kernel_Families

/-! A small machine for checked functions, with function values. The binder
modes say what need not exist at run time. Such a part is `absent`, a type is
`absent` too, and every step on it gives `absent`, so the only failure is
running too deep. For every accepted term some depth is enough, and the result
shown is the kernel's (`Surface.Machine.runs`). -/
namespace Surface.Machine
open Yuta.Term Yuta.Term.Expr Yuta.Observation

/-- The families of a table, as the machine looks them up. -/
def families (d : Yuta.Typing.Sig) : Env := {families := d.fams.map fun f => (f.name,f.share.isSome,f.shape)}

inductive Code where
  | slot (i : Nat)
  | absent
  | node (key : String) (tag : Nat) (args : List Code)
  /-- `l` and `r` say which part exists at run time. -/
  | pair (l r : Bool) (x y : Code)
  | split (x body : Code)
  | fn (body : Code)
  | call (f x : Code)
  /-- For each constructor, which fields are recursive, and a function of them. -/
  | elim (routes : List (List Bool)) (arms : List Code) (x : Code)
  deriving Repr, Inhabited

/-- Observation never inspects a closure's body. The reference machine
uses instructions. Direct execution stores the body with its captures. -/
inductive WithBody (B : Type) where
  | absent
  | node (key : String) (tag : Nat) (args : List (WithBody B))
  | pair (l r : Bool) (x y : WithBody B)
  | fn (frame : List (WithBody B)) (body : B)
  deriving Inhabited

abbrev Value := WithBody Code

@[match_pattern] abbrev Value.node := @WithBody.node Code
@[match_pattern] abbrev Value.pair := @WithBody.pair Code
@[match_pattern] abbrev Value.fn := @WithBody.fn Code
@[match_pattern] abbrev Value.absent := @WithBody.absent Code

def tooDeep : String := "the machine ran too deep"

def either : List Bool → List Bool → List Bool
  | [],r => r
  | l,[] => l
  | x::l,y::r => (x || y)::either l r

mutual
/-- The names in `t`. What is bound by a visible redex counts when its name does. -/
def free : Expr → List Bool
  | .var i => List.replicate i false ++ [true]
  | .global _ | .univ _ => []
  | .lam _ _ a t | .pi _ _ a t | .sigma _ _ a t => either (free a) (free t).tail
  | .app (.lam _ _ _ t) x => let r := free t; if r.headD false then either (free x) r.tail else r.tail
  | .app f x => either (free f) (free x)
  | .pack a x y => either (free a) (either (free x) (free y))
  | .split x m t => either (free x) (either (free m).tail (free t).tail.tail)
  | .fam _ xs | .intro _ _ xs => freeAll xs
  | .elim _ _ m bs x => either (free x) (either (free m) (freeAll bs))
def freeAll : List Expr → List Bool
  | [] => []
  | x::xs => either (free x) (freeAll xs)
end

export Yuta.Term.Val (feed)

@[inline] def enter {B : Type} (go : List (WithBody B) → B → E (WithBody B)) : WithBody B → WithBody B → E (WithBody B)
  | .fn g body,x => Eval.beta go x g body
  | _,_ => pure .absent

/-- The instruction and closure machines eliminate the same erased values. -/
@[inline] abbrev unpack {B : Type} (v : WithBody B)
    (next : WithBody B → WithBody B → E (WithBody B)) : E (WithBody B) :=
  match v with
  | .pair _ _ a b => next a b
  | _ => pure .absent

@[inline] abbrev lookupSlot {V : Type} (g : List V) (absent : V) (i : Nat) :=
  g[i]?.getD absent

theorem lookupSlot_map {V W : Type} (f : V → W) (g : List V) (v : V) (i : Nat) :
    lookupSlot (g.map f) (f v) i = f (lookupSlot g v i) := by
  unfold lookupSlot
  rw [List.getElem?_map]
  cases g[i]? <;> rfl

/-- One layer of emitted instructions. Only the storage operations depend
on whether values live directly in the environment or at addresses. -/
@[inline] abbrev Code.layer {V : Type} {M : Type → Type} [Monad M]
    (ev : List V → Code → M V) (branch : List V → List (List Bool) → List Code → V → M V)
    (absent : V) (fn : List V → Code → M V) (node : String → Nat → List V → M V)
    (pair : Bool → Bool → V → V → M V) (call : V → V → M V)
    (unpack : V → (V → V → M V) → M V) (g : List V) (c : Code) : M V :=
  let go := ev g
  match c with
  | .slot i => pure (lookupSlot g absent i)
  | .absent => pure absent
  | .fn body => fn g body
  | .node k j xs => do node k j (← xs.mapM go)
  | .pair l r x y => Eval.binary go (pair l r) x y
  | .call f x => Eval.binary go call f x
  | .split x body => Eval.split ev g x body unpack
  | .elim rs bs x => go x >>= branch g rs bs

/-- Only the handling of recursive fields varies. Instructions, evaluation
order, environments and the depth bound are shared by both strategies. -/
abbrev Fields := (Value → Value → E Value) → (Value → E Value) →
  Value → List Value → List Bool → E Value

mutual
@[specialize] def evalWith (fields : Fields) : Nat → List Value → Code → E Value
  | 0,_,_ => throw tooDeep
  | n+1,g,c =>
    Code.layer (evalWith fields n) (dispatchWith fields n) .absent
      (fun env b => pure (.fn env b)) (fun k j vs => pure (.node k j vs))
      (fun l r a b => pure (.pair l r a b)) (enter (evalWith fields n))
      unpack g c

@[specialize] def dispatchWith (fields : Fields) : Nat → List Value → List (List Bool) → List Code → Value → E Value
  | 0,_,_,_,_ => throw tooDeep
  | n+1,g,routes,arms,v =>
    match v with
    | .node _ j xs =>
      Eval.select routes arms j (fun _ => pure .absent) fun bits arm =>
        Eval.applyArm (evalWith fields n g)
          (fields (enter (evalWith fields n)) (dispatchWith fields n g routes arms)) arm xs bits
    | _ => pure .absent
end

@[inline] def strict : Fields := Val.strictFields

abbrev evalAt := evalWith strict
abbrev dispatchAt := dispatchWith strict

/-- The visibility rules depend on the constructor and its fields.
Children can be values or addresses in the returned heap. -/
@[inline] def viewNode {α : Type} (d : Env) (go : α → E View)
    (k : String) (j : Nat) (xs : List α) : E View := do
  let some row := (← family d k).rows[j]? | throw "unknown constructor"
  let live := (row.fields.zip xs).filter fun (f,_) => (f.binding k).mode.live
  return .node k j (← live.mapM fun (_,x) => go x)

@[inline] def viewPair {α : Type} (go : α → E View) (l r : Bool) (x y : α) : E View := do
  return .pair (← ((if l then [x] else []) ++ if r then [y] else []).mapM go)

/-- The visible part of a result. -/
def viewAt {B : Type} (d : Env) : Nat → WithBody B → E View
  | 0,_ => throw tooDeep
  | n+1,v => match v with
    | .node k j xs => viewNode d (viewAt d n) k j xs
    | .pair l r x y => viewPair (viewAt d n) l r x y
    | .fn .. => throw "the result is a function"
    | .absent => throw "the result does not exist at run time"

def view (d : Env) : Value → E View := viewAt d limit

end Surface.Machine
