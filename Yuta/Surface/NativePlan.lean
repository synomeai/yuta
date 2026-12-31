import Yuta.Surface.ShortCircuit
import Yuta.Kernel.Names

/-! The checked builder emits closures. Reification is explicit. -/
namespace Surface.Machine
open Yuta.Admission

/-- De Bruijn slots in emitted code. A split binds two slots, independent
of whether either field is erased. -/
def Code.rename (r : Ren) : Code → Code
  | .absent => .absent
  | .slot i => .slot (r.to i)
  | .node k i cs => .node k i (cs.map (rename r))
  | .fn c => .fn (rename r.up c)
  | .call f x => .call (rename r f) (rename r x)
  | .pair a b x y => .pair a b (rename r x) (rename r y)
  | .split x c => .split (rename r x) (rename r.up.up c)
  | .elim p cs x => .elim p (cs.map (rename r)) (rename r x)

theorem Code.rename_same (c : Code) : c.rename .same = c := by
  induction c using Code.rec (motive_2 := fun cs => cs.map (Code.rename .same) = cs) <;>
    simp_all [Code.rename, Ren.up_same, show Ren.same.to = id from rfl]

theorem Code.rename_then (c : Code) (r q : Ren) :
    (c.rename r).rename q = c.rename (r.then q) := by
  induction c using Code.rec (motive_2 := fun cs => ∀ r q,
      (cs.map (Code.rename r)).map (Code.rename q) = cs.map (Code.rename (r.then q)))
      generalizing r q <;>
    simp_all only [Code.rename, List.map_cons, List.map_nil, Ren.up_then] <;> rfl

namespace Native

-- A callable closure returns one layer of work. Keeping heap access in
-- the driver avoids a negative occurrence of Fn through the heap input.
namespace Closure
abbrev Ptr := Option Nat
inductive Layer (F : Type) where
  | ret (p : Ptr)
  | close (frame : List Ptr) (body : F)
  | node (key : String) (tag : Nat) (xs : List F)
  | pair (l r : Bool) (x y : F)
  | call (f x : F)
  | split (x b : F)
  | elim (rs : List (List Bool)) (bs : List F) (x : F)

inductive Fn where
  | mk (apply : List Ptr → Layer Fn)

@[inline] def Fn.apply : Fn → List Ptr → Layer Fn
  | .mk f => f

end Closure

inductive Target where
  | closure | instructions

abbrev Target.Out : Target → Type
  | .instructions => Code
  | .closure => Closure.Fn

structure Ops (α : Type) where
  empty : α
  var : Nat → α
  fn : α → α
  beta : α → α → α
  call : α → α → α
  pair : Bool → Bool → α → α → α
  split : α → α → α
  node : String → Nat → List α → α
  elim : List (List Bool) → List α → α → α

-- A value environment is indexed by slots. Physical execution resolves
-- those slots to pointers instead. Keep constant layers outside the callback
-- so revisiting a body never allocates its layer again.
@[noinline] def fixed (l : Closure.Layer Closure.Fn) : Closure.Fn := .mk fun _ => l

def values : Ops Closure.Fn where
  empty := fixed (.ret none)
  var i := fixed (.ret (some i))
  fn b := fixed (.close [] b)
  beta b x := fixed (.call (fixed (.close [] b)) x)
  call f x := fixed (.call f x)
  pair l r x y := fixed (.pair l r x y)
  split x b := fixed (.split x b)
  node k i xs := fixed (.node k i xs)
  elim rs bs x := fixed (.elim rs bs x)

-- A specification for comparing projections. Never run by the checker or CLI.
noncomputable def model {α : Type} (o : Ops α) : Code → α
  | .absent => o.empty
  | .slot i => o.var i
  | .fn b => o.fn (model o b)
  | .call (.fn b) x => o.beta (model o b) (model o x)
  | .call f x => o.call (model o f) (model o x)
  | .pair l r x y => o.pair l r (model o x) (model o y)
  | .split x b => o.split (model o x) (model o b)
  | .node k i xs => o.node k i (xs.map (model o))
  | .elim rs bs x => o.elim rs (bs.map (model o)) (model o x)

abbrev Emit := ∀ {k : Target}, Ops k.Out → k.Out

/-- Reifying is an explicit choice of operations. There is no separate
syntax builder to store, rename or run before executing a fragment. -/
def instructions : Ops Code :=
  ⟨.absent,.slot,.fn,fun b x => .call (.fn b) x,.call,.pair,.split,.node,.elim⟩

def reify (f : Ren → Emit) : Code := f .same (k := .instructions) instructions

theorem model_instructions (c : Code) : model instructions c = c := by
  induction c using Code.rec (motive_2 := fun cs => cs.map (model instructions) = cs) with
  | call f x ih ix =>
    cases f <;> simp only [model,instructions] at * <;> simp_all
  | _ => simp_all [model,instructions]

structure Fragment where
  atSlots : Ren → Emit
  correctAt : ∀ r {k : Target} (o : Ops k.Out), atSlots r o = model o ((reify atSlots).rename r)

namespace Fragment

def code (x : Fragment) := reify x.atSlots
def build (x : Fragment) := x.atSlots .same (k := .closure) values

theorem correct (x : Fragment) : x.build = model values x.code := by
  rw [build,x.correctAt .same (k := .closure) values,Code.rename_same]; rfl

theorem ext {a b : Fragment} (e : a.code = b.code) : a = b := by
  have h : a.atSlots = b.atSlots := by
    funext r k o
    rw [a.correctAt,b.correctAt,show reify a.atSlots = reify b.atSlots from e]
  cases a; cases b; cases h; rfl

def absent : Fragment :=
  ⟨fun _ {_} o => o.empty,by
    intro r _ o; change _ = model o (Code.absent.rename r); rw [Code.rename,model]⟩

private theorem reify_then (x : Fragment) (r : Ren) :
    reify (fun q => x.atSlots (r.then q)) = x.code.rename r :=
  (x.correctAt (r.then .same) (k := .instructions) instructions).trans (model_instructions _)

def rename (x : Fragment) (r : Ren) : Fragment :=
  ⟨fun q => x.atSlots (r.then q),by
    intro q _ o
    rw [reify_then,Code.rename_then,x.correctAt]; rfl⟩

theorem code_rename (x : Fragment) (r : Ren) :
    (x.rename r).code = x.code.rename r := reify_then x r

end Fragment
end Native
end Surface.Machine
