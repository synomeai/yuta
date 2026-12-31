import Fragment
import CommonKernel
import Generate

/-! A backend supplies operations, not a traversal. The fold is a specification
for the runtime target. Lambda provenance stays delayed on targets that discard it. -/
namespace Fused
open UK2 Yuta.Memory YutaUsage

structure Algebra where
  Term : Type
  Args : Type
  Arms : Type
  Result : Type
  var : Nat → Term
  imm : Term
  fn : Calls → Grant → (Unit → Expr × Expr) → Term → Term
  call : Term → Args → Term
  pair : Grant → Grant → Args → Term
  node : String → Nat → List Grant → Args → Term
  split : Grant → Grant → Term → Term → Term
  dispatch : String → Term → Arms → Term
  nil : Args
  cons : Term → Args → Args
  empty : Arms
  branch : List Grant → List Bool → Term → Arms → Arms
  finish : Term → Result

namespace Algebra
variable (A : Algebra)
mutual
def eval : Tree → A.Term
  | .var i => A.var i
  | .imm => A.imm
  | .fn k b a e t => A.fn k b (fun _ => (a,e)) (eval t)
  | .call f xs => A.call (eval f) (args xs)
  | .pair b c xs => A.pair b c (args xs)
  | .node k i ms xs => A.node k i ms (args xs)
  | .split b c x t => A.split b c (eval x) (eval t)
  | .dispatch k x bs => A.dispatch k (eval x) (arms bs)
def args : Trees → A.Args
  | .nil => A.nil
  | .cons x xs => A.cons (eval x) (args xs)
def arms : Methods → A.Arms
  | .nil => A.empty
  | .cons ms bits x xs => A.branch ms bits (eval x) (arms xs)
end

def machine : Algebra :=
  ⟨Frag,List Frag,List Frag.Arm,Program,Frag.var,Frag.imm,fun _ b _ => Frag.fn b,
   Frag.call,fun b c => Frag.make (.pack b c),fun k i ms => Frag.make (.intro k i ms),
   Frag.split,Frag.dispatch,[],List.cons,[],fun ms bits x xs => ⟨ms,bits,x⟩ :: xs,Frag.program⟩

def structured : Algebra :=
  ⟨Tree,Trees,Methods,Tree,Tree.var,Tree.imm,fun k b src =>
    let (a,e) := src ()
    Tree.fn k b a e,Tree.call,Tree.pair,Tree.node,Tree.split,Tree.dispatch,
    Trees.nil,Trees.cons,Methods.nil,Methods.cons,id⟩

theorem lower (t : Tree) : machine.eval t = t.lower := by
  induction t using Tree.rec (motive_2 := fun xs => machine.args xs = xs.lower)
    (motive_3 := fun xs => machine.arms xs = xs.lower) <;>
    intros <;> simp only [eval,args,arms,Tree.lower,Trees.lower,Methods.lower, *] <;> rfl

theorem identity (t : Tree) : structured.eval t = t := by
  induction t using Tree.rec (motive_2 := fun xs => structured.args xs = xs)
    (motive_3 := fun xs => structured.arms xs = xs) <;>
    intros <;> simp only [eval,args,arms, *] <;> rfl

-- Use one renaming and one traversal for two independent targets.
def product (B : Algebra) : Algebra where
  Term := A.Term × B.Term
  Args := A.Args × B.Args
  Arms := A.Arms × B.Arms
  Result := A.Result × B.Result
  var i := (A.var i,B.var i)
  imm := (A.imm,B.imm)
  fn k b src t := (A.fn k b src t.1,B.fn k b src t.2)
  call f xs := (A.call f.1 xs.1,B.call f.2 xs.2)
  pair b c xs := (A.pair b c xs.1,B.pair b c xs.2)
  node k i ms xs := (A.node k i ms xs.1,B.node k i ms xs.2)
  split b c x t := (A.split b c x.1 t.1,B.split b c x.2 t.2)
  dispatch k x bs := (A.dispatch k x.1 bs.1,B.dispatch k x.2 bs.2)
  nil := (A.nil,B.nil)
  cons x xs := (A.cons x.1 xs.1,B.cons x.2 xs.2)
  empty := (A.empty,B.empty)
  branch ms bits t ts := (A.branch ms bits t.1 ts.1,B.branch ms bits t.2 ts.2)
  finish t := (A.finish t.1,B.finish t.2)

theorem product_eval (B : Algebra) (t : Tree) :
    (A.product B).eval t = (A.eval t,B.eval t) := by
  induction t using Tree.rec
    (motive_2 := fun xs => (A.product B).args xs = (A.args xs,B.args xs))
    (motive_3 := fun xs => (A.product B).arms xs = (A.arms xs,B.arms xs)) <;>
    intros <;> simp only [eval,args,arms, *] <;> rfl
end Algebra
end Fused
