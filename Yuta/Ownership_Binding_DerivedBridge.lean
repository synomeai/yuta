import Yuta.Kernel_Binding_Derived
import Yuta.Ownership_Binding_Unified
import Yuta.Kernel_CompositionOrigin_Extension

/-! Comparison only. Neither the syntax of Yuta nor the old Binding
evaluator is imported by the independent experiment. -/
namespace Binding.DerivedBridge
open CompositionOrigin.Telescope
open Binding.Derived

section Syntax
open Yuta.Term Yuta.Metatheory
open CompositionOrigin.Substitution (build pair)
abbrev Env := Sigma (fun _ : Unit => Yuta.Metatheory.Sub)
def ctx : Tel Env := .snoc .nil (fun _ => Yuta.Metatheory.Sub)
def columns (r : Yuta.Metatheory.Sub) : Col Env ctx :=
  ⟨(),fun z => CompositionOrigin.Substitution.route r z.2⟩

abbrev Slot (_ : Env) := Expr
def flatten (z : Sigma Slot) := pair z.2 z.1.2

/-- Interpreting an open term after routing is literally building
the substituted syntax and then interpreting it. Applies to types too. -/
theorem realize (r : Yuta.Metatheory.Sub) (t : Expr) (z : Env) :
    build t (read ctx (columns r) z).2 = build (build t r) z.2 :=
  (CompositionOrigin.Substitution.fusion ..).symm

theorem under (r : Yuta.Metatheory.Sub) (z : Sigma Slot) :
    flatten (keep (read ctx (columns r)) Slot z) =
    CompositionOrigin.Substitution.route (CompositionOrigin.Substitution.extend r) (flatten z) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (CompositionOrigin.Substitution.cancelWeak (r i) z.2 z.1.2).symm

theorem realizeBinder (r : Yuta.Metatheory.Sub) (t : Expr) (z : Sigma Slot) :
    build t (flatten (read (ctx.snoc Slot) (extend ctx (columns r) Slot) z)) =
      build (build t (CompositionOrigin.Substitution.extend r)) (flatten z) := by
  rw [readExtend,under,CompositionOrigin.Substitution.fusion]

/-- An actual Expr body, an arbitrary resource-sensitive argument and
a test on the syntax returned under the new binder. -/
theorem syntaxCut {H : Type} {J : Join H} (r : Yuta.Metatheory.Sub) (t : Expr)
    (a : Prog J Env Slot) (z : Env) (h : H) (Q : (Sigma (fun _ : Expr => Expr)) → H → Prop) :
    Safe (link (A := Slot) (B := fun _ => Expr) ctx (columns r) a
      (.ret fun e => build t (flatten e))) z h Q ↔
    ∃ x j, Trace a z h x j ∧
      Q ⟨x,build (build t (CompositionOrigin.Substitution.extend r)) (pair x z.2)⟩ j := by
  rw [Derived.fundamental]
  have eq (x : Expr) : build t (flatten ⟨read ctx (columns r) z,x⟩) =
      build (build t (CompositionOrigin.Substitution.extend r)) (pair x z.2) := by
    exact (congrArg (fun s => build t s) (under r ⟨z,x⟩)).trans
      (CompositionOrigin.Substitution.fusion ..).symm
  simp only [Trace,eq]
  constructor
  · rintro ⟨x,j,y,k,u,⟨rfl,rfl⟩,q⟩
    exact ⟨x,_,u,q⟩
  · rintro ⟨x,j,u,q⟩
    exact ⟨x,j,_,j,u,⟨rfl,rfl⟩,q⟩
end Syntax

section Execution
variable {D G : Type} {A : Ty G} {B : Ty (Ext G A)}
def embed (a : Code G A) : Prog Dynamic.additive G A :=
  .ask fun g => ⟨a.eval g,Dynamic.codeLocal a g⟩

theorem matchesCut (t : Tel G) (c : Col D t) (a : Code D (A ∘ read t c))
    (b : Code (Ext G A) B) :
    eval (link t c (embed a) (embed b)) = (Code.cut (read t c) a b).eval := by
  rw [Dynamic.agree]
  rfl
end Execution

section Static
variable {D G : Type} {A : Ty G} {B : Ty (Ext G A)}

theorem exactCost (t : Tel G) (c : Col D t) (a : Code D (A ∘ read t c))
    (b : Code (Ext G A) B) (d : D) (h : Heap)
    (Q : Result A B (read t c d) → Heap → Prop) :
    Safe (link t c (embed a) (embed b)) d h Q ↔
    let x := (a.plan d).value
    let y := (b.plan ⟨read t c d,x⟩).value
    let w := seq (a.account d) (b.account ⟨read t c d,x⟩)
    Enough w h ∧ Q ⟨x,y⟩ (rest w h) := by
  rw [Derived.fundamental]
  have ax (x j) : Trace (embed a) d h x j ↔
      x = (a.plan d).value ∧ Pays (a.account d) h j := Code.exactRun ..
  have bx (x j y k) : Trace (embed b) ⟨read t c d,x⟩ j y k ↔
      y = (b.plan ⟨read t c d,x⟩).value ∧ Pays (b.account ⟨read t c d,x⟩) j k :=
    Code.exactRun ..
  simp only [ax,bx]
  constructor
  · rintro ⟨x,j,y,k,⟨rfl,u⟩,⟨rfl,v⟩,q⟩
    obtain ⟨e,rfl⟩ := pays_iff.mp (Binding.compose.mpr ⟨j,u,v⟩)
    exact ⟨e,q⟩
  · rintro ⟨e,q⟩
    obtain ⟨j,u,v⟩ := Binding.compose.mp (pays_iff.mpr ⟨e,rfl⟩)
    exact ⟨_,j,_,_,⟨rfl,u⟩,⟨rfl,v⟩,q⟩
end Static

namespace VectorCase
open Vectors
abbrev Addresses := Sigma (fun _ : Unit => Nat)
def addresses : Tel Addresses := .snoc .nil (fun _ => Nat)
def capture : Col Input addresses := ⟨(),Input.captured⟩
abbrev ArgT (_ : Addresses) := Data
abbrev OutT (z : Sigma ArgT) := Vector Bool z.2.1

def program' (refund : Bool) : Prog Dynamic.additive Input
    (Result ArgT OutT ∘ read addresses capture) :=
  link (A := ArgT) (B := OutT) addresses capture (embed arg)
    (walk (fun z : Sigma ArgT => (⟨z.1.2,z.2⟩ : Ext Nat Arg)) (embed (invoke refund)))

theorem agrees (refund : Bool) (d : Input) (h : Heap) :
    eval (program' refund) d h = (program refund).eval d h := by
  unfold program
  rw [Dynamic.agree]
  rfl

theorem erasedResult (refund : Bool) (d : Input) (h : Heap) :
    (eval (program' refund) d h).map (fun y => (y.1.2.toList,y.2)) =
    erased refund d.captured d.source d.data.2.toList h := by
  rw [agrees]
  exact compiled refund d h

theorem required (refund : Bool) (d : Input) (h : Heap) :
    (eval (program' refund) d h).isSome = true ↔
    d.data.1 ≤ h d.source ∧
      (if d.captured = d.source then d.data.1 else 0) < h d.captured := by
  rw [agrees,exactCall]
end VectorCase
end Binding.DerivedBridge
