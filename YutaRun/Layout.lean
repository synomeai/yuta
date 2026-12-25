import YutaRun.Code
import YutaRun.Shape

/-! Representation of declared data as VM closures, and its inverse. -/
namespace YutaRun.Meaning
def live : Value → Bool
  | .absent => false
  | _ => true
end YutaRun.Meaning

namespace YutaRun.Direct
open Meaning

def lams : Nat → Code → Code
  | 0,c => c
  | k+1,c => .lam true (lams k c)

-- Scott selector. Each handler is forced with one erased argument, then
-- receives fields in declaration order. The captured list is newest first.
def selector (d : Decl) (j : Tag d) : Code :=
  let count := d.shape.rows.length
  let start := Code.app (.slot (count - 1 - j.val)) .absent
  let args := (List.range (row d j).length).reverse
  lams (count-1) (args.foldl (fun c i => .app c (.slot (count+i))) start)

def node (d : Decl) (j : Tag d) (xs : List Value) :=
  Value.closure true (selector d j) (xs.reverse ++ [.absent])

def maker (d : Decl) (j : Tag d) : Value :=
  .closure false (lams (row d j).length (.lam true (selector d j))) []

def headSlot : Code → Nat
  | .slot i => i
  | .lam _ b => headSlot b
  | .app f _ => headSlot f
  | _ => 0

theorem tagOf (d : Decl) (j : Tag d) :
    headSlot (selector d j) = d.shape.rows.length - 1 - j.val := by
  have binders (k : Nat) (c : Code) : headSlot (lams k c) = headSlot c := by
    induction k <;> simp [lams,headSlot, *]
  have spine (xs : List Nat) (c : Code) :
      headSlot (xs.foldl (fun f i => .app f (.slot (d.shape.rows.length+i))) c) = headSlot c := by
    induction xs generalizing c with
    | nil => rfl
    | cons i xs ih => rw [List.foldl_cons,ih]; rfl
  unfold selector
  rw [binders,spine]
  rfl

theorem injective {d : Decl} {j k : Tag d} {xs ys : List Value}
    (e : node d j xs = node d k ys) : j = k ∧ xs = ys := by
  obtain ⟨_,code,cap⟩ := Value.closure.inj e
  have h := congrArg headSlot code
  rw [tagOf,tagOf] at h
  have a := j.isLt
  have b := k.isLt
  exact ⟨Fin.ext (by omega),by simpa using congrArg List.reverse (List.append_cancel_right cap)⟩

namespace Elim

-- Check the complete selector and the erased sentinel, not just the tag.
def unpack (d : Decl) : Value → Except String (Tag d × List Value)
  | .closure true c cap => do
    let i := d.shape.rows.length - 1 - headSlot c
    if h : i < d.shape.rows.length then
      let j : Tag d := ⟨i,h⟩
      match cap.reverse with
      | .absent::xs =>
        if c = selector d j ∧ xs.length = (row d j).length then return (j,xs)
        throw "wrong selector or arity"
      | _ => throw "missing erased sentinel"
    else throw "invalid tag"
  | _ => .error "expected a constructor"

theorem unpackNode {d : Decl} (j : Tag d) (xs : List Value) (len : xs.length = (row d j).length) :
    unpack d (node d j xs) = .ok (j,xs) := by
  have h := j.isLt
  have e : d.shape.rows.length - 1 - (d.shape.rows.length - 1 - j.val) = j.val := by omega
  simp [unpack,node,tagOf,e,h,len,pure,Except.pure]

end Elim
-- A parameter interpretation can impose an application-specific invariant.
-- Only direct children participate in the recursive premise.
inductive Built (d : Decl) (P : Value → Prop) : Value → Prop where
  | make (j : Tag d) (xs : List Value)
      (arity : xs.length = (row d j).length)
      (payload : ∀ x, (.param,x) ∈ (row d j).zip xs → P x ∧ live x = true)
      (kids : ∀ x, (.child,x) ∈ (row d j).zip xs → Built d P x) :
      Built d P (node d j xs)

theorem smaller (d : Decl) (j : Tag d) (xs : List Value) {x : Value}
    (h : (Field.child,x) ∈ (row d j).zip xs) : sizeOf x < sizeOf (node d j xs) := by
  have mem : x ∈ xs := List.of_mem_zip h |>.2
  have cap : x ∈ xs.reverse ++ [.absent] := List.mem_append_left _ (List.mem_reverse.mpr mem)
  have lt := List.sizeOf_lt_of_mem cap
  unfold node
  simp only [Value.closure.sizeOf_spec]
  omega

theorem Built.liveValue {d P x} (h : Built d P x) : live x = true := by cases h; rfl

-- The predecessor relation is on the real VM values, not a trusted
-- user-supplied height. The parameter values are not recursive premises.
def Child (d : Decl) (x v : Value) :=
  ∃ j xs, v = node d j xs ∧ (.child,x) ∈ (row d j).zip xs

theorem decreases {d x v} (edge : Child d x v) : sizeOf x < sizeOf v := by
  obtain ⟨j,xs,rfl,h⟩ := edge
  exact smaller d j xs h

theorem wellFounded (d : Decl) : WellFounded (Child d) :=
  Subrelation.wf (fun h => decreases h) (measure (fun v : Value => sizeOf v)).wf

theorem Built.child {d P x v} (h : Built d P v) (edge : Child d x v) : Built d P x := by
  obtain ⟨k,ys,hk,hx⟩ := edge
  cases h with
  | make j xs _ _ kids =>
    obtain ⟨rfl,rfl⟩ := injective hk
    exact kids x hx

end YutaRun.Direct
