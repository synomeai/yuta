import Yuta.Kernel.UK3.Spending
import Yuta.Kernel.UK3.SigAction
namespace UK3
open UK2
open YutaUsage (D Q Fits Mode rank)

variable {d : Env} {s : Sub} {g h : Ctx} {F : Uses → Uses}

theorem deltaSucc (i : Nat) : delta (i+1) = insert (delta i) := by
  funext j
  cases j <;> simp [delta,insert,push] <;> rfl

theorem extendInsert (u : Uses) : extend F (insert u) = insert (F u) := rfl

/-! ## One theorem for usage

`N` marks the resources whose image has to be paid for. A variable or a global
that is only mentioned in types needs a typed image but no resource derivation. -/

def beyond (N : Nat → Prop) : Nat → Prop
  | 0 => True
  | i+1 => N i

/-- Every resource that `u` really uses is marked. -/
def Live (N : Nat → Prop) (u : Uses) := ∀ i, (u i).get 0 ≠ 0 → N i

namespace Live
variable {N : Nat → Prop} {u v : Uses}
theorem left (l : Live N (plus u v)) : Live N u := fun i n => l i fun z => n (by
  have k : ∀ x y : Q, x + y = 0 → x = 0 := by intro x y; cases x <;> cases y <;> decide
  exact k _ _ z)
theorem right (l : Live N (plus u v)) : Live N v := fun i n => l i fun z => n (by
  have k : ∀ x y : Q, x + y = 0 → y = 0 := by intro x y; cases x <;> cases y <;> decide
  exact k _ _ z)
theorem arg {m : Mode} (l : Live N (times m.weight u)) (c : m.consumes = true) : Live N u :=
  fun i n => l i fun z => n (by
    have k : ∀ x : Q, m.weight.get 0 * x = 0 → x = 0 := by
      cases m with
      | index | copied => contradiction
      | pass k => cases k <;> intro x <;> cases x <;> decide
    exact k _ z)
theorem arm {ms} (l : Live N v) (p : Pays ms u v) : Live N u := fun i n => l i fun z => n (by
  have k := p i 0
  rw [z] at k
  have e := k (by decide)
  simp only [show rank (0 : Q) = 0 from rfl,Nat.mul_zero,Nat.add_zero] at e
  revert e; cases (u i).get 0 <;> decide)
theorem bind (l : Live N (tail u)) : Live (beyond N) u
  | 0,_ => trivial
  | i+1,n => l i n
theorem all : Live (fun _ => True) u := fun _ _ => trivial
end Live

theorem fieldModes {θ : SigMap} (key : String) (r : Row) :
    ((θ.row r).fields.map (Field.binding (θ.fam key))).map Binder.mode =
      (r.fields.map (Field.binding key)).map Binder.mode := by
  simp [SigMap.row,List.map_map,Function.comp_def,SigMap.fieldBinding,SigMap.binder]

theorem deltaHead (l : Linear F) : extend F (delta 0) = delta 0 := by
  have z : tail (delta 0) = zero := by funext i; simp [delta,tail,zero]
  unfold extend
  rw [z,l.empty]
  funext j
  cases j with
  | zero => rfl
  | succ j => change zero j = _; simp [zero,delta]

def InBudget (g : Ctx) (u : Uses) :=
  ∀ i : Fin g.length, Fits (g.get i).mode (u i.val)

end UK3
