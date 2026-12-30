import CheckedSupport
import GenerateTests

namespace Arena.BillMinimal.Tests
open UK2 UK3 OneContext Yuta.Memory Fused Generate.Tests
open YutaUsage (Q Mode)

-- Fair admits a strictly inflated charge even with a nonempty branch list.
theorem slack :
    Bill [([],zero)] (fun _ => reuse.weight) ∧
    (spent [([],zero)] 0).get 1 = 0 ∧
    ¬ Within (fun _ => reuse.weight) (spent [([],zero)]) := by
  refine ⟨?_,rfl,?_⟩
  · intro i c
    refine ⟨fun j h => ?_,fun h => ?_⟩ <;> match c with | 0 | 1 => contradiction
  · intro h
    have bad : 2 ≤ 0 := (h 0 1).1
    contradiction

-- Inconsistent channels: one logical use per arm, but runtime
-- occurrences differ. The ordered grade is forced to (many,many).
def conflict : Bills := [([],delta 0),([],times (Mode.pass .erased).weight (delta 0))]
theorem fallback :
    cost (plans conflict) 0 0 = 1 ∧ cost (plans conflict) 0 1 = .many ∧
    spent conflict 0 = reuse.weight ∧
    ∀ u, Bill conflict u → (u 0).get 0 = .many ∧ (u 0).get 1 = .many := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro u h
  have force : ∀ q : Q, 2 ≤ YutaUsage.rank q → q = .many := by intro q; cases q <;> decide
  exact ⟨force _ (least h 0 0).1,force _ (least h 0 1).1⟩

-- Two names for one resource. Both arms use the same resource after
-- substitution. The old bill is still safe but is no longer least.
def arms : Bills := [([],delta 0),([],delta 1)]
def alias := Usage.replaceTop (delta 0)
theorem noncommuting :
    Linear alias ∧ Bill (through alias arms) (alias (spent arms)) ∧
    (alias (spent arms) 0).get 1 = .many ∧
    (spent (through alias arms) 0).get 1 = 1 := by
  have lin : Linear alias := Usage.replaceLinear _
  exact ⟨lin,lin.bill (spentBill _),rfl,rfl⟩

-- Even the support can shrink through beta reduction under reuse.
theorem unused :
    (plus (times reuse.weight (delta 0)) (tail zero) 0).get 1 = .many ∧
    ((beta (Sparse.one 0) .none).den 0).get 1 = 0 ∧
    ((beta (Sparse.one 0) (Sparse.one 0)).den 0).get 1 = 1 := by
  rw [betaDen,betaDen]
  exact ⟨rfl,rfl,rfl⟩

def trial (d : Surface.Kernel) (take wrap : Bool) := Id.run do
  if h : d.module.items.all (·.body.isSome) then
    let tab := d.log.tabled
    let ctx := Fused.prepare (src := runtime Algebra.machine) tab d.module.items d.module.built
      (List.all_eq_true.mp h)
    let ok := tab.table.2.ready
    let .yes X _ l j := (OneContext.walk ok ctx.known (d.entry bit)).sorted ok ctx.known.formed | return none
    let xb := Binder.mk reuse X.out
    let .isTrue _ := asksR ok ctx.known.formed xb ⟨l,j⟩ | return none
    let n := ctx.known.bind ok xb ⟨l,j⟩
    let env := ctx.env.bind (runtime Algebra.machine) xb
    let e := if take then Expr.var 0 else Expr.intro "Bit" 0 []
    let body := Expr.app (.lam .once reuse bit e) (.var (if wrap then 1 else 0))
    let t := if wrap then Expr.lam .once .index bit body else body
    let ty := if wrap then Expr.pi .once .index bit bit else bit
    let some (bill,frag) := CheckedSupport.check tab n env (d.writeAt 1 t) (d.writeAt 1 ty) | return none
    return some ((bill.den 0).get 1,frag.uses 0)
  else return none

#guard bitD.any fun d => [false,true].all fun wrap =>
  [false,true].all fun take => trial d take wrap == some (.many,take)

-- Run the real sparse aggregator with no branches, recursive demand,
-- and an asymmetric pair of branches.
#guard ((spentOf []).den 0).get 1 == 0
#guard ((spentOf [([linear],.none),([],.one 0)]).den 0).get 1 == 1
#guard ((spentOf [([reuse],.none),([],.one 0)]).den 0).get 1 == .many
#guard ((spentOf [([], .one 0),([], .one 1)]).den 0).get 1 == .many
#guard ((spentOf [([], .one 1),([], .one 0)]).den 0).get 1 == .many

#print axioms slack
#print axioms fallback
#print axioms noncommuting
#print axioms unused
end Arena.BillMinimal.Tests
