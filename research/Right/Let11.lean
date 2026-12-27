import research.Right.Raw11
import research.Right.Reject11

namespace Right.Let11
open UK2 UK3 Surface
open _root_.Param (Types)

def d : Kernel := {log := .nil, module := .empty}
def term : Expr :=
  .app (.lam .many .index (.univ 2)
    (.app (.lam .many .index (.var 0) (.univ 0)) (.univ 0))) (.univ 1)
def decl := Made.const "f" (.index (.univ 1)) (some term)

theorem placed : Typed11.HasType d term (.univ 1) := by
  unfold Typed11.HasType
  rw [show d.module.scope.at_ (d.entry term) = .univ 0 by cbv,
      show d.module.scope.at_ (d.entry (.univ 1)) = .univ 1 by cbv]
  exact .univ

theorem unplaced {a} : ¬ Types d.fams.sig [] term a := by
  intro bad
  obtain ⟨_,⟨_,_,_,_,_,outer,_,_⟩,_⟩ := bad.origin
  obtain ⟨_,⟨_,body,_⟩,_⟩ := outer.origin
  have lam : Types d.fams.sig [.index (.univ 2)]
      (.lam .many .index (.var 0) (.univ 0)) (.pi .many .index (.var 0) (.univ 1)) := by
    refine .lam (l := 2) ?_ .univ
    simpa [Binder.index,lift,mapVars] using (Param.Types.var (d := d.fams.sig) (g := [.index (.univ 2)])
      (i := 0) (b := .index (.univ 2)) rfl)
  have fail := Param.typeUnique (.univ (l := 0)) (Reject11.argument body lam)
  cases fail.unique (by simp [UK2.normal]) (by simp [UK2.normal])

def item : OneContext.Item := ⟨.index,.univ 1,some term⟩
theorem itemOK : OneContext.ItemOK d.fams {} item := by
  refine ⟨⟨2,?_⟩,⟨_,.univ⟩,?_⟩
  · change Types _ [] (.univ 1) (.univ 2)
    exact .univ
  intro t e
  cases e
  have pay : ∃ u, OneContext.Admit d.fams {} false term u := by
    refine ⟨_,.redex (by intro h; cases h) ⟨3,.univ⟩ .univ (by intro h; cases h)
      .univ .univ (.redex (by intro h; cases h) ⟨2,.univ⟩ .univ (by intro h; cases h)
        (.var (by decide)) .univ .univ (by intro h; cases h)) (by intro h; cases h)⟩
  obtain ⟨u,j⟩ := pay
  exact ⟨placed,(by intro h; cases h),u,j,(by intro h; cases h)⟩

theorem accepted : (d.push decl).isSome = true := by
  have ok := (OneContext.push_iff d.log.tabled.table.2.ready d.module item).mpr itemOK
  have eq : d.entry term = term := by cbv
  simp only [decl,Kernel.push,Kernel.extend,guard]
  have someItem := Option.isSome_iff_exists.mp ok
  obtain ⟨m,hm⟩ := someItem
  change (do
    guard (fixedAt 0 (.univ 1) && fixedAt 0 term)
    let m ← d.module.push d.log.tabled.table.2.ready ⟨.index,d.entry (.univ 1),some (d.entry term)⟩
    pure {d with module := m, level := d.level.insert "f" d.module.items.length, bodies := d.bodies.insert "f" term} : Option Kernel).isSome = true
  rw [eq]
  simp [guard,show fixedAt 0 term = true by cbv,show fixedAt 0 (.univ 1) = true by cbv,
        show d.entry (.univ 1) = .univ 1 by cbv,← show item = ⟨.index,.univ 1,some term⟩ from rfl,hm]
#print axioms placed
#print axioms accepted
#print axioms unplaced
end Right.Let11
