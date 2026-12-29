import Yuta.Surface.Approval

/-! Executable premise checks, independent of the two claims. -/
namespace HoleConflict
open OneContext UK2

/-- Take the law's body from the checked client, then check it over the Spec alone.
The client and its law are absent from the context of the second check. -/
def witness : Option (PLift (∃ (D : Fams) (is : List Item) (key : String) (g : Param.Decl) (u : Uses),
    Table D ∧ Param.Declared D.sig ∧ Built D is ∧ ¬ Whole is ∧
    D.sig.find key = some g ∧ g.shape.rows = [] ∧
    TermOK D (scope is) (.app (.var 0) (.var 1)) (.fam key []) u)) := do
  -- TermOK は実行時の判断なので、ここでは否定を関数の仮定として渡す。
  let src := (include_str "scripts/holes-conflict/Conflict.yuta").replace "law deny" "fn deny"
  let [spec, goal, client] ← (Surface.parse "Conflict.yuta" src).toOption | none
  let all ← (Surface.accept [spec, goal, client]).toOption
  let body ← all.world.env.kernel.bodies.get? "Client.impossible"
  let d := (← (Surface.accept [spec]).toOption).world.env.kernel
  let .app (.var 0) (.var 1) := d.entry body | none
  let .fam key [] := d.entry (.fam "Clash.Never" []) | none
  let T := d.log.tabled.table
  -- A := Never is a legal partial filling. It leaves a : Never to supply.
  let [⟨_, _, none⟩, ⟨_, .var 0, none⟩, ⟨.copied, .univ 0, none⟩] := d.module.items | none
  let .isTrue _ := itemR T.2.ready Known.empty ⟨.copied, .univ 0, some (.fam key [])⟩ | none
  let .isTrue ok := termR T.2.ready d.module.known (.app (.var 0) (.var 1)) (.fam key []) | none
  match found : d.fams.sig.find key with
  | none => none
  | some g =>
    if empty : g.shape.rows = [] then
      if open_ : d.module.items.all (·.body.isSome) = false then
        some ⟨by
          obtain ⟨u, j⟩ := ok.2.2
          rw [d.module.eq] at j
          exact ⟨_, _, key, g, u, T.2, T.1, d.module.built,
            fun w => Bool.false_ne_true (open_.symm.trans (List.all_eq_true.mpr w)),
            found, empty, j⟩⟩
      else none
    else none

#guard witness.isSome

/-- A linear name may be used once in a term, but a reusable definition
cannot capture it. A prior unrestricted name can supply the same body. -/
def usage (m : YutaUsage.Mode) : Option (Bool × Bool × Bool) := do
  let T := Log.nil.tabled.table.2
  let x ← Module.empty.push T.ready ⟨m, .univ 1, none⟩
  let term := fun t => @decide _ (termR T.ready x.known t (.univ 1))
  let y := x.push T.ready ⟨.pass .reuse, .univ 1, some (.var 0)⟩
  return (term (.var 0), term (.univ 0), y.isSome)

#guard usage lin == some (true, false, false)
#guard usage (.pass .reuse) == some (true, true, true)

/-- Newest first, the lists are [y, x]. Fill y with the still-open x,
then fill x under y. Check every stage, including the usage of linear y. -/
def stages : Option Bool := do
  let empty : Surface.Kernel := {log := .nil, module := .empty}
  let x := fun body => empty.push (.const "x" ⟨.pass .reuse, .univ 1⟩ body)
  let y := fun (d : Surface.Kernel) body => d.push (.const "y" ⟨lin, .univ 1⟩ body)
  let xOpen ← x none
  let start ← y xOpen none
  let partial_ ← y xOpen (some (.global "x"))
  let final ← y (← x (some (.univ 0))) (some (.global "x"))
  return [start, partial_, final].all (·.accepts (.global "y") (.univ 1)) &&
    (partial_.module.items.head?.bind (·.body)) == some (.var 0) &&
    final.module.items.all (·.body.isSome) &&
    (y xOpen (some (.global "missing"))).isNone

#guard stages == some true

/-- Actual linking grows the list, whereas every Filling preserves its length. -/
def linkSizes : Surface.Err (Nat × Nat × Bool) := do
  let spec :: impl :: [client] ← Surface.parse "Helper.yuta" (include_str "scripts/holes-conflict/Helper.yuta")
    | throw "expected a Spec, an Impl and a client"
  let before := (← Surface.accept [spec, client]).world.env.kernel.module.items
  let after := (← Surface.accept [spec, impl, client]).world.env.kernel.module.items
  return (before.length, after.length, after.all (·.body.isSome))

#guard linkSizes.toOption == some (3, 6, true)

end HoleConflict
