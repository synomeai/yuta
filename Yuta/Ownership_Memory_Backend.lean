import Yuta.Ownership_Memory_Recurse

namespace Yuta.Memory
open Model

theorem Eval.simulate {s h r t w out v} (ev : Eval s h r t w out v) :
    RunsTree s h r t w out v := by
  induction ev using Eval.rec
    (motive_2 := fun h r ts w out vs _ => RunsArgs s h r ts w out vs)
    (motive_3 := fun h f args w y _ => Invoke s h f args w y)
    (motive_4 := fun k arms h caps v w y _ => Choose s k arms h caps v w y)
    (motive_5 := fun k arms h r v parts bits w out y _ =>
      Feeding s k arms h r v parts bits w out y) with
  | imm =>
    intro p g bs _ a xs tail rel lay ok
    exact ⟨a,xs,rel,lay,.refl,ok,.cons .unit (ok.temp _) .nil⟩
  | var e f => exact simVar e f
  | fn gather grant => exact simFn gather grant
  | pair _ len grant args => exact args.build .pack len (fun _ => .pair) rfl grant
  | node _ len grant args => exact args.build .intro len (fun _ => .node) rfl grant
  | call _ _ _ args fn invoke => exact args.call fn invoke
  | split _ get safe ex _ len clear x t => exact simSplit x get safe ex t len clear
  | dispatch gather _ _ x pick => exact simDispatch gather x pick
  | nil =>
    refine ⟨rfl,?_⟩
    intro p g bs _ a xs tail rel lay ok
    exact ⟨a,xs,rel,lay,.refl,ok,.nil⟩
  | cons _ _ xs x => exact xs.cons x
  | select get tag safe ex _ _ clear method feed => exact simSelect get tag safe ex method feed clear
  | done => exact feedDone
  | direct _ _ call next => exact feedDirect call next
  | erased _ _ _ a b next => exact feedErased a b next
  | recurse on _ gather _ _ _ call pick recCall next => exact feedRec on call gather pick recCall next
  | _ =>
    intros
    rename_i get len safe ex allow _ clear body
    exact simApply get len safe ex allow body clear

/-- The same execution supplies both the final history and the ownership path. -/
theorem Eval.path {r world v share} (ev : Eval share [] [] r world [] v) :
    ∃ a, Corresponds share r.lower.program world a ∧
      Path share r.lower.program.blocks ⟨[],[],r.lower.program.entry⟩ ⟨a,[⟨linear,v⟩],[]⟩ := by
  let p := r.lower.program
  have win : Window p [] (r.lower.code [] []).2 := fun _ _ _ => rfl
  obtain ⟨a,ys,rel,_,fix,_,path⟩ := ev.simulate p [] [] win [] [] []
    ⟨rfl,by simp [Records]⟩ ⟨.nil,by simp⟩ (by simp [SlotsOK])
  have eq := List.length_eq_zero_iff.mp fix.size
  subst ys
  rw [List.append_nil] at path
  exact ⟨a,rel,path⟩

theorem evalTrace : BackEnd := by
  intro r world v share ev
  obtain ⟨_,rel,path⟩ := ev.path
  exact Path.realizes rel.records path

end Yuta.Memory
