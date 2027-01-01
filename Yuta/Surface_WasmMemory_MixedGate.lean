import Yuta.Surface_WasmMemory_MixedCheck
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {D : Schema} {h t : Heap} {ns bs : Bank} {ks : List IR.Kind} {vs : List Value}
  {i j n : Nat} {s : State} {Γ : List Fact} {args : List Operand} {f : IR.Sig}
  {out : Workers.Outcome}

variable {scope : Scope} {m : Image} {front : Bool} {r : Nat}

theorem direct (c : CheckedOn m scope) (a : Borrow.Valid m.D s ns Γ) (reg : Reg m s.heap)
    (allow : scope.has j = true) (ok : gate m i front j args = true) (first : front = true → s.heap.entry = s.heap.top)
    (route : Route m.D Γ none j args ks) :
    Ready m scope (.enter j s.heap (args.map (eval s))) s.heap ns ks := by
  cases route with
  | @direct _ _ f hit plain inputs =>
    unfold gate at ok
    split at ok
    · next ordinary =>
      exact .plain allow hit ordinary a.world a.small reg (operands inputs a)
        (fun e => False.elim (plain e)) (fun e => False.elim (by simp [e] at ok))
    next sg decl =>
      obtain ⟨_,row,_,slots,_⟩ := c.copy _ _ _ hit decl
      rcases Bool.or_eq_true_iff.mp ok with lit | old
      · obtain ⟨xs,tuple,prev,_⟩ := guarded_args (pass_guard lit) a.bounds reg.2
          (ns := ns.map publish) (by simp [Parameters])
        refine .worker (bs := ns.map publish) (ss := ns.map publish)
          ⟨a.world.good,reg.1,reg.2,decl,published a.world.back,⟨xs,tuple,prev.linear⟩,
          List.Subset.refl _,?_,locals c.compat (operands inputs a).publishAll slots⟩
          tuple prev a.world.back ?_ hit
          (by intro x m; obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; exact .inr rfl)
          a.small (operands inputs a).publishAll
        · intro _ mem; obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem; rfl
        · rw [List.map_map]; rfl
      · simp only [Bool.and_eq_true,List.isEmpty_iff] at old
        have e := first old.1.1
        have params := parameters c.compat a e inputs (some (m.w.body i).params)
        rw [← row] at params
        obtain ⟨xs,tuple,prev,_⟩ := guarded_args (pass_guard old.2) a.bounds reg.2 (fun _ => params)
        refine .worker (bs := ns.map claim) (ss := [])
          ⟨a.world.good,reg.1,reg.2,decl,(before a.world e).1,⟨xs,tuple,prev.linear⟩,
          by simp,by simp,by simp [old.1.2,Locals]⟩ tuple prev a.world.back ?_ hit
          (fun _ mem => .inl ((before a.world e).2 _ mem)) a.small ((operands inputs a).withFlags (fun _ => true))
        rw [List.map_map]; rfl

theorem indirect (c : CheckedOn m scope) (a : Borrow.Valid m.D s ns Γ) (reg : Reg m s.heap)
    (allow : scope.indirect = true) (route : Route m.D Γ (some r) 0 args ks) :
    ∃ q, request s r args = .ok q ∧ Ready m scope (.enter q.id s.heap q.args) s.heap ns ks := by
  cases route with
  | ptr root agree typed =>
    have g := root.typed a
    obtain ⟨j,f,x,ws,eq,mx,data,rd,small,hit,role,kind,edges⟩ :=
      closure g a.world.good a.world.back
    obtain ⟨input,output⟩ := agree _ _ hit role kind
    have ordinary : m.w.fns[j]?.join = none := by
      cases e : m.w.fns[j]?.join with
      | none => rfl
      | some sg => exact False.elim ((c.copy _ _ _ hit e).1 role)
    change load s.heap (s.val r) 0 (s.gen r) = _ at rd
    unfold request
    simp only [rd,small]
    rw [← output]
    refine ⟨_,rfl,.plain (c.closures allow _ _ hit role) hit ordinary a.world a.small reg ?_
      (fun _ => ⟨_,_,rfl,x,mx,j,ws,eq,data,edges⟩) ?_⟩
    · rw [input]; exact .cons g (operands typed a)
    · intro e
      simp [Image.publicAt,hit,role] at e
      contradiction

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
