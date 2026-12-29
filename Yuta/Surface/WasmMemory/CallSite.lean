import Yuta.Surface.WasmMemory.LocalFlow
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool
variable {h t u : Heap} {ns bs cs extra spent gained : Bank} {s z : State}
  {ts : Types} {a b : Facts} {abi : Targets} {c : Context} {k l : List Task}
  {p : UnpackTable} {w : Workers} {i : Nat} {sig : Signature} {vs ys : List Value}

def resumeAt (s : State) (ds : List Nat) (h : Heap) (ys : List Value) :=
  assign {barrier s with heap := h} ds ys

-- The continuation agrees with the single-body machine on every
-- successful direct call, independently of the choice of output ledger.
theorem resume_call {ds : List Nat} {req : Request}
    (success : c.invoke s.heap req = .ok (h,ys)) :
    call c s ds req none = .ok (resumeAt s ds h ys) := by
  simp [call,success,release,Path.next,resumeAt]

theorem resume_heap {ds} : (resumeAt s ds h ys).heap = h := (assign_eq _ _ _).1

theorem site {Γ ms ds id args} {D : Layout}
    (code : Program abi ts Γ a ms k)
    (eq : k = .ins (.call ds id args)::l)
    (constants : BoundedConstants ts.defs s.heap.start) (words : Bounds s)
    (res : Resource D ts a (view s) ns Γ ms) (good : Good s.heap)
    (back : Backed s.heap ns) :
    ∃ sig spent b, ts.fns[id]?.join = some sig ∧
      scan ts a (.call ds id args) = .ok b ∧
      Tuple (layout ts.defs) s.heap.start ns (sig.args.map erased) (args.map (eval s)) spent ∧
      Linear s.heap.entry spent ∧
      ∀ h ys, Reply ts.defs s.heap ns spent extra sig.result h ys →
        ∃ bs, Flow s.heap ns h bs ∧ Backed h (bs ++ extra) ∧
          mark abi D ts b l (view (resumeAt s ds h ys)) bs := by
  induction code with
  | reorder _ p _ ih => exact ih eq (res.permute p)
  | @direct _ a b t ms ds' id' args' input output _ _ nd decl target moved clear dest ok next _ =>
      cases eq
      have same : eval s = arg (view s) := by funext op; cases op <;> rfl
      rw [same]
      obtain ⟨_,roots,sub,lin⟩ := res.forest
      obtain ⟨spent,rest,inp,remaining,p⟩ := move_args (u := view s) constants words moved nd roots sub
      have separated := linear_perm p lin
      refine ⟨_,spent,b,decl,ok,inp,(List.pairwise_append.mp separated).1,?_⟩
      intro h ys reply
      obtain ⟨bs,gained,flow,full,output,ex⟩ := reply.witness
      have placed := front full
      have st := flow.start
      refine ⟨bs,flow,full,?_⟩
      unfold resumeAt
      obtain ⟨keep,sep⟩ := ex.frame (rest := rest) good back
        placed output.present
        (fun _ m => sub (p.mem_iff.mp (List.mem_append_right spent m))) separated
      have ent := flow.frame.entry
      let z := {barrier s with heap := h}
      have old : Roots ts.defs (view z) t.roots rest :=
        roots_keep (D := layout ts.defs) remaining st (fun _ _ _ => ⟨rfl,rfl⟩)
      rw [← ent] at sep
      obtain ⟨small,forest⟩ := install (s := z) words dest output old keep sep
      obtain ⟨ss,_,locals,_,stock⟩ := res
      have shared : ss ⊆ bs := by
        intro x m
        apply ex.kept x (stock.shared m)
        left
        intro mem
        have own := roots.internal x (p.mem_iff.mp (List.mem_append_left _ mem))
        rw [stock.publicCells _ m] at own; contradiction
      refine ⟨by simp only [view,(assign_eq _ _ _).1,st]; exact constants,small,_,_,next,
        ss,[],?_,.nil,shared,stock.publicCells,by simp,?_⟩
      · exact Locals.assign (s := z) (ys := ys)
          (locals.keep st (fun _ _ _ => ⟨rfl,rfl⟩)) clear (congrArg Heap.start (assign_eq ds ys z).1) rfl rfl
      simp only [view,(assign_eq _ _ _).1] at forest ⊢; exact forest
  | _ => cases eq

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
