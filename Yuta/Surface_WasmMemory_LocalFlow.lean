import Yuta.Surface_WasmMemory_Flow
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool
variable {h t u : Heap} {ns bs cs extra spent gained : Bank} {s z : State}
  {ts : Types} {a b : Facts} {abi : Targets} {c : Context} {k l : List Task}
  {p : UnpackTable} {w : Workers} {i : Nat} {sig : Signature} {vs ys : List Value}

theorem fresh_origin {words : List Nat} {g : Grow} {q : Nat}
    (e : make h true words g = .ok t q) :
    h.top ≤ t.top ∧ (h.top ≤ q ∨ h.epoch q < t.epoch q) := by
  obtain ⟨_,d,_,rfl⟩ := make_inv e
  rcases reserve_cases d with ⟨_,rfl,rfl⟩ | ⟨_,_,rfl⟩
  · exact ⟨Nat.le_add_right _ _,.inl (Nat.le_refl _)⟩
  · exact ⟨Nat.le_refl _,.inr (by simp [takeHead,put_at])⟩

theorem drop_suffix {r : Nat} (back : Backed s.heap (ns ++ extra))
    (ref : ∃ x ∈ ns, Ref (view s) r x) :
    removeAt (ns ++ extra) (s.val r) = removeAt ns (s.val r) ++ extra := by
  obtain ⟨x,m,ptr,_⟩ := ref
  have unique := back.unique
  rw [List.map_append,List.nodup_append] at unique
  unfold removeAt
  rw [List.filter_append]
  congr 1
  apply List.filter_eq_self.mpr
  intro y n
  have ne := unique.2.2 _ (List.mem_map_of_mem (f := Cell.ptr) m)
    _ (List.mem_map_of_mem (f := Cell.ptr) n)
  change x.ptr = s.val r at ptr
  simpa [ptr] using Ne.symm ne

theorem shrink {r : Nat} {test : Prop} [Decidable test]
    (back : Backed s.heap (ns ++ extra)) (safe : Safe c s) (effect : Preserves c s z)
    (ready : test → s.heap.entry ≤ s.val r ∧ ∃ x ∈ ns, Ref (view s) r x ∧ x.privateCell = true)
    (change : z.heap ≠ s.heap → test ∧ Returned s z r) :
    let out := if test then removeAt ns (s.val r) else ns
    Flow s.heap ns z.heap out ∧ Backed z.heap (out ++ extra) := by
  dsimp only
  split
  · next yes =>
    obtain ⟨ge,y,my,ref,ownY⟩ := ready yes
    have keep : ∀ x ∈ ns, (x.ptr < s.heap.entry ∨ x.privateCell = false) → x ∈ removeAt ns (s.val r) := by
      intro x m lt
      have ne : x.ptr ≠ s.val r := by
        intro eq
        rcases lt with old | pub
        · omega
        have same := bank_unique (front back).unique m my (eq.trans ref.1.symm)
        rw [same,ownY] at pub; contradiction
      simp [removeAt,m,ne]
    have sub : removeAt ns (s.val r) ⊆ ns := fun _ m => (List.mem_filter.mp m).1
    rw [← drop_suffix (r := r) back ⟨y,my,ref⟩]
    by_cases eq : z.heap = s.heap
    · rw [eq]
      exact ⟨⟨safe.1,.refl _,rfl,rfl,Nat.le_refl _,keep,fun _ m => .inl (sub m)⟩,back.filter _⟩
    obtain ⟨_,own,_,e,_⟩ := (change eq).2
    refine ⟨⟨effect.1.1,effect.2,by rw [e]; rfl,by rw [e]; rfl,by rw [e]; exact Nat.le_refl _,
      keep,fun _ m => .inl (sub m)⟩,?_⟩
    rw [e]; exact back.park safe.1 own
  · next no =>
    have eq : z.heap = s.heap := Classical.byContradiction fun ne => no (change ne).1
    rw [eq]; exact ⟨.refl safe.1,back⟩

theorem local_flow (valid : p.Valid abi) (ctx : c.invoke = p.invoke)
    (safe : Safe c s) (back : Backed s.heap (ns ++ extra))
    (sh : Shape ts (UnpackTable.interface abi) a k (view s) ns)
    (step : Step c s k z l) (ok : audit ts a s k = .ok b) (record : Recorded c.plan b.log)
    (answer : Receipt) :
    let out := update c.plan (UnpackTable.interface abi) (view s) ns (view z) answer k
    Flow s.heap ns z.heap out ∧ Backed z.heap (out ++ extra) := by
  have calls : Calls (layout ts.defs) abi (UnpackTable.interface abi) c.invoke := by
    rw [ctx]; exact valid.calls _
  have effect := step_effect calls.success safe step
  have same : ∀ u : State, u.heap = s.heap → Flow s.heap ns u.heap ns ∧
      Backed u.heap (ns ++ extra) := by
    intro u eq; rw [eq]; exact ⟨.refl safe.1,back⟩
  cases step with
  | direct success =>
    simp [call,ctx,UnpackTable.direct] at success
  | choose | endCase =>
    have eq : ∀ w j, (Path.arm c.info s w j).heap = s.heap := by intro w j; cases w <;> rfl
    exact same _ (eq _ _)
  | join => exact same _ (assign_eq _ _ _).1
  | set success =>
    rename_i v e
    cases e with
    | load8 => contradiction
    | bin => simp only [setExp] at success; split at success <;> cases success; exact same _ rfl
    | load x =>
      cases x with
      | const => contradiction
      | var =>
        simp only [setExp,next] at success
        split at success <;> try contradiction
        split at success <;> cases success
        exact same _ rfl
    | make ops key =>
      have need : 0 < ops.length ∧ ops.length < limit := sh.operands
      simp only [setExp,build,next] at success
      split at success <;> try contradiction
      next u q e =>
        cases success
        have made := make_safe (xs := ops.map fun x => (eval s x).1) safe.1
          (by simpa using need.1) (by simpa using need.2) true c.grow
        rw [e] at made
        obtain ⟨top,orig⟩ := fresh_origin e
        simp only [update,view,Path.bind,put_at]
        refine ⟨⟨effect.1.1,effect.2,(make_layout e).2,make_sizes e,top,
          fun _ m _ => List.mem_cons_of_mem _ m,?_⟩,back.make safe.1 e made⟩
        intro x m; rcases List.mem_cons.mp m with rfl | m
        · exact .inr orig
        · exact .inl m
    | tag x =>
      cases x with
      | const => contradiction
      | var r =>
        apply shrink (r := r) back safe effect
        · intro yes
          rcases scan_tag (ts := ts) (a := a) (v := v) (r := r) ok with scalar|⟨_,_,root,_⟩
          · exact False.elim (yes.2 (record.shared v (by simp [scalar.2]) r))
          obtain ⟨xs,tr,sub,cur⟩ := sh.forest.get root
          have internal := tr.internal
          generalize ptr : (view s).val r = q at tr
          cases tr with
          | imm lt =>
            have le := Nat.le_trans safe.1.table safe.1.entry
            rw [← ptr] at lt
            exact False.elim (Nat.not_lt_of_ge (Nat.le_trans le yes.1) lt)
          | cell => exact ⟨yes.1,_,sub (by simp),⟨ptr.symm,cur _ _ rfl⟩,internal _ List.mem_cons_self⟩
        · intro ne
          have d := tag_return (v := v) (r := r) (ws := widths c.plan v r) safe.1 success ne
          refine ⟨⟨Nat.le_of_not_lt ?_,d.1⟩,d.2⟩
          intro lt
          simp only [setExp,openTag,next] at success
          split at success <;> try contradiction
          next _ _ e => cases success; exact ne (tag_old lt e)
  | indirect get success =>
    rename_i ds r args req
    obtain ⟨_,d,ds',root,rfl,apart,_⟩ := scan_ptr (ts := ts) (a := a)
      (ds := ds) (r := r) (xs := args) ok
    apply shrink (r := r) back safe effect
    · intro young
      obtain ⟨xs,tr,sub,cur⟩ := sh.forest.get root
      have internal := tr.internal
      generalize ptr : (view s).val r = q at tr
      cases tr
      exact ⟨young,_,sub (by simp),⟨ptr.symm,cur _ _ rfl⟩,internal _ List.mem_cons_self⟩
    · intro ne
      refine ⟨Nat.le_of_not_lt ?_,ptr_return calls.unpack apart get success ne⟩
      intro lt
      change s.val r < s.heap.entry at lt
      unfold call at success
      split at success <;> try contradiction
      next u ys e =>
        have ind : req.indirect = true := by
          unfold request at get; split at get <;> cases get; rfl
        have eq := calls.unpack _ _ _ _ ind e
        subst u
        simp only [release,assign_other apart,(assign_eq _ _ _).1,barrier,callPtr,reclaim,
          lt,↓reduceIte,next] at success
        cases success; contradiction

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
      rw [eval_view]
      obtain ⟨spent,inp,lin,resume⟩ := res.direct constants words good back nd moved clear dest next
      refine ⟨_,spent,b,decl,ok,inp,lin,?_⟩
      intro h ys reply
      obtain ⟨bs,_,flow,full,out,ex⟩ := reply.witness
      exact ⟨bs,flow,full,resume flow.start flow.frame.entry (front full) out ex⟩
  | _ => cases eq

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
