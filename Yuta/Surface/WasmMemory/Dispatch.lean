import Yuta.Surface.WasmMemory.ManySteps
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

variable {ts : Types} {u z : View} {ns bs xs ss : Bank} {s t : State} {ms : List Phase}
  {r v d : Nat} {c : Context} {api : Interface} {ys : List Value} {tail : List Task}
  {D : Layout} {a b : Facts} {Γ : Env} {plan : PoolPlan} {l : List Task}

variable {row : Row} {bs' rest : Bank} {ws : List Word} {rs : List (Nat × Root)}
  {ds : List Nat} {abi : Targets} {j : Word}

def unpackValues (h : Heap) (ws : List Word) := ws.map fun w => (w.val,h.epoch w.val)

theorem captures (ch : Children ts.defs s.heap.start row ws xs)
    (back : Backed s.heap ns) (sub : xs ⊆ ns) :
    Tuple (layout ts.defs) s.heap.start ns (row.map erased) (unpackValues s.heap ws) xs := by
  induction row generalizing ws xs with
  | nil => cases ch; exact .nil
  | cons k row ih =>
    cases ch with
    | skip h =>
      exact .cons ⟨[],by simp,by simp,by simp,.num,by simp [CurrentAt],Fin.isLt _⟩ (ih h sub)
    | @child key _ _ left _ w tree tail =>
      obtain ⟨inc,rem⟩ := List.append_subset.mp sub
      refine .cons ⟨[],by simp,by simp,inc,.tree tree,⟨?_,by simp⟩,w.isLt⟩ (ih tail rem)
      intro x more e
      subst left
      have eq := tree_head tree
      exact (back.valid x (inc (by simp))).gen.trans (congrArg s.heap.epoch eq.symm)

theorem receive (words : Bounds s) (back : Backed s.heap ns)
    (stock : Stock (layout ts.defs) (view s) ns ss rs xs)
    (locals : Locals D (view s) ss Γ) (clear : ∀ q ∈ ds, Clear Γ q)
    (ch : Children ts.defs s.heap.start row ws xs)
    (dest : attach ds row rs = some b.roots)
    (st : t.heap.start = s.heap.start) (ent : t.heap.entry = s.heap.entry)
    (vl : t.val = (assign (barrier s) ds (unpackValues s.heap ws)).val)
    (gn : t.gen = (assign (barrier s) ds (unpackValues s.heap ws)).gen) :
    Bounds t ∧ Resource D ts b (view t) ns Γ [] := by
  obtain ⟨rest,roots,sub,lin⟩ := stock.rest
  obtain ⟨bound,zs,tr,m,sep⟩ := install (s := barrier s) words dest
    (captures (ts := ts) ch back stock.present)
    (roots_keep (D := layout ts.defs) roots rfl (fun _ _ _ => ⟨rfl,rfl⟩)) sub lin
  refine ⟨by unfold Bounds; rw [vl]; exact bound,ss,[],?_,.nil,stock.shared,stock.publicCells,
    by simp,zs,?_,m,?_⟩
  · exact Locals.assign (s := barrier s) (ys := unpackValues s.heap ws)
      (locals.keep rfl (fun _ _ _ => ⟨rfl,rfl⟩)) clear st vl gn
  · refine roots_keep (D := layout ts.defs) tr ?_ (fun _ _ _ => ⟨congrFun vl _,congrFun gn _⟩)
    simp only [view,(assign_eq _ _ _).1,barrier,st]
  · simp only [view,ent,List.nil_append]; exact sep

theorem dispatch {op : Operand}
    (calls : Calls (layout ts.defs) abi api c.invoke)
    (words : Bounds s) (g : Good s.heap) (back : Backed s.heap ns)
    (res : Resource D ts a (view s) ns Γ [.target r j row.length])
    (nd : (a.roots.map Prod.fst).Nodup) (root : a.roots.lookup r = some (.closure row))
    (clear : ∀ q ∈ d::ds, Clear Γ q) (target : (j,row.length) ∈ abi.unpack) (hit : widths c.plan d r = [row.length+1])
    (dest : attach (d::ds) row (a.roots.filter (·.1 != r)) = some b.roots)
    (ok : scan ts a (.callPtr (d::ds) (.var r) [op]) = .ok b)
    (step : Step c s (.ins (.callPtr (d::ds) (.var r) [op])::tail) t l) :
    l = tail ∧ t.heap.start = s.heap.start ∧ Bounds t ∧ Resource D ts b (view t)
      (update c.plan api (view s) ns (view t) ys (.ins (.callPtr (d::ds) (.var r) [op])::tail)) Γ [] := by
  obtain ⟨used,roots,sub,lin⟩ := res.forest
  obtain ⟨ss,_,locals,saved,orig⟩ := res
  cases saved with
  | target known =>
    obtain ⟨_,rest,tree,cur,remaining,p⟩ := pick roots nd root
    generalize eq : (view s).val r = q at tree
    cases tree with
    | @closure _ x k ws children data own ch =>
      have inc := List.append_subset.mp (show (x::children) ++ rest ⊆ ns from
        fun _ m => sub (p.mem_iff.mp m))
      have stock : Stock (layout ts.defs) (view s) ns ss (a.roots.filter (·.1 != r)) (x::children) :=
        ⟨orig.shared,orig.publicCells,inc.1,rest,remaining,inc.2,linear_perm p lin⟩
      have ref : Ref (view s) r x := ⟨eq.symm,cur x children rfl⟩
      have mem := inc.1 (show x ∈ x::children by simp)
      obtain ⟨_,h,_⟩ := known x mem ref
      rw [data] at h; cases h
      have live := back.valid _ mem
      have rd := header_read g live ref data
      have ptr : s.val r = x.ptr := eq
      have gen : s.gen r = x.gen := ref.2.symm
      obtain ⟨_,_,_,_,_,clean,_,_⟩ := scan_ptr ok
      cases step with
      | indirect get success =>
        simp only [request,rd] at get
        cases get
        unfold call at success
        split at success <;> try contradiction
        next h out e =>
          have same := calls.unpack _ _ _ _ rfl e
          subst h
          have values := (calls.unpacked _ _ target).reply _ _ _ (eval s op) _ out g live data ch.length
            (by simpa only [Cell.ref,eval,List.map_cons,List.map_nil,ptr,gen] using e)
          subst out
          simp only [release,assign_other clean,(assign_eq _ _ _).1,barrier,callPtr,hit,
            reclaim,ptr] at success
          by_cases old : x.ptr < s.heap.entry
          · simp only [old,↓reduceIte,next] at success
            cases success
            simp only [update,eq,show ¬ (view s).entry ≤ x.ptr from Nat.not_le_of_lt old,↓reduceIte]
            exact ⟨trivial,trivial,receive words back stock.forget locals clear ch dest rfl rfl rfl rfl⟩
          · have young : (view s).entry ≤ x.ptr := Nat.le_of_not_lt old
            simp only [old,↓reduceIte] at success
            cases pk : park s.heap x.ptr (row.length+1) with
            | trap | violation => rw [pk] at success; contradiction
            | ok h q =>
              rw [pk] at success; cases success
              obtain ⟨_,_,rfl,rfl⟩ := park_inv pk
              simp only [update,eq,young,↓reduceIte]
              exact ⟨trivial,rfl,receive words (back.filter (fun z => z.ptr != x.ptr))
                (stock.drop back.unique own young) locals clear ch dest rfl rfl rfl rfl⟩

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
