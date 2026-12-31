import Yuta.Surface.WasmMemory.BorrowFacts

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow

variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}

def Post (D : Schema) (s : State) (ns : Bank) (Δ : List Fact) : RunM State → Prop
  | .ok t => ∃ bs, Growth s.heap ns t.heap bs ∧ Valid D t bs Δ
  | .error why => Workers.Allowed why

theorem trap_allowed (u : Heap) : Workers.Allowed (.trap u) :=
  ⟨(by intro _ e; cases e),(by intro e; cases e)⟩

theorem tag_same {p gen j ws n} {t : Heap}
    (plain : tag h p gen [] = .ok h j)
    (ok : tag h p gen ws = .ok t n)
    (safe : p < h.entry ∨ ∃ k, Live t p k) : t = h ∧ n = j := by
  obtain ⟨header,_,effect⟩ := tag_inv ok
  refine ⟨?_,header.trans (tag_inv plain).1.symm⟩
  rcases effect with ⟨same,_⟩ | ⟨ge,w,_,_,parked⟩
  · exact same
  obtain ⟨k,live⟩ := safe.resolve_left (Nat.not_lt_of_ge ge)
  obtain ⟨owned,_,rfl,_⟩ := park_inv parked
  have eq : k = w := live.2.1.symm.trans owned.1.2.1
  subst k
  exact False.elim (live.2.2 (by simp [push]))

-- A non-allocating assignment preserves the same bank. In a mixed plan
-- a successful tag cannot have retired a cell that still backs the bank.
theorem Set.simple {e} (rule : Set D Γ d e Δ) (fresh : Fresh Γ d)
    (a : Valid D s ns Γ) (plain : ∀ xs key, e ≠ .make xs key)
    (protect : c.plan.sites = [] ∨ ∃ t, setExp c s d e = .ok t ∧ Backed t.heap ns) :
    match setExp c s d e with
    | .ok t => t.heap = s.heap ∧ Valid D t ns Δ
    | .error why => Workers.Allowed why := by
  have w := a.world
  cases rule with
  | make => exact False.elim (plain _ _ rfl)
  | @bin op x y k number =>
    simp only [setExp]
    cases ok : op.run (eval s x).1 (eval s y).1 with
    | some n =>
      have lt : (eval s x).1 < modulus := by
        cases x with
        | var => exact a.bounds _
        | const n => exact (word n).isLt
      have typ : Typed D s.heap.start ns k (n,0) := by
        rcases number with rfl|rfl
        · exact ⟨.num,op_bound lt ok,by intros; contradiction⟩
        · exact ⟨.byte,op_bound lt ok,by intros; contradiction⟩
      exact ⟨rfl,a.bind fresh typ⟩
    | none => exact trap_allowed _
  | @tag r key own rows arg ne look =>
    obtain ⟨graph,_,cur⟩ := arg.typed a
    obtain ⟨j,row,bound,read,branchEq,hit,payload⟩ :=
      graph.inspect (fun x m eq => cur x m eq rfl) w.good w.back look
    change Memory.tag s.heap (s.val r) (s.gen r) [] = _ at read
    have run : Memory.tag s.heap (s.val r) (s.gen r) (widths c.plan d r) = .ok s.heap j := by
      rcases protect with empty | ⟨z,step,after⟩
      · simpa only [show widths c.plan d r = [] by simp [widths,empty]] using read
      simp only [setExp,openTag,next] at step
      split at step <;> try contradiction
      next u p made =>
        cases step
        have safe : s.val r < s.heap.entry ∨ ∃ k, Live u (s.val r) k := by
          change Graph _ _ _ _ (s.val r) at graph
          generalize eq : s.val r = q at graph ⊢
          cases graph with
          | imm small => exact .inl (Nat.lt_of_lt_of_le small (Nat.le_trans a.world.good.table a.world.good.entry))
          | node m => exact .inr ⟨_,(after.valid _ m).live⟩
        obtain ⟨rfl,rfl⟩ := tag_same read made safe
        exact made
    simp only [setExp,openTag,run,next]
    have typ : Typed D s.heap.start ns .num (j,0) := ⟨.num,bound,by intros; contradiction⟩
    have next := a.bind fresh typ
    refine ⟨rfl,next.world,next.small,next.bounds,?_⟩
    intro f m
    rcases List.mem_cons.mp m with rfl|m
    · simp only [Fact.holds,afterTag,Path.bind,put_at,put_ne ne,eval,branchEq]
      intro i row' eq h nonempty
      subst i; rw [hit] at h; cases h
      obtain ⟨x,m,ws,e,data,edges⟩ := payload nonempty
      exact ⟨x,m,_,ws,e,data,edges⟩
    · have regs := next.regs f m
      cases f <;> exact regs
  | @load r row i k m field =>
    obtain ⟨x,mx,j,ws,eq,data,edges⟩ := a.regs _ m
    obtain ⟨n,rd,typ,_⟩ := edges.read w.good w.back mx data field
    simp only [eval,Cell.ref,Prod.mk.injEq] at eq
    simp [setExp,read,eq.1,eq.2,rd,next]
    exact ⟨rfl,a.bind fresh typ⟩

theorem Set.safe {e} (rule : Set D Γ d e Δ) (fresh : Fresh Γ d)
    (a : Valid D s ns Γ) (empty : c.plan.sites = []) :
    Post D s ns Δ (setExp c s d e) := by
  have w := a.world
  have simple (plain : ∀ xs key, e ≠ .make xs key) : Post D s ns Δ (setExp c s d e) := by
    have post := rule.simple (c := c) fresh a plain (.inl empty)
    cases step : setExp c s d e <;> rw [step] at post
    · exact post
    · obtain ⟨eq,valid⟩ := post
      exact ⟨ns,by rw [eq]; exact Growth.refl w,valid⟩
  cases rule with
  | @make n xs key k row head small size args =>
    have made := construct (eligible := true) (grow := c.grow) w head small (operands args a)
      (by simpa using size)
    simp only [List.map_map,Function.comp_def] at made
    simp only [setExp,build,List.map_cons,show (eval s (.const n)).1 = n by simp [eval,word,Nat.mod_eq_of_lt small],next]
    split
    · next u p ok =>
      simp only [ok] at made
      obtain ⟨y,growth,typed,_⟩ := made
      have init := a.change (t := {barrier s with heap := u}) growth rfl rfl
      exact ⟨_,growth,init.bind fresh typed⟩
    · exact trap_allowed _
    · next _ bad => simp [bad] at made
  | _ => exact simple (by simp)

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
