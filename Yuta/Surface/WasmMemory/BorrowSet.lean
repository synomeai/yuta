import Yuta.Surface.WasmMemory.BorrowFacts

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow

inductive Set (D : Schema) (Γ : List Fact) (d : Nat) : Exp → List Fact → Prop where
  | bin {op x y k} (number : k = IR.Kind.num ∨ k = .byte) :
      Set D Γ d (.bin op x y) (.slot d k::Γ)
  | make {n xs key k row} (head : Header D k n row) (small : n < modulus)
      (size : xs.length+1 < limit) (args : Paired (Has D Γ) row xs) :
      Set D Γ d (.make (.const n::xs) key) (.slot d k::Γ)
  | tag {r key own rows} (arg : Has D Γ (.data key own) (.var r)) (ne : r ≠ d)
      (look : D.shapes.lookup key = some rows) :
      Set D Γ d (.tag (.var r)) (.tag d r rows::.slot d .num::Γ)
  | load {r row i k} (m : Fact.opened r row ∈ Γ) (field : row[i]? = some k) :
      Set D Γ d (.load (.var r) (8*(i+1))) (.slot d k::Γ)

variable {D : Schema} {h u : Heap} {ns bs : Bank} {k : IR.Kind} {Γ Δ : List Fact}
  {v : Value} {s t : State} {d r i : Nat} {c : Context}
  {ks : List IR.Kind} {vs : List Value} {ds : List Nat} {args : List Operand}


def Post (D : Schema) (s : State) (ns : Bank) (Δ : List Fact) : RunM State → Prop
  | .ok t => ∃ bs, Growth s.heap ns t.heap bs ∧ Valid D t bs Δ
  | .error why => Workers.Allowed why

theorem trap_allowed (u : Heap) : Workers.Allowed (.trap u) :=
  ⟨(by intro _ e; cases e),(by intro e; cases e)⟩

theorem Set.safe {e} (rule : Set D Γ d e Δ) (fresh : Fresh Γ d)
    (a : Valid D s ns Γ) (empty : c.plan.sites = []) :
    Post D s ns Δ (setExp c s d e) := by
  have w := a.world
  cases rule with
  | @bin op x y k number =>
    simp only [setExp]; split
    · next n ok =>
      have lt : (eval s x).1 < modulus := by
        cases x with
        | var => exact a.bounds _
        | const n => exact (word n).isLt
      have typ : Typed D s.heap.start ns k (n,0) := by
        rcases number with rfl|rfl
        · exact ⟨.num,op_bound lt ok,by intros; contradiction⟩
        · exact ⟨.byte,op_bound lt ok,by intros; contradiction⟩
      exact ⟨_,.refl w,a.bind fresh typ⟩
    · exact trap_allowed _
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
  | @tag r key own rows arg ne look =>
    obtain ⟨j,row,bound,read,branchEq,hit,payload⟩ := inspect (arg.typed a) w.good w.back look
    change Memory.tag s.heap (s.val r) (s.gen r) [] = _ at read
    have blank : widths c.plan d r = [] := by simp [widths,empty]
    simp only [setExp,blank,openTag,read,next]
    have typ : Typed D s.heap.start ns .num (j,0) := ⟨.num,bound,by intros; contradiction⟩
    have next := a.bind fresh typ
    refine ⟨_,.refl w,next.world,next.small,next.bounds,?_⟩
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
    exact ⟨_,.refl w,a.bind fresh typ⟩

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
