import Yuta.Surface.WasmMemory.ManySteps
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

variable {ts : Types} {u z : View} {ns bs xs ss : Bank} {s t : State} {ms : List Phase}
  {r v d : Nat} {c : Context} {api : Interface} {ys : List Value} {tail : List Task}
  {D : Layout} {a b : Facts} {Γ : Env} {plan : PoolPlan} {l : List Task}

theorem tag_source_live {key : String}
    (forest : Forest ts.defs (view s) a ns) (good : Good s.heap)
    (root : a.roots.lookup r = some (.cell key)) (young : s.heap.entry ≤ s.val r) :
    ∃ x ∈ ns, Ref (view s) r x := by
  obtain ⟨xs,tree,sub,cur⟩ := forest.get root
  generalize eq : (view s).val r = p at tree
  cases tree with
  | imm small =>
    have lt := Nat.lt_of_lt_of_le small (Nat.le_trans good.table good.entry)
    rw [← eq] at lt; exact False.elim (Nat.not_lt_of_ge young lt)
  | cell => exact ⟨_,sub (by simp),eq.symm,cur _ _ rfl⟩

theorem Notes.saved {args : List Operand} {j : Nat} {key : Option String}
    (track : Notes Γ d args ms) (clean : Clear Γ d) (words : Bounds s)
    (e : setExp c s d (.make (.const j::args) key) = .ok t)
    (placed : Backed t.heap (update c.plan api (view s) ns (view t) ys
      (.ins (.set d (.make (.const j::args) key))::tail))) :
    Saved ts (view t) (update c.plan api (view s) ns (view t) ys
      (.ins (.set d (.make (.const j::args) key))::tail)) ms [] := by
  induction track with
  | nil => exact .nil
  | @cons src name i rest mem get _ ih =>
    refine .memo ⟨?_,?_⟩ ih
    · intro x m ref
      let data := (Operand.const j::args).map fun op => (arg (view s) op).1
      let y := freshCell ((view t).val d) ((view t).gen d) data
      have eq : x = y := bank_unique placed.unique m List.mem_cons_self ref.1
      subst x
      refine ⟨word (s.val src),?_,?_⟩
      · simp [y,freshCell,data,List.getElem?_map,get,arg,view]
      · simp only [setExp,build,next] at e
        split at e <;> cases e
        simp [view,Path.bind,put_ne (clean src name mem),barrier,word,Nat.mod_eq_of_lt (words src)]
    · simp only [setExp,build,next] at e
      split at e <;> cases e
      simp [view,Path.bind,barrier]

theorem Saved.findMemo {i src : Nat} (saved : Saved ts u ns ms xs)
    (mem : Phase.memo r i src ∈ ms) : Memo u ns r i src := by
  induction saved with
  | nil => contradiction
  | memo h _ ih =>
    rcases List.mem_cons.mp mem with eq|m
    · cases eq; exact h
    · exact ih m
  | pending _ _ _ _ ih | active _ _ _ ih | target _ _ ih => exact ih (by simpa using mem)

theorem Learn.locals {i j : Nat} {Δ : Env} {k : Option String} {w : Word}
    (learn : Learn Γ ms r i d k Δ) (clear : Clear Γ d)
    (locals : Locals D (view s) ss Γ) (saved : Saved ts (view s) ns ms xs)
    (slot : Slot (view s) ns r v j i w (some (slots ts.info v j)))
    (back : Backed s.heap ns) (sub : ss ⊆ ns) :
    Locals D (view (Path.bind s d w.val (s.heap.epoch w.val))) ss Δ := by
  cases learn with
  | skip => exact locals.shift (bind_shift (ns := ns)) clear
  | @shared src key mem hit =>
    have memo := saved.findMemo hit
    have eq : w.val = s.val src := by
      rcases slot with ⟨x,m,ref,_,data⟩ | ⟨z,m,root,_,_,_,_,_,_,val⟩
      · obtain ⟨_,h,p⟩ := memo.1 x m ref
        rw [data] at h; cases h; exact p
      · rw [← val]; exact memo.2 z m root
    intro q name member
    rcases List.mem_cons.mp member with pair|other
    · cases pair
      simp only [view,Path.bind,put_at]
      refine ⟨by rw [eq]; exact (locals src key mem).1,?_⟩
      intro x m p; rw [← p]; exact (back.valid x (sub m)).gen
    · exact locals.shift (bind_shift (ns := ns)) clear q name other

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
