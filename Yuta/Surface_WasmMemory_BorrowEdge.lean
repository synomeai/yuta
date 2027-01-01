import Yuta.Surface_WasmMemory_Composition

open Yuta (Paired)
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
open Pool
variable {ts : Types} {j : Nat} {args : List Operand} {sig : Signature} {entry : Option Nat}
  {tail : Bool} {copies : Copies} {s : State} {ns : Bank} {w : Workers}

def Guard (defs : Shapes) (entry : Option Nat) (tail : Bool) : Option String → Operand → Prop
  | none, _ => True
  | some k, .const n => Pool.immediate defs k n = true
  | some _, .var v => tail = true ∧ entry.any (v < ·) = true

theorem target_guard (hit : ts.fns[j]?.join = some sig)
    (changed : ((target ⟨ts,.borrow,entry⟩ j args tail).run copies).1 ≠ j) :
    Paired (Guard ts.defs entry tail) sig.args args := by
  simp [target,hit,StateT.run,show (IR.Mode.borrow == IR.Mode.borrow) = true from rfl] at changed
  split at changed
  · next len =>
      generalize sig.args = ks at len changed ⊢
      generalize false = flag at changed
      induction ks generalizing args flag with
      | nil => cases args <;> simp_all only [List.length_nil,List.length_cons] <;> first | exact .nil | omega
      | cons k ks ih =>
        cases args with
        | nil => simp at len
        | cons x xs =>
          simp only [List.length_cons,Nat.succ.injEq] at len
          cases k <;> cases x <;> simp [List.forIn_cons] at changed
          all_goals first
            | exact .cons trivial (ih len _ changed)
            | split at changed
          all_goals first
            | exact .cons (by assumption) (ih len _ changed)
            | exact False.elim (changed rfl)
  · exact False.elim (changed rfl)

def Old (h : Heap) (xs : Bank) := ∀ x ∈ xs, x.ptr < h.entry

-- The entry ABI describes the entire reachable tree, not just the root.
def Parameters (defs : Shapes) (s : State) (ns : Bank) (entry : Option Nat)
    (row : Row) (args : List Operand) :=
  ∀ key v, (some key,Operand.var v) ∈ row.zip args → entry.any (v < ·) = true →
    ∃ xs, Datum (layout defs) s.heap.start ns (.tree key) (eval s (.var v)) xs ∧ Old s.heap xs

theorem guarded_args {defs row}
    (check : Paired (Guard defs entry tail) row args)
    (bounds : Bounds s) (small : BoundedConstants defs s.heap.start)
    (params : tail = true → Parameters defs s ns entry row args) :
    ∃ xs, Tuple (layout defs) s.heap.start ns (row.map erased) (args.map (eval s)) xs ∧
      Old s.heap xs ∧ (tail = false → xs = []) := by
  induction check with
  | nil => exact ⟨[],.nil,by simp [Old]⟩
  | @cons k op ks rest ok _ ih =>
    obtain ⟨ys,tuple,old,empty⟩ := ih (fun t key v m => params t key v (List.mem_cons_of_mem _ m))
    have lt : (eval s op).1 < modulus := by
      cases op with
      | var => exact bounds _
      | const j => exact (word j).isLt
    cases k with
    | none => exact ⟨_,.cons (.num lt) tuple,old,empty⟩
    | some key =>
      cases op with
      | const n =>
        have tree : Tree defs s.heap.start (.cell key) (eval s (.const n)).1 [] := by
          simp only [eval,word,Nat.mod_eq_of_lt (small key n ok).2]
          exact .imm (small key n ok).1 ok
        exact ⟨_,.cons ⟨by simp,tree,by simp,lt⟩ tuple,old,empty⟩
      | var v =>
        obtain ⟨xs,d,prev⟩ := params ok.1 key v (by simp) ok.2
        exact ⟨_,.cons d tuple,fun x m => (List.mem_append.mp m).elim (prev x) (old x),
          by simp [ok.1]⟩

theorem Old.linear {h xs} (old : Old h xs) : Linear h.entry xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (fun _ _ => .inr (old x (by simp))) (ih (fun y m => old y (by simp [m])))

variable {i : Nat} {ss : Bank} {Γ : Env}

theorem crossing (hit : ts.fns[j]?.join = some sig)
    (edge : ((target ⟨ts,.borrow,entry⟩ j args tail).run copies).1 = i)
    (changed : i ≠ j) (decl : w.fns[i]?.join = some sig) (defs : ts.defs = w.defs)
    (good : Good s.heap) (sizes : w.Registered s.heap) (bounds : Bounds s)
    (small : BoundedConstants w.defs s.heap.start) (back : Backed s.heap ns)
    (params : Parameters w.defs s ns entry sig.args args)
    (sub : ss ⊆ ns) (pub : ∀ x ∈ ss, x.privateCell = false)
    (locals : Locals w.dataLayout (view (w.start i s.heap (args.map (eval s)))) ss Γ) :
    w.FromBorrow i s.heap (args.map (eval s)) sig w.dataLayout Γ ns ss ∧
    ∃ xs, Tuple (layout w.defs) s.heap.start ns (sig.args.map erased) (args.map (eval s)) xs ∧
      Old s.heap xs := by
  have guarded := target_guard hit (edge.symm ▸ changed : ((target ⟨ts,.borrow,entry⟩ j args tail).run copies).1 ≠ j)
  rw [defs] at guarded
  obtain ⟨xs,tuple,old,_⟩ := guarded_args guarded bounds small (fun _ => params)
  exact ⟨⟨good,sizes,small,decl,back,⟨xs,tuple,old.linear⟩,sub,pub,locals⟩,xs,tuple,old⟩

-- Reclassifying a cell preserves its address, generation and payload.
def withFlag (flag : Cell → Bool) (x : Cell) : Cell := {x with privateCell := flag x}

theorem backed_flags {h : Heap} (back : Backed h ns) (flag : Cell → Bool)
    (internal : ∀ x ∈ ns, flag x = true → h.entry ≤ x.ptr → h.outside x.ptr = false) :
    Backed h (ns.map (withFlag flag)) := by
  constructor
  · rw [List.map_map]; exact back.unique
  intro x m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  have live := back.valid y my
  exact ⟨live.live,live.gen,internal y my,live.words⟩

abbrev publish := withFlag (fun _ => false)

theorem published {h : Heap} (back : Backed h ns) : Backed h (ns.map publish) :=
  backed_flags back _ (by simp)

-- Forget ownership without changing any address, epoch or payload.
theorem rejoin {defs row h t ys spent} (reply : Reply defs h ns spent [] row t ys)
    (before : Backed h ns) (prev : Old h spent) :
    ∃ bs gained, Tuple (layout defs) t.start bs (row.map erased) ys gained ∧
      Good t ∧ Frame h t ∧ Backed t (bs.map publish) ∧
      ns.map publish ⊆ bs.map publish ∧ gained.map publish ⊆ bs.map publish ∧
      ∀ x ∈ ns, t.epoch x.ptr = h.epoch x.ptr ∧
        ∀ j < x.width, t.mem (addr x.ptr j) = h.mem (addr x.ptr j) := by
  obtain ⟨bs,gained,flow,placed,tuple,_,keep⟩ := reply.retained before
  have retain := fun x m => keep x m (by by_cases hx : x ∈ spent; exact .inr (prev x hx); exact .inl hx)
  exact ⟨bs,gained,tuple,flow.good,flow.frame,published (front placed),
    List.map_subset _ (fun x m => (retain x m).1),List.map_subset _ tuple.present,
    fun x m => (retain x m).2⟩

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
