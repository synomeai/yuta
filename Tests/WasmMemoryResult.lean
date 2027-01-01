import Tests.WasmMemoryTable
import Yuta.Surface_IRCheck

open Surface.Wasm Memory Memory.Path Pool LinearIR LinearIR.Rows
namespace ResultBank

-- The input ledger is empty. The two heaps have the same top, but the
-- allocator can reuse different children below the new parent.
def base := initial 1 0 [2] (fun _ => word 0)
def first := bump base 2 base.pages
def both := bump first 2 first.pages
def left := push both 8 2
def right := push both 24 2

theorem good : Good left ∧ Good right := by
  have a : Good first := (alloc_fresh (initial_good 1 0 [2] (fun _ => word 0) (by decide))
    (g := {}) (n := 2) (p := 8) (t := first) (by
      unfold alloc; dsimp only
      rw [ite_eq_right (by decide),ite_eq_right (by decide)]
      unfold capacity; rw [ite_eq_left (by decide)]; rfl)).1
  have b : Good both := (alloc_fresh a (g := {}) (n := 2) (p := 24) (t := both) (by
      unfold alloc; dsimp only
      rw [ite_eq_right (by decide),ite_eq_right (by decide)]
      unfold capacity; rw [ite_eq_left (by decide)]; rfl)).1
  exact ⟨(park_good b (p := 8) (n := 2) ⟨⟨by decide,rfl,by decide⟩,rfl⟩ (by decide)).2,
    (park_good b (p := 24) (n := 2) ⟨⟨by decide,rfl,by decide⟩,rfl⟩ (by decide)).2⟩

def sig : Signature := ⟨[],[some "P"]⟩
def ts : Types := {
  defs := [("L",[[none]]),("P",[[some "L",none]])],
  fns := #[some sig],info := {
    sig := {result := [.data "P" true]}
    locals := [(0,.data "L" true),(1,.data "P" true)]
    cells := [(0,"L",0,2),(1,"P",0,3)]}}
def f : Body := ⟨0,1,2,[.set 0 (.make [.const 0,.const 7] (some "L")),
  .set 1 (.make [.const 0,.var 0,.const 9] (some "P"))],.give [.var 1]⟩
example : ownership ts.info = some sig := rfl
#guard (IR.Check.program [("L",[[.num]]),("P",[[.data "L" true,.num]])]
  #[ts.info] #[⟨0,1,2,f.code,[.var 1]⟩]).isOk
#guard (Coverage.classify ts 0 f).isOk

def child (h : Heap) := (build {heap := h} 0 [0,7] {}).toOption.getD {heap := h}
def parent (h : Heap) := (build (child h) 1 [0,(child h).val 0,9] {}).toOption.getD (child h)
def req : Request := ⟨0,[],false⟩
def ys : List Value := [(40,0)]
theorem runs (c : Path.Context) (g : c.grow = {}) (h : Heap) (e : h = left ∨ h = right) :
    Run c f {heap := h} (parent h) (.give ys) := by
  refine ⟨.give [.var 1],.cons (.set (t := child h) ?_) (.cons (.set (t := parent h) ?_) .nil),?_⟩
  all_goals rcases e with rfl|rfl <;> first | exact .give | simp only [setExp,g]; rfl

-- A single bank still cannot witness both successes.
theorem incompatible {bs gained : Bank}
    (bl : Backed (parent left).heap bs) (br : Backed (parent right).heap bs)
    (output : Tuple (layout ts.defs) (parent left).heap.start bs [.tree "P"] ys gained) :
    False := by
  cases output with
  | cons head =>
    have tree := head.shape
    change Tree ts.defs (parent left).heap.start (.cell "P") ((40,0) : Value).1 _ at tree
    generalize p : ((40,0) : Value).1 = q at tree
    cases tree with
    | imm small => subst q; exact (show ¬ 40 < (parent left).heap.start by decide) small
    | @cell _ _ _ _ x ws _ _ _ _ data _ _ =>
      have m := head.present List.mem_cons_self
      have width := (bl.valid x m).live.2.1
      change 40 = x.ptr at p
      rw [← p] at width
      change 3 = x.data.length at width
      have hw := List.getElem?_eq_getElem (show 1 < x.data.length by omega)
      have eq := ((bl.valid x m).words 1 _ hw).trans ((br.valid x m).words 1 _ hw).symm
      rw [← p] at eq
      exact (show word 8 ≠ word 24 by decide) eq

open LinearIR.Rows.Multi

-- Re-run the same allocation through a non-tail caller. Neither the
-- initial ledger nor the result values identify the reused address.
def caller : Body := ⟨0,1,1,[.call [0] 0 []],.give [.var 0]⟩
def table : Workers := {
  defs := ts.defs, fns := #[some sig,some sig], captures := #[]
  body := fun i => if i = 0 then f else caller
  ctx := fun i => ⟨if i = 0 then ts.info else {},⟨[]⟩,Workers.unused,{}⟩
  abi := Coverage.targets ts }
def unpack : UnpackTable := ⟨#[],#[]⟩

theorem checked : table.Checked :=
  Coverage.of_check (Coverage.checkedWorkers table) rfl

theorem valid : unpack.Valid table.abi :=
  Coverage.of_check (Coverage.checkedUnpack unpack table.abi) rfl

theorem nested (h : Heap) (e : h = left ∨ h = right) :
    Reply ts.defs h [] [] [] sig.result (parent h).heap ys := by
  have entry : table.Input 1 h [] sig [] [] [] := by
    refine ⟨rfl,e.elim (fun eq => eq.symm ▸ good.1) (fun eq => eq.symm ▸ good.2),
      ?_,?_,⟨by simp,by simp⟩,.nil,by simp [Linear]⟩
    · intro j sg hit; simp [table,PoolPlan.sizes]
    · intro key j imm
      cases j <;> by_cases l : key = "L" <;> by_cases r : key = "P" <;>
        simp [Pool.immediate,table,ts,List.lookup_cons,l,r] at imm
      all_goals simp [beq_eq_false_iff_ne.mpr l,beq_eq_false_iff_ne.mpr r] at imm
  have fin : Finish (parent h) (.give [.var 1]) (.give ys) := by
    rcases e with rfl|rfl <;> exact .give
  have ev : Workers.Eval table unpack (.enter 1 h []) (.ok ((parent h).heap,ys)) := by
    refine .enter (.call (h := (parent h).heap) (ys := ys) ?_ (.give .give))
    refine .enter (.step (.set (t := child h) ?_) (.step (.set (t := parent h) ?_) (.give fin)))
    all_goals rcases e with rfl | rfl <;> rfl
  exact (Workers.direct checked valid entry ev).2 _ _ rfl

example : Reply ts.defs left [] [] [] sig.result (parent left).heap ys ∧
    Reply ts.defs right [] [] [] sig.result (parent right).heap ys :=
  ⟨nested _ (.inl rfl),nested _ (.inr rfl)⟩

-- Exhaustion in a proper subderivation is propagated to the caller.
example (h : Heap) : Nonempty (Workers.Eval table unpack (.enter 1 h []) (.error .fuel)) :=
  ⟨.enter (.propagate .fuel)⟩

end ResultBank
