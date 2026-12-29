import Tests.WasmMemoryTable

open Surface.Wasm Memory Memory.Path Pool LinearIR LinearIR.Rows LinearIR.Rows.Multi
namespace SharedCall

-- The caller passes a shared address without inspecting it. Only the
-- callee needs its type. An immediate is transferred in the owned slot.
def sig : Signature := ⟨[none,some "L"],[some "L"]⟩
def callee : Body := ⟨2,1,3,[.set 2 (.tag (.var 0))],.give [.var 1]⟩
def caller : Body := ⟨2,1,3,[.call [2] 0 [.var 0,.var 1]],.give [.var 2]⟩
def table : Workers := {
  defs := [("L",[[none],[]])], fns := #[some sig,some sig], captures := #[]
  body := fun i => if i = 0 then callee else caller
  ctx := fun _ => ⟨{matchesData := [(2,"L")]},⟨[]⟩,Workers.unused,{}⟩
  abi := Coverage.targets {fns := #[some sig]} }
def env (i : Nat) : Multi.Env := if i = 0 then [(0,"L")] else []
def unpack : UnpackTable := ⟨#[],#[]⟩
#guard !(Coverage.checkedWorkers table).isOk
theorem checked : table.CheckedFor env :=
  Coverage.of_check (Coverage.checkedWorkers table env) rfl
theorem valid : unpack.Valid table.abi :=
  Coverage.of_check (Coverage.checkedUnpack unpack table.abi) rfl

def base := initial 1 0 [] (fun _ => word 0)
def heap := bump base 2 base.pages
def x : Cell := ⟨8,0,false,[word 0,word 0]⟩
def args : List Value := [x.ref,(1,0)]
def result : List Value := [(1,0)]
def done := afterTag (table.start 0 heap args) heap 2 0 0 []

theorem entry : table.Input 1 heap args sig [x] [] [] := by
  have g : Good heap := (alloc_fresh (initial_good 1 0 [] (fun _ => word 0) (by decide))
    (g := {}) (n := 2) (p := 8) (t := heap) (by
      unfold alloc; dsimp only
      rw [ite_eq_right (by decide),ite_eq_right (by decide)]
      unfold capacity; rw [ite_eq_left (by decide)]; rfl)).1
  refine ⟨rfl,g,?_,?_,?_,?_,by simp [Linear]⟩
  · intro i sg hit; simp [table,PoolPlan.sizes]
  · intro k j imm
    by_cases l : k = "L"
    · subst k
      match j with
      | 0 => contradiction
      | 1 => decide
      | j+2 => simp [Pool.immediate,table] at imm
    · simp [Pool.immediate,table,List.lookup_cons,beq_eq_false_iff_ne.mpr l] at imm
  · refine ⟨by simp,?_⟩
    intro y m
    have eq : y = x := List.mem_singleton.mp m
    subst y
    refine ⟨⟨by decide,rfl,by decide⟩,rfl,by simp [x],?_⟩
    intro j w get
    match j with
    | 0 | 1 => cases get; rfl
    | j+2 => contradiction
  · refine .cons (xs := []) (ys := []) ⟨[],by simp,by simp,by simp,.num,by simp [CurrentAt],by decide⟩
      (.cons (xs := []) (ys := []) ⟨[],by simp,by simp,by simp,.tree (.imm (by decide) rfl),
        by simp [CurrentAt],by decide⟩ .nil)

noncomputable def run : table.Eval unpack (.enter 1 heap args) (.ok (heap,result)) :=
  .enter (.call (h := heap) (ys := result)
    (.enter (.step (.set (t := done) rfl) (.give .give))) (.give .give))

theorem reads : Workers.SharedArgs env [x] run := by
  refine ⟨by simp [env,Locals],⟨?_,trivial⟩,trivial⟩
  intro r k m
  obtain ⟨rfl,rfl⟩ := (show r = 0 ∧ k = "L" by simpa [env] using m)
  refine ⟨.node (x := x) (j := word 0) (rows := [[none],[]]) (row := [none])
    (ws := [word 0]) (by simp) rfl rfl (by decide) rfl rfl ?_,?_⟩
  · intro i k w name hit _ edge
    cases i with
    | zero => cases hit; contradiction
    | succ => simp at hit
  · intro y m _
    cases List.mem_singleton.mp m; rfl

example : Reply table.defs heap [x] [] [] sig.result heap result :=
  (Workers.direct_shared checked valid entry run (List.Subset.refl _)
    (by simp [x]) reads).2 _ _ rfl

-- A stale generation is invisible at the erased boundary. The real
-- callee reports a fault and the caller propagates it without resuming.
def staleArgs : List Value := [(8,1),(1,0)]
noncomputable def bad : table.Eval unpack (.enter 1 heap staleArgs) (.error (.violation .stale)) :=
  .enter (.propagate (.enter (.stop (.set rfl) (by intro _ _ _ _ eq; cases eq))))

example : ¬ Workers.SharedArgs env [x] bad := by
  intro read
  have eq := (read.2.1 0 "L" (by simp [env])).2 x (by simp) rfl
  exact (show 0 ≠ 1 by decide) eq
end SharedCall
