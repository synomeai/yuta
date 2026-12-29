import Yuta.Surface.WasmMemory.RowSound
import Yuta.Surface.WasmMemory.Branches
import Yuta.Surface.IRCheck

open Surface.Wasm Memory Memory.Path Pool LinearIR
namespace SwapChildren
open LinearIR.Rows

def leaf := IR.Kind.data "L" true
def pair := IR.Kind.data "P" true
def rebuild : List Ins := [
  .set 2 (.load (.var 0) 16), .set 3 (.load (.var 0) 8),
  .set 4 (.make [.const 1,.var 2,.var 3] (some "P"))]
def body : Fn := ⟨1,1,6,[.set 1 (.tag (.var 0)),
  .switch (.var 1) [([],[.const 0]),(rebuild,[.var 4])] [5]],[.var 5]⟩
def ts : Types := {defs := [("P",[[],[some "L",some "L"]]),("L",[[none]])], info := {
  sig := {args := [pair],result := [pair]}
  locals := [(0,pair),(1,.num),(2,leaf),(3,leaf),(4,pair),(5,pair)]
  cells := [(4,"P",1,3)],matchesData := [(1,"P")],fields := [(2,1,1,1),(3,1,1,0)]
  joins := [(5,pair)]}}
#guard (IR.Check.program [("P",[[],[leaf,leaf]]),("L",[[.num]])] #[ts.info] #[body]).isOk
def f := body.plain
def sig : Signature := ⟨[some "P"],[some "P"]⟩
def cert : Certificate := match localPlan ts 0 f sig with
  | .ok d => d
  | .error _ => ⟨[],⟨[]⟩,by simp,by simp⟩
theorem accepted : localPlan ts 0 f sig = .ok cert := by rfl

def a : Facts := {roots := [(0,.cell "P")],log := [.put 0]}
def rows : List Row := [[],[some "L",some "L"]]
def opened : Facts := {a.retire 0 (.openCell ⟨1,0,[0,3]⟩) with opened := [(1,0,rows)]}
def zero := (Pool.arm ts opened (.var 1) 2 0).toOption.getD {}
def one := (Pool.arm ts opened (.var 1) 2 1).toOption.getD {}
def right := (scan ts one (.set 2 (.load (.var 0) 16))).toOption.getD {}
def both := (scan ts right (.set 3 (.load (.var 0) 8))).toOption.getD {}
def rebuilt := (scan ts both (.set 4 (.make [.const 1,.var 2,.var 3] (some "P")))).toOption.getD {}
def joinZero := (rename ts zero [5] [.const 0]).toOption.getD {}
def joinOne := (rename ts rebuilt [5] [.var 4]).toOption.getD {}

theorem vis {b : Facts} {row : Row} (fields : b.fields = one.fields) (len : row.length = 2) :
    Visible ts.info b (.active 0 1 1 row) := by
  intro d q off k h
  rw [fields] at h
  change List.lookup d [(3,0,8,some "L"),(2,0,16,some "L")] = some (q,off,k) at h
  by_cases first : d = 3
  · subst d
    simp at h
    obtain ⟨rfl,rfl,_⟩ := h
    exact ⟨0,rfl,rfl,by decide,by omega⟩
  · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr first] at h
    by_cases second : d = 2
    · subst d
      simp at h
      obtain ⟨rfl,rfl,_⟩ := h
      exact ⟨1,rfl,rfl,by decide,by omega⟩
    · simp [beq_eq_false_iff_ne.mpr second] at h

theorem typed : Program ts cert.plan a .free (tasks (f.code,f.last)) := by
  refine .tag (b := opened) (key := "P") (rows := rows) rfl (by decide) rfl rfl rfl
    (by simp [FreshName,a]) (by decide) rfl ?_
  refine .choose rfl rfl ?_
  intro j row code ys b hit branch ok
  match j with
  | 0 =>
    change some [] = some row at hit
    change some ([],[.const 0]) = some (code,ys) at branch
    change Except.ok zero = Except.ok b at ok
    cases hit; cases branch; cases ok
    refine .join (b := joinZero) (by intro d q off k e; contradiction)
      (by intro d _; change d ∉ ([] : List Nat); simp) ?_ (by decide) rfl (.done rfl)
    intro d hd; simp
  | 1 =>
    change some [some "L",some "L"] = some row at hit
    change some (rebuild,[.var 4]) = some (code,ys) at branch
    change Except.ok one = Except.ok b at ok
    cases hit; cases branch; cases ok
    refine .load (b := right) (i := 1) (k := some "L") (vis rfl rfl) rfl rfl (by decide)
      (by intro q k m; contradiction) (by decide) rfl ?_
    refine .load (b := both) (i := 0) (k := some "L") (vis rfl rfl) rfl rfl (by decide)
      ?_ (by decide) rfl ?_
    · intro q k m
      change (q,k) ∈ [(2,Root.cell "L")] at m
      simp at m; omega
    refine .make (b := rebuilt) (vis rfl rfl) (by decide) (by decide) (by decide) rfl ?_
    refine .join (b := joinOne) rfl ?_ ?_ (by decide) rfl (.done rfl)
    · intro d h; simp at h; subst d; decide
    · intro d h; simp at h; subst d; intro eq; cases List.mem_singleton.mp eq
  | j+2 => simp [rows] at hit

example {c : Path.Context} {api : Interface} {s : State} {ns : Bank} {fault : Fault}
    (plan : c.plan = cert.plan) (info : c.info = ts.info) (calls : Calls api c.invoke)
    (entry : Good s.heap) (clean : s.tickets = []) (back : Backed s.heap ns)
    (reg : c.plan.sizes ⊆ s.heap.sizes) (constants : BoundedConstants ts.defs s.heap.start)
    (words : Bounds s) (input : Forest ts.defs (view s) a ns) :
    ¬ Fails c f s (.violation fault) := by
  refine Rows.safe_body accepted plan info ?_ (populated_of_check (n := 10) rfl)
    calls entry clean back reg constants words (a := a) rfl ?_ input
  · rw [plan]; exact check_uniform (fuel := 10) rfl
  · rw [plan]; exact typed

end SwapChildren
