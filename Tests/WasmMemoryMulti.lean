import Tests.WasmMemoryCoverage
import Yuta.Surface.WasmMemory.Branches

open Surface.Wasm Memory Memory.Path Pool LinearIR LinearIR.Rows
namespace MultipleRows

-- The first ticket is active when the second box is returned. Read the
-- first owned child afterwards, then rotate back for the second child.
def f : Body := ⟨2,2,6,[.set 2 (.tag (.var 0))],
  .switch (.var 2) [([.set 3 (.tag (.var 1))],
    .switch (.var 3) [([.set 4 (.load (.var 0) 8),.set 5 (.load (.var 1) 8)],
      .give [.var 4,.var 5])])]⟩
def sig : Signature := ⟨[some "W",some "W"],[some "L",some "L"]⟩
def ts : Types := {
  defs := [("W",[[some "L"]]),("L",[[none]])]
  fns := #[some sig]
  info := {matchesData := [(2,"W"),(3,"W")],fields := [(4,2,0,0),(5,3,0,0)]}}
def cert : Certificate := match localPlan ts 0 f sig with
  | .ok c => c
  | .error _ => ⟨[],⟨[]⟩,by simp,by simp,by simp⟩
theorem accepted : localPlan ts 0 f sig = .ok cert := by rfl

def a := (Facts.bindRow {} [0,1] sig.args).toOption.getD {}
theorem of_check {P : Prop} (x : Except String (Coverage.Evidence P)) (ok : x.isOk = true) : P := by
  cases x with
  | ok h => exact h.down
  | error => contradiction

theorem typed : Multi.Program {} ts [] a [] (tasks (f.code,f.last)) :=
  of_check (Coverage.synth {} ts 20 a [] _) rfl

example {c : Path.Context} {api : Interface} {s : State} {ns : Bank} {fault : Fault}
    (plan : c.plan = cert.plan) (info : c.info = ts.info) (calls : CallEffects api c.invoke)
    (entry : Good s.heap) (clean : s.tickets = []) (back : Backed s.heap ns)
    (reg : c.plan.sizes ⊆ s.heap.sizes) (small : BoundedConstants ts.defs s.heap.start)
    (words : Bounds s) (input : Forest ts.defs (view s) a ns) :
    ¬ Fails c f s (.violation fault) := by
  refine Multi.safe_body (D := layout ts.defs) (ss := []) (Γ := []) (abi := {}) accepted
    plan info (populated_of_check (n := 12) rfl) (.empty calls) entry clean back reg
    small words (a := a) rfl ?_ input (by simp) (by simp) (by simp [Multi.Locals])
  exact typed

-- The first destination is the park site even with multiple captures.
def ptr : Body := ⟨0,2,4,[.set 0 (.make [.const 0,.const 9] (some "L")),
  .set 1 (.make [.const 1,.var 0,.const 42] none),
  .callPtr [2,3] (.var 1) [.const 0]],.give [.var 2,.var 3]⟩
def pt : Types := {
  defs := ts.defs
  fns := #[some ⟨[],[some "L",none]⟩]
  captures := #[none,some [some "L",none]]
  info := {cells := [(0,"L",0,2)],closures := [(1,1)]}}
#guard (Coverage.classify pt 0 ptr).isOk
#guard match localPlan pt 0 ptr ⟨[],[some "L",none]⟩ with
  | .ok p => widths p.plan 2 1 == [3] && widths p.plan 3 1 == []
  | _ => false
end MultipleRows

namespace SharedJoin
open LinearIR.Rows.Multi

-- A shared pointer is copied by a join. Both names survive arithmetic and
-- are read while an unrelated owned row is still available.
def f : Body := ⟨2,1,7,[
  .set 2 (.tag (.var 0)), .switch (.var 2) [([],[.var 1])] [3],
  .set 4 (.bin .add (.const 2) (.const 3)),
  .set 5 (.tag (.var 3)), .set 6 (.tag (.var 1))],.give [.var 4]⟩
def ts : Types := {
  defs := [("W",[[none]]),("S",[[none]])]
  info := {matchesData := [(2,"W"),(5,"S"),(6,"S")],joins := [(3,.data "S" false)]}}
def sig : Signature := ⟨[some "W",none],[none]⟩
def cert : Certificate := match localPlan ts 0 f sig with
  | .ok c => c
  | .error _ => ⟨[],⟨[]⟩,by simp,by simp,by simp⟩
theorem accepted : localPlan ts 0 f sig = .ok cert := by rfl
def a : Facts := {roots := [(0,.cell "W")],log := [.put 0]}
def b := (scan ts a (.set 2 (.tag (.var 0)))).toOption.getD {}
def z := (Pool.arm ts b (.var 2) 1 0).toOption.getD {}
theorem typed : Multi.Program {} ts [(1,"S")] a [] (tasks (f.code,f.last)) := by
  have vis : ∀ {a : Facts} {ms}, a.fields = [] → Multi.Visible ts.info a ms := by
    intro s ms h d r off k e; simp [h] at e
  refine .tag (key := "W") (rows := [[none]]) (b := b) (vis rfl) (by decide) rfl rfl
    (by simp [Clear]) (by simp [Avoid]) (by simp [FreshName,a]) (by decide) rfl ?_
  refine .choose (vis rfl) (by simp [Avoid]) rfl ?_
  intro j row code ys u hit sel ok
  cases j with
  | succ => simp at hit
  | zero =>
    change some [none] = some row at hit
    change some ([],[.var 1]) = some (code,ys) at sel
    change Except.ok z = Except.ok u at ok
    cases hit; cases sel; cases ok
    refine .copy (b := z) (k := "S") (vis rfl) (by simp) (by simp [Clear])
      (by simp [Avoid]) (by intro q k h; contradiction) rfl rfl ?_
    refine .bin (vis rfl) (by simp [Clear]; intros; omega) (by simp [Avoid]) (by intro q k h; contradiction) rfl ?_
    refine .scalar (k := "S") (vis rfl) (by simp) (by simp [Clear]; intros; omega) (by simp [Avoid])
      (by intro q k h; contradiction) rfl ?_
    exact .scalar (k := "S") (vis rfl) (by simp) (by simp [Clear]; intros; omega) (by simp [Avoid])
      (by intro q k h; contradiction) rfl (.done (vis rfl))
end SharedJoin
