import Tests.WasmMemoryTable
import Yuta.Surface.WasmMemory.PoolGate

open Surface.Wasm Memory Memory.Path LinearIR LinearIR.Rows.Multi Borrow Mixed MixedCoverage
namespace MemoryStage9

def k := IR.Kind.data "B" true
def api : IR.Sig := {role := .entry,args := [k],result := [k]}
def idSig : IR.Sig := {role := .internal,args := [k],result := [k]}
def infos : Array IR.Info := #[{sig := api,locals := [(0,k)]},{sig := idSig,locals := [(0,k)]}]
def src : Array Body := #[⟨1,1,1,[],.call 1 [.var 0]⟩,⟨1,1,1,[],.give [.var 0]⟩]
def D : Schema := ⟨[("B",[[]])],#[api,idSig,idSig]⟩
def exports := [("run",0)]
def bodies : Array Body := #[⟨1,1,1,[],.call 2 [.var 0]⟩,src[1]!,src[1]!]
def report : Pool.Report := ⟨bodies,#[none,none,some ⟨[]⟩],#[0,1,1],1,0,0,1,[]⟩
#guard replay src exports infos D report
#guard !replay src exports infos {D with signatures := #[api,idSig,api]} report
#guard !replay src exports infos D {report with originals := #[0,1,0]}
#guard !replay src exports infos D {report with bodies := bodies.set! 0 src[0]!}
#guard match Pool.specialize src exports infos D.shapes with
  | .ok r => r.bodies == bodies && r.originals == report.originals && replay src exports infos D r
  | _ => false

def source : PoolCheck.Input := ⟨src,exports,infos,D.shapes⟩
def m := PoolCheck.image source report
def w := m.w

theorem checked : Mixed.Checked m :=
  PoolCheck.checked (x := source) (r := report) (by decide +kernel)

def h := initial 0 0 [] (fun _ => word 0)
def vs : List Value := [(0,0)]
theorem typed : Values D h.start [] api.args vs :=
  .cons ⟨.imm (rows := [[]]) (by decide) rfl rfl,by decide,by simp⟩ .nil

theorem host : Host m 0 api h [] vs := by
  refine cold (count := 0) (bytes := 0) (sizes := []) (image := fun _ => word 0)
    rfl (by decide) (by with_unfolding_all rfl) rfl (by with_unfolding_all rfl) ?_ ?_
    (by with_unfolding_all exact typed)
  · intro key rows n shape hit
    change [("B",[([] : List IR.Kind)])].lookup key = some rows at shape
    simp only [List.lookup_cons] at shape
    split at shape <;> cases shape
    cases n <;> first | decide | simp at hit
  · constructor
    · intro i sg hit
      have e : m.w.fns = #[none,none,some ⟨[some "B"],[some "B"]⟩] := by with_unfolding_all rfl
      rw [e] at hit
      match i with
      | 0 | 1 => contradiction
      | 2 => with_unfolding_all exact List.nil_subset _
      | n+3 => simp at hit
    · intro key j imm
      change Pool.immediate [("B",[[]])] key j = true at imm
      simp only [Pool.immediate,List.lookup_cons] at imm
      split at imm
      · cases j <;> first | decide | simp at imm
      · contradiction

example (n : Nat) : OK (Mixed.Eval m n (.enter 0 h vs)) (Mixed.Result D h [] api.result) :=
  by with_unfolding_all exact program checked host n

theorem actual : Mixed.Eval m 3 (.enter 0 h vs) (.ok (h,vs)) := by
  with_unfolding_all
    change ∃ ev : Workers.Eval w m.p (.enter 2 h vs) (.ok (h,vs)),
      Workers.cost ev ≤ 1 ∧ ((.ok (h,vs) : Workers.Outcome) = .error .fuel → Workers.cost ev = 1)
  exact ⟨.enter (.give (.give)),Nat.le_refl _,by intro e; cases e⟩

theorem second : Host m 0 api (reset h) [] vs :=
  by with_unfolding_all exact restart host (by decide) ((program checked host 3).2 _ actual) typed

example (n : Nat) : OK (Mixed.Eval m n (.enter 0 (reset h) vs)) (Mixed.Result D (reset h) [] api.result) :=
  by with_unfolding_all exact program checked second n

#guard !Mixed.gate m 0 false 2 [.var 0]
#guard !Mixed.gate m 0 true 2 [.var 1]
#guard !Mixed.gate m 0 true 2 [.const 1]
#guard !Mixed.gate {m with env := fun _ => [(0,"B")]} 0 true 2 [.var 0]
#guard !Mixed.gate m 1 false 0 [.var 0]
#guard (MixedCoverage.inspect {m with keys := []} 2 idSig).isOk
#guard !(MixedCoverage.inspect m 2 {idSig with result := [.num]}).isOk

-- Losing the provenance of a shared word invalidates the return proof.
def shared := IR.Kind.data "D" false
def refSchema : Schema := ⟨[("B",[[],[shared,k]]),("D",[[]])],Array.replicate 6 {idSig with args := [k,shared],result := [k,shared]}⟩
def referenceCode (l : List Task) :=
  (traceBlock {m with D := refSchema} 5 [(k,true),(shared,true)] [k,shared]
    (fun d => if d == 2 then some k else none) [.slot 0 k,.slot 1 shared] [] 10 l
    (fun _ => []) (some ⟨rfl⟩) (fun _ _ _ _ => throw "unexpected join")).isOk
def change (callee tag : Nat) (page link : Operand) (dest : Nat) : List Task :=
  [.ins (.call [3,4] callee [.var 0,.var 1]),
   .ins (.set 2 (.make [.const tag,page,link] (some "B"))),
   .last (.give [.var dest,.var 4])]
#guard referenceCode (change 5 1 (.var 1) (.var 3) 2)
#guard referenceCode (change 5 1 (.var 4) (.var 3) 2)
#guard referenceCode (change 4 1 (.var 4) (.var 3) 2)
#guard !referenceCode (change 6 1 (.var 4) (.var 3) 2)
#guard referenceCode [.last (.call 4 [.var 0,.var 1])]
#guard !referenceCode [.last (.call 4 [.var 1,.var 0])]
#guard referenceCode [.ins (.call [3,4] 4 [.var 0,.var 1]),.last (.again [.var 0,.var 4])]
#guard referenceCode [.ins (.switch (.const 0) [([],[.var 0]),([],[.var 0])] [2]),
  .last (.give [.var 2,.var 1])]
#guard !referenceCode [.ins (.switch (.const 0) [([],[.var 0]),([],[.var 1])] [2]),
  .last (.give [.var 2,.var 1])]
#guard !referenceCode (change 5 0 (.var 1) (.var 3) 2)
#guard !referenceCode (change 5 1 (.const 1) (.var 3) 2)
#guard !referenceCode (change 5 1 (.var 0) (.var 3) 2)
#guard !referenceCode (change 5 1 (.var 1) (.var 4) 2)
#guard !referenceCode (change 5 1 (.var 1) (.var 3) 1)
#guard referenceCode [.last (.again [.var 0,.var 1])]
#guard !referenceCode [.last (.again [.var 0,.var 0])]
#guard !referenceCode [.last (.give [.var 1,.var 0])]

-- Even a data allocation is a root. A scalar destination is refused.
def sharedAllocation : Pool.Types := {
  defs := [("D",[[none]])], info := {cells := [(2,"D",0,2)]} }
#guard match Pool.scan sharedAllocation {} (.set 2 (.make [.const 0,.const 3] (some "D"))) with
  | .ok a => (Pool.move sharedAllocation.defs a [none] [.var 2]).toOption.isNone &&
      (Pool.move sharedAllocation.defs a [some "D"] [.var 2]).isOk
  | _ => false

-- The relation exposes faults even when the static checker rejects a body.
def bad (e : Exp) : Mixed.Image :=
  {m with w := {w with body := fun _ => ⟨1,1,2,[.set 1 e],.give [.var 0]⟩}}
#guard !(MixedCoverage.inspect (bad (.load (.var 0) 8)) 0 api).isOk
example : Mixed.Eval (bad (.load (.var 0) 8)) 2 (.enter 0 h vs) (.error (.violation .bounds)) := by
  with_unfolding_all rfl
example : Mixed.Eval (bad (.load8 (.var 0) 0)) 2 (.enter 0 h vs) (.error .unsupported) := by
  with_unfolding_all rfl
example : ¬ Host m 0 api h [] [] := by
  intro a
  with_unfolding_all have t : Values D h.start [] [k] [] := a.typed
  cases t
example : ¬ Host m 0 api {h with entry := 0} [] vs := by
  intro a
  have e : 0 = 8 := a.entry
  with_unfolding_all contradiction
example : ¬ Host m 2 idSig h [] vs := by
  intro a
  have e := a.plain
  with_unfolding_all contradiction

-- Pool.target alone accepts the alias. The additional gate requires
-- disjointness when the second parameter will be dereferenced.
def aliasSig : Pool.Signature := ⟨[some "B",none],[some "B"]⟩
def aliasImage : Mixed.Image := {m with
  w := {w with fns := #[none,none,some aliasSig]}
  env := fun _ => [(1,"B")]}
#guard ((Pool.target ⟨{fns := #[some aliasSig]},.borrow,some 1⟩
  0 [.var 0,.var 0] true).run {}).1 == 1
#guard !Mixed.gate aliasImage 0 true 2 [.var 0,.var 0]
#guard Mixed.gate aliasImage 0 true 2 [.const 0,.var 0]

def extraPlan : Workers :=
  {w with ctx := fun i => {w.ctx i with plan := ⟨[⟨1,0,[2]⟩]⟩}}
#guard !(Coverage.checkedWorkers extraPlan).isOk
example : ¬ extraPlan.Registered h := by
  intro reg
  with_unfolding_all have missing := reg 2 ⟨[some "B"],[some "B"]⟩ rfl (show 2 ∈ (extraPlan.ctx 2).plan.sizes by decide)
  with_unfolding_all contradiction

def callsOrdinary : Workers := {w with body := fun _ => src[0]!}
#guard !(Coverage.checkedWorkers callsOrdinary).isOk
#guard !(MixedCoverage.inspect m 2 {idSig with role := .closure}).isOk

end MemoryStage9
