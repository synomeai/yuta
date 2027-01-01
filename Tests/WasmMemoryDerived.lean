import Tests.WasmMemoryCoverage
import Yuta.Surface_WasmMemory_Branches
import Yuta.Surface_IRCheck

open Surface.Wasm Memory Memory.Path Pool LinearIR LinearIR.Rows
namespace DerivedExample

def leaf := IR.Kind.data "Leaf" true
def wrap := IR.Kind.data "Wrap" true
def body : Fn := ⟨1,1,7,[
  .set 1 (.make [.const 0,.var 0] (some "Leaf")),
  .set 2 (.make [.const 0,.var 1] (some "Wrap")),
  .set 3 (.tag (.var 2)),
  .switch (.var 3) [([
    .set 4 (.load (.var 2) 8),
    .set 5 (.make [.const 0,.var 4] (some "Wrap"))],[.var 5])] [6]],[.var 6]⟩

def ts : Types := {defs := [("Leaf",[[none]]),("Wrap",[[some "Leaf"]])],info := {
  sig := {args := [.num],result := [wrap]}
  locals := [(0,.num),(1,leaf),(2,wrap),(3,.num),(4,leaf),(5,wrap),(6,wrap)]
  cells := [(1,"Leaf",0,2),(2,"Wrap",0,2),(5,"Wrap",0,2)]
  matchesData := [(3,"Wrap")], fields := [(4,3,0,0)],joins := [(6,wrap)]}}
#guard (IR.Check.program [("Leaf",[[.num]]),("Wrap",[[leaf]])] #[ts.info] #[body]).isOk

def f := body.plain
def sig : Signature := ⟨[none],[some "Wrap"]⟩
def cert : Certificate := match localPlan ts 0 f sig with
  | .ok d => d
  | .error _ => ⟨[],⟨[]⟩,by simp,by simp,by simp⟩
theorem accepted : localPlan ts 0 f sig = .ok cert := by rfl
def D : LinearIR.Layout := ⟨ts.defs,fun _ _ _ => none⟩
def api : Interface := ⟨⟨fun _ _ => [],fun _ _ => [],fun _ _ _ => False⟩,
  [],fun _ _ _ => False,fun _ ns _ _ _ bs => bs = ns⟩
def c : Path.Context := ⟨ts.info,cert.plan,fun h _ => .error (.trap h),{}⟩
theorem calls : CallEffects api c.invoke := by
  constructor
  · constructor <;> intros <;> contradiction
  · intro _ _ _ _ _ e; contradiction
  · intros; contradiction
  · intro _ _ _ _ _ _ _ e; cases e
  · intros; contradiction

def l : LinearIR.Kind := .tree "Leaf"
theorem syntax_ok : Multi.Program {} ts [] {} [] (tasks (f.code,f.last)) :=
  Coverage.of_check (Coverage.synth {} ts [] 20 {} [] _) rfl

example (s : State) (g : Good s.heap) (clean : s.tickets = [])
    (size : 2 ∈ s.heap.sizes) (small : Bounds s)
    (constants : BoundedConstants ts.defs s.heap.start) (fault : Fault) :
    ¬ Fails c f s (.violation fault) := by
  refine Multi.safe_body (D := D) (ss := []) (c := c) (abi := {}) accepted rfl rfl
    (populated_of_check (n := 10) (by decide +kernel)) (.empty calls) g clean
    (ns := []) ⟨by simp,by simp⟩ ?_ (by simp [api]) constants small (a := {}) rfl syntax_ok
    ⟨[],.nil,by simp,by simp [Linear]⟩ (by simp) (by simp) (by simp [Multi.Locals])
  change [2] ⊆ s.heap.sizes
  simpa using size

end DerivedExample

namespace CallsExample
open DerivedExample (leaf l D)

-- A local test double. Direct calls echo one value and indirect calls
-- project the capture, without running another Body.
def reply (h : Heap) (req : Request) : List Value :=
  match req.indirect,req.args with
  | true,(p,_)::_ =>
    let n := (h.mem (addr p 1)).val
    [(n,h.epoch n)]
  | _,args => args

def api : Interface := ⟨⟨fun _ _ => [],fun _ _ => [],fun _ _ _ => False⟩,
  [],fun _ _ _ => True,fun _ ns _ _ _ bs => bs = ns⟩
def invoke : Invoke := fun h req => .ok (h,reply h req)
theorem calls : CallEffects api invoke := by
  constructor
  · constructor
    · intro s req t ys g e; cases e; exact ⟨g,.refl _⟩
    · intros; simp [api]
    · intro s req t ys p n g e live _; cases e; exact ⟨live,rfl,fun _ _ => rfl⟩
  · intro h req t ys _ e; cases e; rfl
  · intro h req t ys e; cases e; rfl
  · intro _ _ _ _ _ _ _ e; cases e
  · intro h ns req t ys g back _ _ e; cases e; exact ⟨_,back,rfl⟩

def abi : Targets := ⟨[(1,[l],[l])],[(word 0,1)]⟩
theorem protocol : Calls D abi api invoke := by
  refine ⟨calls,?_,?_⟩
  · intro id args result hit
    simp [abi] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    refine ⟨fun _ _ _ _ _ _ => trivial,?_⟩
    intro h ns vs spent t ys bs _ _ _ _ input lin e _ same
    change bs = ns at same
    subst bs; cases e
    exact ⟨rfl,spent,input,fun _ m _ => m,fun _ m => .inl m,lin⟩
  · intro j n hit
    simp [abi] at hit
    obtain ⟨rfl,rfl⟩ := hit
    refine ⟨fun _ _ _ _ _ _ _ _ => trivial,?_⟩
    intro h x ws arg t ys _ live data len e
    obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp len
    cases e
    simp only [reply,Cell.ref,live.words 1 w (by simp [data]),List.map_cons,List.map_nil]

def ts : Types := {
  defs := D.defs, fns := #[none,some ⟨[some "Leaf"],[some "Leaf"]⟩],
  captures := #[some [some "Leaf"]], info := {cells := [(1,"Leaf",0,2)],closures := [(3,0)]}}
def f : Body := ⟨1,1,5,[.set 1 (.make [.const 0,.var 0] (some "Leaf")),
  .call [2] 1 [.var 1],.set 3 (.make [.const 0,.var 2] none),
  .callPtr [4] (.var 3) [.const 0]],.give [.var 4]⟩
def sig : Signature := ⟨[none],[some "Leaf"]⟩
def cert : Certificate := match localPlan ts 0 f sig with
  | .ok d => d
  | .error _ => ⟨[],⟨[]⟩,by simp,by simp,by simp⟩
theorem accepted : localPlan ts 0 f sig = .ok cert := by rfl
def c : Path.Context := ⟨ts.info,cert.plan,invoke,{}⟩
theorem syntax_ok : Multi.Program abi ts [] {} [] (tasks (f.code,f.last)) :=
  Coverage.of_check (Coverage.synth abi ts [] 20 {} [] _) rfl

example (s : State) (g : Good s.heap) (clean : s.tickets = [])
    (size : 2 ∈ s.heap.sizes) (small : Bounds s)
    (constants : BoundedConstants ts.defs s.heap.start) (fault : Fault) :
    ¬ Fails c f s (.violation fault) := by
  refine Multi.safe_body (D := D) (ss := []) (c := c) (abi := abi) accepted rfl rfl
    (populated_of_check (n := 10) (by decide +kernel)) protocol g clean
    (ns := []) ⟨by simp,by simp⟩ ?_ (by simp [api]) constants small (a := {}) rfl syntax_ok
    ⟨[],.nil,by simp,by simp [Linear]⟩ (by simp) (by simp) (by simp [Multi.Locals])
  change [2] ⊆ s.heap.sizes
  simpa using size

def runTest : RunM State := do
  let s : State := {heap := initial 1 0 [2] (fun _ => word 0)}
  let a ← setExp c s 1 (.make [.const 0,.var 0] (some "Leaf"))
  let b ← call c a [2] (directReq (view a) 1 [.var 1]) none
  let t ← setExp c b 3 (.make [.const 0,.var 2] none)
  call c t [4] (← request t 3 [.const 0]) (some 3)
#guard match runTest with
  | .ok t => t.heap.free 2 == [t.val 3] && t.val 4 == t.val 1 && t.val 4 != t.val 3
  | _ => false
end CallsExample

namespace SharingExample
-- The same box can appear twice in the root sequence only before entry.
example (u : View) (x : Cell) (before : x.ptr < u.entry)
    (v0 : Ref u 0 x) (v1 : Ref u 1 x) (data : x.data = [word 0,word 42]) (p : x.privateCell = true) :
    Forest DerivedExample.D.defs u {roots := [(0,.cell "Leaf"),(1,.cell "Leaf")]} [x] := by
  have tr : Tree DerivedExample.D.defs u.start (.cell "Leaf") x.ptr [x] :=
    .cell (rows := [[none]]) (row := [none]) rfl rfl (by decide) data p (.skip .nil)
  refine ⟨[x,x],?_,by simp,by simp [Linear,before]⟩
  refine .cons (xs := [x]) (ys := [x]) (by rw [← v0.1]; exact tr) ?_
    (.cons (xs := [x]) (ys := []) (by rw [← v1.1]; exact tr) ?_ .nil)
  · intro y ys eq; cases eq; exact v0.2
  · intro y ys eq; cases eq; exact v1.2

example (x : Cell) (entry : Nat) (young : entry ≤ x.ptr) : ¬ Linear entry [x,x] := by
  simp [Linear,Nat.not_lt_of_ge young]

-- Two shared fields point to one tabled child.
def D : LinearIR.Layout := ⟨[("Pair",[[none,none]]),("Leaf",[[none]])],
  fun key _ _ => if key == "Pair" then some "Leaf" else none⟩
def child : Cell := ⟨8,0,false,[word 0,word 10]⟩
def parent : Cell := ⟨24,0,false,[word 0,word 8,word 8]⟩
example : Shared D 8 [parent,child] "Pair" 24 := by
  have leaf : Shared D 8 [parent,child] "Leaf" 8 := by
    refine .node (x := child) (j := word 0) (rows := [[none]]) (row := [none])
      (ws := [word 10]) (by simp) rfl rfl (by decide) rfl rfl ?_
    intro i k w name a _ b
    cases i <;> simp [D] at a b
    subst k; contradiction
  refine .node (x := parent) (j := word 0) (rows := [[none,none]]) (row := [none,none])
    (ws := [word 8,word 8]) (by simp) rfl rfl (by decide) rfl rfl ?_
  intro i k w name a b e
  match i with
  | 0 | 1 =>
    simp at a b
    subst k; subst w
    change some "Leaf" = some name at e
    cases e; exact leaf
  | i+2 => simp at a

end SharingExample

namespace SharedRead
-- A data value received through a none argument stays shared. A local
-- allocation is a root even when its own IR declaration is shared.
def shared := IR.Kind.data "D" false
def holder := IR.Kind.data "H" false
def body : Fn := ⟨1,1,6,[.set 1 (.make [.const 0,.var 0] (some "H")),
  .set 2 (.tag (.var 1)),.switch (.var 2) [([
    .set 3 (.load (.var 1) 8),.set 4 (.tag (.var 3))],[.var 4])] [5]],[.var 5]⟩
def ts : Types := {defs := [("H",[[none]]),("D",[[none]])],info := {
  sig := {args := [shared],result := [.num]}
  locals := [(0,shared),(1,holder),(2,.num),(3,shared),(4,.num),(5,.num)]
  cells := [(1,"H",0,2)],matchesData := [(2,"H"),(4,"D")],fields := [(3,2,0,0)]
  joins := [(5,.num)]}}
#guard (IR.Check.program [("H",[[shared]]),("D",[[.num]])] #[ts.info] #[body]).isOk
def D : LinearIR.Layout := ⟨ts.defs,fun key _ _ => if key == "H" then some "D" else none⟩
def f := body.plain
def sig : Signature := ⟨[none],[none]⟩
def cert : Certificate := match localPlan ts 0 f sig with
  | .ok d => d
  | .error _ => ⟨[],⟨[]⟩,by simp,by simp,by simp⟩
theorem accepted : localPlan ts 0 f sig = .ok cert := by rfl
#guard widths cert.plan 2 1 == [2] && widths cert.plan 4 3 == []
theorem typed : Multi.Program {} ts [(0,"D")] {} [] (tasks (f.code,f.last)) :=
  Coverage.of_check (Coverage.synth {} ts [(0,"D")] 20 {} [] _) rfl

example {c : Path.Context} {api : Interface} {s : State} {ns ss : Bank} {fault : Fault}
    (plan : c.plan = cert.plan) (info : c.info = ts.info) (calls : CallEffects api c.invoke)
    (entry : Good s.heap) (clean : s.tickets = []) (back : Backed s.heap ns)
    (reg : c.plan.sizes ⊆ s.heap.sizes) (regCalls : api.required ⊆ s.heap.sizes) (small : BoundedConstants ts.defs s.heap.start)
    (words : Bounds s) (sharedCells : ss ⊆ ns) (pub : ∀ x ∈ ss, x.privateCell = false)
    (locals : Multi.Locals D (view s) ss [(0,"D")]) :
    ¬ Fails c f s (.violation fault) := by
  exact Multi.safe_body accepted plan info (populated_of_check (n := 9) (by decide +kernel))
    (.empty calls) entry clean back reg regCalls small words (a := {}) rfl typed
    ⟨[],.nil,by simp,by simp [Linear]⟩ sharedCells pub locals

-- In contrast, a shared parameter supplies no opened row.
example (ts : Types) (r v d n j off : Nat) :
    (do
      let b ← scan ts {} (.set v (.tag (.var r)))
      let a ← Pool.arm ts b (.var v) n j
      scan ts a (.set d (.load (.var r) off))) = .error .late := by rfl
end SharedRead
