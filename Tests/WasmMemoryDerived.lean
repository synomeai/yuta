import Yuta.Surface.WasmMemory.Derived
import Yuta.Surface.WasmMemory.Branches
import Yuta.Surface.IRCheck

open Surface.Wasm Memory Memory.Path Pool LinearIR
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
  fun _ _ => False,fun ns _ _ => ns⟩
def c : Path.Context := ⟨ts.info,cert.plan,fun h _ => .error (.trap h),{}⟩
theorem calls : CallEffects api c.invoke := by
  constructor
  · constructor <;> intros <;> contradiction
  · intro _ _ _ _ _ e; contradiction
  · intros; contradiction
  · intros; exact .inr ⟨_,rfl⟩
  · intros; contradiction

def l : LinearIR.Kind := .box "Leaf" (word 0) .num
def w : LinearIR.Kind := .box "Wrap" (word 0) l
def a1 : Facts := {roots := [(1,.cell "Leaf")],log := [.put 1]}
def a2 : Facts := {roots := [(2,.cell "Wrap")],retired := [1],log := [.put 2,.take 1,.put 1]}
def a3 : Facts := {a2.retire 2 (.openCell ⟨3,2,[2]⟩) with opened := [(3,2,[[some "Leaf"]])]}
def a4 : Facts := {a3 with opened := [],fields := [(4,2,8,some "Leaf")]}
def a5 : Facts := {a4 with roots := [(4,.cell "Leaf")],log := .put 4::a4.log}
def a6 : Facts := {a5.barrier with roots := [(5,.cell "Wrap")],retired := 4::a5.retired, log := .put 5::.take 4::a5.log}
def a7 : Facts := {a6 with roots := [(6,.cell "Wrap")],retired := 5::a6.retired, log := .put 6::.take 5::a6.log}

theorem syntax_ok : Code D ts {} [] {} (.localAt 0 .num) (tasks (f.code,f.last)) := by
  have fresh : ∀ d, FreshName [] d := by simp [FreshName]
  have p : Packs D (word 0) .num (some "Leaf") l :=
    .box (rows := [[none]]) rfl rfl rfl rfl
  have q : Packs D (word 0) l (some "Wrap") w :=
    .box (rows := [[some "Leaf"]]) rfl rfl rfl rfl
  refine .atom (b := a1) ⟨rfl,rfl⟩ (.pack p (fresh 1)) rfl ?_
  refine .atom (b := a2) ⟨rfl,rfl⟩ (.pack q (fresh 2)) rfl ?_
  refine .atom (b := a3) ⟨rfl,rfl⟩ (.tag (fresh 3) (by decide)) rfl ?_
  refine .choose (b := a4) (d := 4) (code := [.set 4 (.load (.var 2) 8),
    .set 5 (.make [.const 0,.var 4] (some "Wrap"))]) (ys := [.var 5])
    ⟨rfl,rfl⟩ rfl rfl (by decide) ?_
  refine .atom (b := a5) ⟨rfl,rfl⟩ (.load (by decide) (fresh 4) (by decide)) rfl ?_
  refine .atom (b := a6) ⟨rfl,rfl⟩ (.pack q (fresh 5)) rfl ?_
  refine .join (b := a7) ⟨rfl,rfl⟩ (fresh 6) rfl ?_
  exact .give ⟨rfl,rfl⟩

example (s : State) (g : Good s.heap) (clean : s.tickets = [])
    (size : 2 ∈ s.heap.sizes) (small : s.val 0 < modulus) (fault : Fault) :
    ¬ Fails c f s (.violation fault) := by
  refine safe_body accepted rfl rfl
    (populated_of_check (n := 10) rfl) rfl (abi := {}) (.empty calls) g clean
    (ns := []) ⟨by simp,by simp⟩ ?_ (a := {}) rfl syntax_ok ?_
  · change [2] ⊆ s.heap.sizes
    simpa using size
  · exact ⟨[],[],⟨by simp,by simp,by simp,[],.nil,by simp,by simp [Linear]⟩,
      .num,by simp [CurrentAt],small⟩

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
  fun _ _ => True,fun ns _ _ => ns⟩
def invoke : Invoke := fun h req => .ok (h,reply h req)
theorem calls : CallEffects api invoke := by
  constructor
  · constructor
    · intro s req t ys g e; cases e; exact ⟨g,.refl _⟩
    · intros; simp [api]
    · intro s req t ys p n g e live _; cases e; exact ⟨live,rfl,fun _ _ => rfl⟩
  · intro h req t ys _ e; cases e; rfl
  · intro h req t ys e; cases e; rfl
  · intros; exact .inl ⟨_,_,rfl⟩
  · intro h ns req t ys g back _ _ e; cases e; exact back

def abi : Targets := ⟨[(1,[l],[l])],[(word 0,1)]⟩
theorem protocol : Calls D abi api invoke := by
  refine ⟨calls,?_,?_⟩
  · intro id args result hit
    simp [abi] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    refine ⟨fun _ => trivial,?_⟩
    intro h ns vs spent t ys _ _ input lin e
    cases e
    exact ⟨rfl,spent,input,fun _ m _ => m,fun _ m => .inl m,lin⟩
  · intro j n hit
    simp [abi] at hit
    obtain ⟨rfl,rfl⟩ := hit
    refine ⟨fun _ _ _ _ _ _ _ => trivial,?_⟩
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
def a1 := DerivedExample.a1
def a2 : Facts := {roots := [(2,.cell "Leaf")],retired := [1],log := [.put 2,.take 1,.put 1]}
def a3 : Facts := {roots := [(3,.closure [some "Leaf"])],retired := [2,1],log := .put 3::.take 2::a2.log}
def a4 : Facts := {roots := [(4,.cell "Leaf")],retired := [3,2,1],log := .put 4::.openCell ⟨4,3,[2]⟩::a3.log}

theorem syntax_ok : Code D ts abi [] {} (.localAt 0 .num) (tasks (f.code,f.last)) := by
  have fresh : ∀ d, FreshName [] d := by simp [FreshName]
  have p : Packs D (word 0) .num (some "Leaf") l :=
    .box (rows := [[none]]) rfl rfl rfl rfl
  have q : Packs D (word 0) l none (.clo (word 0) l) := .clo rfl
  refine .atom (b := a1) ⟨rfl,rfl⟩ (.pack p (fresh 1)) rfl ?_
  refine .atom (b := a2) ⟨rfl,rfl⟩ (.direct (out := l) (by decide) (fresh 2)) rfl ?_
  refine .atom (b := a3) ⟨rfl,rfl⟩ (.pack q (fresh 3)) rfl ?_
  refine .atom (b := a4) ⟨rfl,rfl⟩ (.ptr (by decide) (fresh 4) (by decide)) rfl ?_
  exact .give ⟨rfl,rfl⟩

example (s : State) (g : Good s.heap) (clean : s.tickets = [])
    (size : 2 ∈ s.heap.sizes) (small : s.val 0 < modulus) (fault : Fault) :
    ¬ Fails c f s (.violation fault) := by
  refine safe_body accepted rfl rfl
    (populated_of_check (n := 8) rfl) rfl protocol g clean
    (ns := []) ⟨by simp,by simp⟩ ?_ (a := {}) rfl syntax_ok ?_
  · change [2] ⊆ s.heap.sizes
    simpa using size
  · exact ⟨[],[],⟨by simp,by simp,by simp,[],.nil,by simp,by simp [Linear]⟩,
      .num,by simp [CurrentAt],small⟩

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
def source := LinearIR.Kind.shared "D"
def a1 : Facts := {roots := [(1,.cell "H")], log := [.put 1]}
def a2 : Facts := {a1.retire 1 (.openCell ⟨2,1,[2]⟩) with opened := [(2,1,[[none]])]}
def a3 : Facts := {a2 with opened := [],fields := [(3,1,8,none)]}
def a4 : Facts := {a3 with log := .lookAt 4 :: a3.log}

theorem typed : Code D ts {} [] {} (.localAt 0 source) (tasks (f.code,f.last)) := by
  have fresh : ∀ d, FreshName [] d := by simp [FreshName]
  have p : Packs D (word 0) source (some "H") (.box "H" (word 0) source) :=
    .box (rows := [[none]]) rfl rfl rfl rfl
  refine .atom (b := a1) ⟨rfl,rfl⟩ (.pack p (fresh 1)) rfl ?_
  refine .atom (b := a2) ⟨rfl,rfl⟩ (.tag (fresh 2) (by decide)) rfl ?_
  refine .choose (b := a3) (d := 3) (code := [.set 3 (.load (.var 1) 8),
    .set 4 (.tag (.var 3))]) (ys := [.var 4]) ⟨rfl,rfl⟩ rfl rfl (by decide) ?_
  refine .atom (b := a3) ⟨rfl,rfl⟩ (.load (by decide) (fresh 3) (by decide)) rfl ?_
  refine .atom (b := a4) ⟨rfl,rfl⟩ (.sharedField rfl (fresh 4) (by decide) (by decide)) rfl ?_
  refine .copy (b := a4) ⟨rfl,rfl⟩ (fresh 5) (by decide) (by decide) rfl ?_
  exact .give ⟨rfl,rfl⟩

example {c : Path.Context} {api : Interface} {s : State} {ns : Bank} {fault : Fault}
    (plan : c.plan = cert.plan) (info : c.info = ts.info) (calls : CallEffects api c.invoke)
    (entry : Good s.heap) (clean : s.tickets = []) (back : Backed s.heap ns)
    (reg : c.plan.sizes ⊆ s.heap.sizes) (input : Local D (view s) ns [] 0 source) :
    ¬ Fails c f s (.violation fault) := by
  refine safe_body accepted plan info (populated_of_check (n := 9) rfl)
    rfl (abi := {}) (.empty calls) entry clean back reg (a := {}) rfl ?_ input
  · exact typed
end SharedRead
