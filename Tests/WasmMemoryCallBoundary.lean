import Yuta.Surface.WasmMemory.Branches
import Tests.WasmMemoryTable
import Yuta.Surface.IRCheck
open Surface.Wasm Memory Memory.Path Pool
namespace CallBoundary

-- The checked callee really is an unpack body. The abstract invoke below
-- has no obligation in CallEffects to return the payload of that body.
def owned := IR.Kind.data "T" true
def fnTy := IR.Kind.clo "C"
def callee : IR.Info := {
  sig := {args := [fnTy,.num], captures := [owned], result := [owned],role := .closure}
  locals := [(0,fnTy),(1,.num),(2,owned)],unpack := true}
def unpack : Fn := ⟨2,1,3,[.set 2 (.load (.var 0) 8)],[.var 2]⟩
def ty : Types := {defs := [("T",[[none]])], captures := #[some [some "T"]], info := {
  cells := [(0,"T",0,2)],closures := [(1,0)], matchesData := [(3,"T")]
  locals := [(0,owned),(1,fnTy),(2,owned),(3,.num)], calls := [(.var 1,callee.sig)]}}
def clo : Body := ⟨0,0,4,[.set 0 (.make [.const 0,.const 42] (some "T")),
  .set 1 (.make [.const 0,.var 0] none), .callPtr [2] (.var 1) [.const 0],
  .set 3 (.tag (.var 2))],.give []⟩
#guard (IR.Check.program [("T",[[.num]])] #[callee,ty.info] #[unpack,⟨0,0,4,clo.code,[]⟩]).isOk
#guard checkUnpack unpack.plain callee.sig
def bogus : Invoke := fun h _ => .ok (h,[(123,0)])
def api : Interface := ⟨⟨fun _ _ => [],fun _ _ => [],fun _ _ _ => False⟩,
  [],fun _ _ _ => True, fun _ ns _ _ _ bs => bs = ns⟩
theorem satisfies : CallEffects api bogus := by
  constructor
  · constructor
    · intro s req t ys g e; cases e; exact ⟨g,.refl _⟩
    · intros; simp [api]
    · intro s req t ys p n g e live _; cases e; exact ⟨live,rfl,fun _ _ => rfl⟩
  · intro h req t ys _ e; cases e; rfl
  · intro h req t ys e; cases e; rfl
  · intro _ _ _ _ _ _ _ e; cases e
  · intro h ns req t ys g back _ _ e; cases e; exact ⟨_,back,rfl⟩
#guard match localPlan ty 1 clo ⟨[],[]⟩ with
  | .ok cert =>
    let c : Path.Context := ⟨ty.info,cert.plan,bogus,{}⟩
    let s : State := {heap := initial 1 0 cert.plan.sizes (fun _ => word 0)}
    match build s 0 [0,42] {} with
    | .ok a => match build a 1 [0,a.val 0] {} with
      | .ok b => match call c b [2] ⟨0,[(b.val 1,0),(0,0)],true⟩ (some 1) with
        | .ok d => d.heap.head 2 == b.val 1 && match setExp c d 3 (.tag (.var 2)) with
          | .error (.violation .bounds) => true
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false
-- A join destination needs a freshness check even for a scalar source.
#guard match rename ty {roots := [(1,.cell "T")]} [1] [.var 2] with
  | .ok b => b.roots.length == 1
  | _ => false
def cert : Certificate := match localPlan ty 1 clo ⟨[],[]⟩ with
  | .ok d => d
  | .error _ => ⟨[],⟨[]⟩,by simp,by simp,by simp⟩
def ctx : Path.Context := ⟨ty.info,cert.plan,bogus,{}⟩
def start : State := {heap := initial 1 0 cert.plan.sizes (fun _ => word 0)}
def first := (build start 0 [0,42] {}).toOption.getD start
def second := (build first 1 [0,first.val 0] {}).toOption.getD start
def req : Request := ⟨0,[(second.val 1,second.gen 1),(0,0)],true⟩
def released := (call ctx second [2] req (some 1)).toOption.getD start
theorem accepted : localPlan ty 1 clo ⟨[],[]⟩ = .ok cert := by rfl
theorem good : Good start.heap := initial_good 1 0 cert.plan.sizes (fun _ => word 0) (by decide)
theorem fails : Fails ctx clo start (.violation .bounds) := by
  refine ⟨released, [.ins (.set 3 (.tag (.var 2))),.last (.give [])], ?_, .set rfl⟩
  refine .cons (t := first) (.set rfl) ?_
  refine .cons (t := second) (.set rfl) ?_
  exact .cons (.indirect (req := req) rfl rfl) .nil
theorem impossible (label : Label) (typed : Typing ty ctx api label) :
    ¬ label {} (tasks (clo.code,clo.last)) (view start) [] := by
  intro init
  apply no_violation accepted rfl rfl (populated_of_check (n := 8) rfl)
    typed satisfies good rfl (ns := []) ⟨by simp,by simp⟩ (List.Subset.refl _) (by simp [api]) _ fails
  intro a e
  change Except.ok ({} : Facts) = Except.ok a at e
  cases e; exact init
-- The new contract rejects this implementation even for one capture.
theorem rejected (D : LinearIR.Layout) :
    ¬ LinearIR.Calls D ⟨[],[(word 0,1)]⟩ api bogus := by
  intro h
  let x : Cell := ⟨first.val 0,first.gen 0,true,[word 0,word 42]⟩
  have live : Resides first.heap x := by
    refine ⟨⟨by decide,rfl,by decide⟩,rfl,fun _ _ => rfl,?_⟩
    intro i w e
    match i with
    | 0 | 1 => cases e; rfl
    | _+2 => contradiction
  have firstGood : Good first.heap := by
    have made := make_safe (xs := [0,42]) good (by decide) (by decide) true {}
    have eq : make start.heap true [0,42] {} = .ok first.heap (first.val 0) := by rfl
    rw [eq] at made
    exact made.1.1
  have bad := (h.unpacked (word 0) 1 (by simp)).reply first.heap x [word 42] (0,0)
    first.heap [(123,0)] firstGood live rfl rfl rfl
  contradiction
open LinearIR LinearIR.Rows.Multi

def selected : UnpackTable := ⟨#[unpack.plain],#[callee]⟩
def targets : Targets := {unpack := [(word 0,1)]}
#guard (Coverage.checkedUnpack selected targets).isOk
theorem tableValid : selected.Valid targets := by
  constructor
  · intro i f info a b _
    cases i with
    | zero => cases a; cases b; rfl
    | succ => simp [selected] at a
  · intro j n m
    simp [targets] at m
    obtain ⟨rfl,rfl⟩ := m
    refine ⟨unpack.plain,callee,by decide,rfl,rfl,rfl,?_,rfl⟩
    simp [Deep.Check.locals,unpack,Fn.plain,Deep.Check.code,Deep.Check.last,Deep.free,Deep.needed,Deep.inputs]
    constructor
    · decide
    · change ∀ v ∈ [0], decide (v < 2) = true
      simp

-- A header with equal low bits is not a proof of the same function index.
#guard (word limit).val % limit == 0
#guard !(Coverage.checkedUnpack selected {unpack := [(word limit,1)]}).isOk

example (h : Heap) (g : Good h) (x : Cell) (w : Memory.Word) (live : Resides h x)
    (data : x.data = [word 0,w]) :
    selected.invoke h ⟨0,[x.ref,(0,0)],true⟩ =
      .ok (h,[(w.val,h.epoch w.val)]) :=
  (tableValid.project (j := word 0) (n := 1) (by simp [targets]) _ x [w] (0,0)
    g live data rfl).1
end CallBoundary
