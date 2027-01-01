import Yuta.Surface_WasmMemory_Separation
import Yuta.Surface_WasmMemory_Declarations
import Yuta.Surface_WasmMemory_Captures

open Surface.Wasm Memory Memory.Path Pool
namespace NoFaultExample

def code : Fn := ⟨1,1,2,[.set 1 (.tag (.var 0))],[.var 1]⟩
def ts : Types := {defs := [("T",[[none]])],info := {
  sig := {args := [.data "T" true],result := [.num]}
  locals := [(0,.data "T" true),(1,.num)],matchesData := [(1,"T")]}}
#guard (IR.Check.program [("T",[[.num]])] #[ts.info] #[code]).isOk
def f := code.plain
def sig : Signature := ⟨[some "T"],[none]⟩
def cert : Certificate := match localPlan ts 0 f sig with
  | .ok d => d
  | .error _ => ⟨[],⟨[]⟩,by simp,by simp,by simp⟩
theorem accepted : localPlan ts 0 f sig = .ok cert := by rfl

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

def h := initial 1 0 [2] (fun _ => word 0)
def heap := match make h true [0,42] {} with
  | .ok t _ => t
  | _ => h
def s : State := {heap, val := fun _ => 8}
def x := freshCell 8 0 [0,42]
def a : Facts := {roots := [(0,.cell "T")],log := [.put 0]}
def first := tasks (f.code,f.last)
def last : List Task := [.last (.give [.var 1])]

inductive Mark : Label where
  | start {u} (eq : u = view s) : Mark a first u [x]
  | done {b u ns} (roots : b.roots = []) (fields : b.fields = []) : Mark b last u ns

theorem typed : Typing ts c api Mark := by
  constructor
  · intro b k u ns d
    cases d with
    | start eq =>
      subst u
      constructor
      · refine ⟨[x],?_,List.Subset.refl _,by simp [Linear]⟩
        have tree : Tree ts.defs (view s).start (.cell "T") (view s |>.val 0) [x] :=
          .cell (key := "T") (defs := ts.defs) (x := x) (j := word 0) (payload := [word 42]) (row := [none])
            (rows := [[none]]) rfl rfl (by decide) rfl rfl (.skip .nil)
        exact .cons (ys := []) tree (by intro y rest e; cases e; rfl) .nil
      · intros; contradiction
      · intro bad; contradiction
    | done roots fields =>
      constructor
      · refine ⟨[],?_,by simp,by simp [Linear]⟩
        rw [roots]; exact .nil
      · simp [fields]
      · trivial
  · intro b k u ns d t l ys m _ _ step ok _
    cases m with
    | start _ =>
      change Except.ok (scan ts a (.set 1 (.tag (.var 0))) |>.toOption.getD {}) = Except.ok d at ok
      cases ok
      cases step
      exact .done rfl rfl
    | done => cases step

theorem pop : Populated ts f sig := by
  intro b k d
  have eq : k = first ∨ k = last := by
    induction d with
    | start => exact .inl rfl
    | atom _ _ ih =>
      rcases ih with e | e <;> cases e
      exact .inr rfl
    | choose _ _ _ ih | join _ _ ih | endCase _ _ _ ih =>
      rcases ih with e | e <;> cases e
  rcases eq with rfl | rfl <;> trivial

example (fault : Fault) : ¬ Fails c f s (.violation fault) := by
  have good : Good h := initial_good _ _ _ _ (by decide)
  have made : make h true [0,42] {} = .ok s.heap 8 := by rfl
  have effect := make_safe (xs := [0,42]) good (by decide) (by decide) true {}
  rw [made] at effect
  have empty : Backed h [] := ⟨by simp,by simp⟩
  have back : Backed s.heap [x] := empty.make good made effect
  refine no_violation accepted rfl rfl pop typed calls
    (make_frame good made).1 rfl back ?_ (by simp [api]) ?_
  · exact fun _ m => m
  · intro b e
    change Except.ok a = Except.ok b at e
    cases e; exact .start rfl

#guard match setExp c s 1 (.tag (.var 0)) with
  | .ok t => t.heap.free 2 == [8]
  | _ => false

def unpackBody : Body := ⟨2,1,3,[.set 2 (.load (.var 0) 8)],.give [.var 2]⟩
def unpackSig : IR.Sig := {args := [.clo "C",.num],captures := [.num],result := [.num],role := .closure}
#guard checkUnpack unpackBody unpackSig
#guard Deep.Check.locals unpackBody
#guard !checkUnpack {unpackBody with code := [.set 2 (.load (.var 0) 0)]} unpackSig
#guard !Deep.Check.locals {unpackBody with code := [.set 0 (.load (.var 0) 8)]}

example (good : Good s.heap) (live : Resides s.heap x) :
    ∃ t, Run c unpackBody s t (.give [(42,0)]) ∧ t.heap = s.heap :=
  unpack_run (f := unpackBody) (sig := unpackSig) (x := x) rfl (by
    simp [Deep.Check.locals,unpackBody,Deep.Check.code,Deep.Check.last,Deep.free,Deep.needed,Deep.inputs]
    constructor
    · decide
    · change ∀ v ∈ [0], decide (v < 2) = true
      simp) good live ⟨rfl,rfl⟩ rfl

end NoFaultExample
