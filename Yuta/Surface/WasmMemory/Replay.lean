import Yuta.Surface.WasmMemory.Paths
import Yuta.Surface.WasmMemory.Run

namespace Surface.Wasm.Memory.Path
open Pool Pool.Budget

-- The branch comes from the running locals. The checker has no choice of
-- a different arm in this replay.
def audit (ts : Types) (a : Facts) (s : State) : List Task → Test Facts
  | .ins (.switch w cs _)::_ => Pool.arm ts a w cs.length (branch cs.length (eval s w).1)
  | .ins x::_ => scan ts a x
  | .join ds xs::_ => rename ts a ds xs
  | .last (.switch w cs)::_ => Pool.arm ts a w cs.length (branch cs.length (eval s w).1)
  | _ => throw .join

structure Policy where
  ts : Types
  id : Nat
  result : Row
  logs : List (List Event)

inductive Replay (c : Context) (p : Policy) :
    Facts → State → List Task → State → Exit → Prop where
  | stop {a s e x u} (last : Finish s e x)
      (ok : close p.ts p.id p.result a e = .ok u)
      (empty : u.roots.isEmpty = true) (mem : u.log.reverse ∈ p.logs) :
      Replay c p a s [.last e] s x
  | more {a s k b t l u x} (step : Step c s k t l) (ok : audit p.ts a s k = .ok b)
      (rest : Replay c p b t l u x) : Replay c p a s k u x

def Covered (c : Context) (p : Policy) (a : Facts) (k : List Task) :=
  ∀ {s t e x}, Steps c s k t [.last e] → Finish t e x → Replay c p a s k t x

variable {c : Context} {p : Policy} {a : Facts} {n : Nat} {is : List Ins}
  {k : List Task} {ss out : List Facts}

theorem lift_blocks (d : Done (blocks p.ts n ss is) out) (m : a ∈ ss)
    (after : ∀ t ∈ out, Covered c p t k) : Covered c p a (is.map Task.ins ++ k) := by
  induction n generalizing ss out is a k with
  | zero =>
    cases is with
    | nil => rw [blocks.eq_1] at d; rw [d.pure] at after; exact after _ m
    | cons => rw [blocks.eq_2] at d; exact False.elim d.impossible; simp
  | succ n ih =>
    cases is with
    | nil => rw [blocks.eq_1] at d; rw [d.pure] at after; exact after _ m
    | cons i is =>
      obtain ⟨mid,h,tail⟩ := blocks_head d
      have check := h a m
      have cont : ∀ t ∈ mid, Covered c p t (is.map Task.ins ++ k) := fun t mt => ih tail (a := t) mt after
      simp only [List.map_cons,List.cons_append]
      intro s t e x steps fin
      cases steps with
      | cons one rest =>
        cases one with
        | set ok =>
          obtain ⟨b,u,v⟩ := check
          exact .more (.set ok) v (cont b u rest fin)
        | direct ok =>
          obtain ⟨b,u,v⟩ := check
          exact .more (.direct ok) v (cont b u rest fin)
        | indirect get ok =>
          obtain ⟨b,u,v⟩ := check
          exact .more (.indirect get ok) v (cont b u rest fin)
        | choose hit =>
          obtain ⟨b,ends,u,v,j⟩ := check.2 _ _ _ hit
          refine .more (.choose hit) u (ih v (by simp) ?_ rest fin)
          intro z hz start stop last y path end_
          obtain ⟨next,mem,renameOk⟩ := j z hz
          cases path with
          | cons act tail =>
            cases act
            exact .more .join renameOk (cont next mem tail end_)

theorem lift_paths {e : Last} {logs : List (List Event)}
    (d : Done (paths p.ts p.id p.result n a is e) logs) (inc : logs ⊆ p.logs) :
    Covered c p a (tasks (is,e)) := by
  induction n generalizing a is e logs with
  | zero => rw [paths.eq_1] at d; exact False.elim d.impossible
  | succ n ih =>
    obtain ⟨ends,b,each⟩ := paths_head d
    apply lift_blocks b (by simp)
    intro t m s u last x steps fin
    have h := each t m
    cases steps with
    | nil =>
      cases fin with
      | give | again | tail | indirect =>
        obtain ⟨z,d,empty,mem⟩ := h
        exact .stop (by constructor <;> assumption) d empty (inc mem)
    | cons one rest =>
      cases one with
      | endCase hit =>
        rename_i w cs b
        obtain ⟨code,end_⟩ := b
        obtain ⟨z,ls,d,sub,incl⟩ := h.2 _ _ _ hit
        exact .more (.endCase hit) d (ih sub (List.Subset.trans incl inc) rest fin)

theorem local_replay {ts : Types} {id : Nat} {f : Body} {sig : Signature} {cert : Certificate}
    {s t : State} {x : Exit} (accepted : localPlan ts id f sig = .ok cert)
    (run : Run c f s t x) :
    ∃ start, Facts.bindRow {} (List.range f.params) sig.args = .ok start ∧
      Replay c ⟨ts,id,sig.result,cert.logs⟩ start s (tasks (f.code,f.last)) t x := by
  obtain ⟨a,logs,b,d,v⟩ := done_plan accepted
  obtain ⟨e,path,fin⟩ := run
  refine ⟨a,b,?_⟩
  apply lift_paths (p := ⟨ts,id,sig.result,cert.logs⟩) d _ path fin
  change logs ⊆ cert.logs
  rw [(validate_inv v).1]
  exact List.Subset.refl _

end Surface.Wasm.Memory.Path
