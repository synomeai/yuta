import Yuta.Surface.WasmMemory.NoFault
import Yuta.Surface.DeepCheck

namespace Surface.Wasm.Memory.Path
open Pool

-- Translate the zip check into the exact sequence of set instructions.
def projection (v i : Nat) := Ins.set v (.load (.var 0) (8*(i+1)))

inductive Projections : Nat → List Ins → List Operand → Prop where
  | nil {i} : Projections i [] []
  | cons {i v code ys} (tail : Projections (i+1) code ys) :
      Projections i (projection v i :: code) (.var v :: ys)

theorem projections {f : Body} {sig : IR.Sig} (ok : checkUnpack f sig = true) :
    f.params = 2 ∧ f.code.length = sig.captures.length ∧
      ∃ ys, f.last = .give ys ∧ Projections 0 f.code ys := by
  unfold checkUnpack at ok
  split at ok <;> try contradiction
  next ys eq =>
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨params,_⟩,_⟩,size⟩,len⟩,out,all⟩ := ok
    refine ⟨params,len.trans size,ys,eq,?_⟩
    have same := len.trans out.symm
    clear len out eq
    generalize f.code = code at same all ⊢
    generalize 0 = i at all ⊢
    induction code generalizing i ys with
    | nil => cases ys <;> simp_all [Projections.nil]
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        simp only [List.zip_cons_cons,List.zipIdx_cons,List.all_cons,Bool.and_eq_true] at all
        obtain ⟨head,tail⟩ := all
        split at head <;> try contradiction
        rename_i v off w j eq
        cases eq
        simp at head
        obtain ⟨rfl,rfl⟩ := head
        exact .cons (ih ys (by simpa using same) (i+1) tail)
  · simp at ok

variable {c : Context} {s t : State} {i : Nat} {code : List Ins} {ys : List Operand}

theorem projections_heap (d : Projections i code ys) {e : Last} {out : List Operand}
    (steps : Steps c s (tasks (code,.give out)) t [.last e]) : t.heap = s.heap := by
  induction d generalizing s with
  | nil =>
    cases steps with
    | nil => rfl
    | cons one => cases one
  | cons _ ih =>
    cases steps with
    | cons one rest =>
      cases one with
      | set ok =>
        rw [ih rest]
        simp only [setExp,next] at ok
        split at ok <;> try contradiction
        split at ok <;> try contradiction
        next =>
          cases ok
          rfl

-- A completed execution fixes the final state and rules out a failure
-- at every prefix, including a prefix ending before the first load.
theorem Projections.prefix {z : State} {out e k} (pr : Projections i code ys)
    (path : Steps c s (tasks (code,.give out)) t [.last e])
    (steps : Steps c s (tasks (code,.give out)) z k) :
    (∀ why, ¬ Stops c z k why) ∧ (∀ f, k = [.last f] → z = t ∧ f = e) := by
  induction pr generalizing s with
  | nil =>
    cases path with
    | cons one => cases one
    | nil =>
      cases steps with
      | cons one => cases one
      | nil =>
        constructor
        · intro _ stop; cases stop
        · intro f eq; cases eq; exact ⟨rfl,rfl⟩
  | cons _ ih =>
    cases path with
    | cons one tail =>
      cases one with
      | set ok =>
        cases steps with
        | nil =>
          refine ⟨?_,by intro f eq; cases eq⟩
          intro why stop
          cases stop with
          | set fail => rw [ok] at fail; contradiction
        | cons step rest =>
          cases step with
          | set ok' => rw [ok] at ok'; cases ok'; exact ih tail rest

-- Only the body selected by the function index may witness dispatch.
def Dispatch (fs : Array Body) (infos : Array IR.Info) (invoke : Invoke) :=
  ∀ h req u out, req.indirect = true → invoke h req = .ok (u,out) →
    ∃ f info c s t, fs[req.id]? = some f ∧ infos[req.id]? = some info ∧
      info.unpack = true ∧ s.heap = h ∧ t.heap = u ∧ Run c f s t (.give out)

theorem table_unpack {fs infos invoke} (check : CheckedTable fs infos)
    (dispatch : Dispatch fs infos invoke) : Unpack invoke := by
  intro h req u out indirect ok
  obtain ⟨f,info,c,s,t,a,b,flag,rfl,rfl,e,steps,_⟩ := dispatch _ _ _ _ indirect ok
  obtain ⟨_,_,ys,eq,d⟩ := projections (check _ _ _ a b flag)
  rw [eq] at steps
  exact projections_heap d steps

end Surface.Wasm.Memory.Path
