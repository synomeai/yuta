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

theorem projections_safe {x : Cell} {env : List Nat} {limit : Nat} {out : List Operand}
    {l : List Task} {fault : Fault} (d : Projections i code ys)
    (scope : Deep.Check.code limit env code = true) (zero : 0 ∈ env)
    (good : Good s.heap) (live : Resides s.heap x) (ref : Ref (view s) 0 x)
    (size : i + code.length < x.width)
    (steps : Steps c s (tasks (code,.give out)) t l) :
    ¬ Stops c t l (.violation fault) := by
  induction d generalizing s env with
  | nil =>
    cases steps with
    | nil => intro stop; cases stop
    | cons one => cases one
  | @cons i v code ys tail ih =>
    simp only [projection,Deep.Check.code,Deep.Check.dest,Deep.Check.newNames,
      Bool.and_eq_true,List.all_cons,List.contains_eq_mem] at scope
    have ne : 0 ≠ v := by
      intro eq
      subst v
      simp [zero] at scope
    have len : i+1 < x.width := by simp only [List.length_cons] at size; omega
    have rd := live_read good live ref len
    let y := (s.heap.mem (addr (s.val 0) (i+1))).val
    have ok : setExp c s v (.load (.var 0) (8*(i+1))) =
        .ok (Path.bind s v y (s.heap.epoch y)) := by
      simp [setExp,read,rd,next,y]
    cases steps with
    | nil =>
      intro stop
      cases stop with
      | set fail => rw [ok] at fail; contradiction
    | cons one rest =>
      cases one with
      | set step =>
        rw [ok] at step
        cases step
        refine ih (s := Path.bind s v y (s.heap.epoch y)) scope.2 (by simp [zero]) good live ?_ ?_ rest
        · simpa [Ref,view,Path.bind,put_ne ne] using ref
        · simp only [List.length_cons] at size; omega

theorem unpack_safe {f : Body} {sig : IR.Sig} {x : Cell} {fault : Fault}
    (ok : checkUnpack f sig = true) (scope : Deep.Check.locals f = true)
    (good : Good s.heap) (live : Resides s.heap x) (ref : Ref (view s) 0 x)
    (size : x.width = sig.captures.length+1) : ¬ Fails c f s (.violation fault) := by
  obtain ⟨params,len,ys,eq,d⟩ := projections ok
  simp only [Deep.Check.locals,Bool.and_eq_true] at scope
  rintro ⟨_,_,steps,stop⟩
  rw [eq] at steps
  exact projections_safe d scope.1.1.2 (by simp [params]) good live ref (by omega) steps stop

-- Only the body selected by the function index may witness dispatch.
def Dispatch (fs : Array Body) (infos : Array IR.Info) (invoke : Invoke) :=
  ∀ h req u out, req.indirect = true → invoke h req = .ok (u,out) →
    ∃ f info c s t, fs[req.id]? = some f ∧ infos[req.id]? = some info ∧
      info.unpack = true ∧ s.heap = h ∧ t.heap = u ∧ Run c f s t (.give out)

def CheckedTable (fs : Array Body) (infos : Array IR.Info) :=
  ∀ (j : Nat) (f : Body) (info : IR.Info), fs[j]? = some f → infos[j]? = some info → info.unpack = true →
    checkUnpack f info.sig = true

theorem table_unpack {fs infos invoke} (check : CheckedTable fs infos)
    (dispatch : Dispatch fs infos invoke) : Unpack invoke := by
  intro h req u out indirect ok
  obtain ⟨f,info,c,s,t,a,b,flag,rfl,rfl,e,steps,_⟩ := dispatch _ _ _ _ indirect ok
  obtain ⟨_,_,ys,eq,d⟩ := projections (check _ _ _ a b flag)
  rw [eq] at steps
  exact projections_heap d steps

end Surface.Wasm.Memory.Path
