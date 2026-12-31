import Yuta.Surface.WasmMemory.Unpack
namespace Surface.Wasm.Memory.Path

def capture (h : Heap) (w : Word) : Value := (w.val,h.epoch w.val)

variable {c : Context} {s : State} {i : Nat} {code : List Ins} {ys : List Operand}
  {x : Cell} {env : List Nat} {limit : Nat}

-- A prefix can read fewer words than the complete capture list.
theorem projections_run (d : Projections i code ys)
    (scope : Deep.Check.code limit env code = true) (zero : 0 ∈ env)
    (good : Good s.heap) (live : Resides s.heap x) (ref : Ref (view s) 0 x)
    (size : i + code.length < x.width) (out : List Operand) :
    ∃ t, Steps c s (tasks (code,.give out)) t [.last (.give out)] ∧
      (∀ r ∈ env, eval t (.var r) = eval s (.var r)) ∧
      ys.map (eval t) = ((x.data.drop (i+1)).take code.length).map (capture s.heap) := by
  induction d generalizing s env with
  | @nil i =>
    exact ⟨s,.nil,fun _ _ => rfl,rfl⟩
  | @cons i v code ys tail ih =>
    simp only [projection,Deep.Check.code,Deep.Check.dest,Deep.Check.newNames,
      Bool.and_eq_true,List.all_cons,List.contains_eq_mem] at scope
    have fresh : ∀ r ∈ env, r ≠ v := by
      intro r mem eq
      subst v
      simp [mem] at scope
    simp only [List.length_cons] at size
    have len : i+1 < x.width := by omega
    have rd := live_read good live ref len
    let w := x.data[i+1]'len
    have data : s.heap.mem (addr (s.val 0) (i+1)) = w := by
      rw [← (show x.ptr = s.val 0 from ref.1)]
      exact live.words _ _ (List.getElem?_eq_getElem len)
    let u := Path.bind s v w.val (s.heap.epoch w.val)
    have ok : setExp c s v (.load (.var 0) (8*(i+1))) = .ok u := by
      simp [setExp,read,rd,next,data,u]
    have newref : Ref (view u) 0 x := by
      simpa [Ref,u,view,Path.bind,put_ne (fresh 0 zero)] using ref
    obtain ⟨t,steps,keep,vals⟩ := ih (s := u) scope.2 (by simp [zero]) good live newref (by omega)
    refine ⟨t,.cons (.set ok) steps,?_,?_⟩
    · intro r mem
      rw [keep r (by simp [mem])]
      simp [eval,u,Path.bind,put_ne (fresh r mem)]
    · rw [List.map_cons,keep v (by simp),vals,List.drop_eq_getElem_cons len]
      simp [eval,u,Path.bind,put_at,capture,w]

theorem unpack_run {f : Body} {sig : IR.Sig}
    (ok : Pool.checkUnpack f sig = true) (scope : Deep.Check.locals f = true)
    (good : Good s.heap) (live : Resides s.heap x) (ref : Ref (view s) 0 x)
    (size : x.width = sig.captures.length+1) :
    ∃ t, Run c f s t (.give (x.data.tail.map (capture s.heap))) ∧ t.heap = s.heap := by
  obtain ⟨params,len,ys,eq,d⟩ := projections ok
  simp only [Deep.Check.locals,Bool.and_eq_true] at scope
  obtain ⟨t,steps,_,vals⟩ := projections_run (c := c) d scope.1.1.2 (by simp [params])
    good live ref (by omega) ys
  refine ⟨t,⟨.give ys,by rw [eq]; exact steps,?_⟩,projections_heap d steps⟩
  have all : x.data.tail.length ≤ f.code.length := by
    simp only [Cell.width] at size
    rw [List.length_tail]; omega
  simp only [Nat.zero_add,List.drop_one,List.take_of_length_le all] at vals
  rw [← vals]
  exact .give

end Surface.Wasm.Memory.Path
