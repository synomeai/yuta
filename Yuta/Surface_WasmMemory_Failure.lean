import Yuta.Surface_WasmMemory_Field

namespace Surface.Wasm.Memory.Path

-- The last, unsuccessful operation does not produce a successor state.
-- Propagate the original fault rather than excluding it from execution.
inductive Stops (c : Context) (s : State) : List Task → Stop → Prop where
  | set {v e k why} (fail : setExp c s v e = .error why) :
      Stops c s (.ins (.set v e)::k) why
  | direct {ds id xs k why}
      (fail : call c s ds ⟨id,xs.map (eval s),false⟩ none = .error why) :
      Stops c s (.ins (.call ds id xs)::k) why
  | header {ds r xs k why} (fail : request s r xs = .error why) :
      Stops c s (.ins (.callPtr ds (.var r) xs)::k) why
  | indirect {ds r xs k req why} (get : request s r xs = .ok req)
      (fail : call c s ds req (some r) = .error why) :
      Stops c s (.ins (.callPtr ds (.var r) xs)::k) why
  | tail {r xs why} (fail : request s r xs = .error why) :
      Stops c s [.last (.callPtr (.var r) xs)] why
  | empty {w ds k} : Stops c s (.ins (.switch w [] ds)::k) (.trap s.heap)
  | emptyLast {w} : Stops c s [.last (.switch w [])] (.trap s.heap)

def Fails (c : Context) (f : Body) (s : State) (why : Stop) :=
  ∃ t k, Steps c s (tasks (f.code,f.last)) t k ∧ Stops c t k why

theorem until_stop {c : Context} {f : Body} {s : State} {why : Stop} {b : Boundary}
    (spec : CallSpec b c.invoke) (start : Safe c s) (fail : Fails c f s why) :
    ∃ t k, Preserves c s t ∧ Stops c t k why := by
  obtain ⟨t,k,path,last⟩ := fail
  exact ⟨t,k,steps_effect spec start path,last⟩

end Surface.Wasm.Memory.Path
