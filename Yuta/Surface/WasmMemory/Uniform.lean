import Yuta.Surface.WasmMemory.Prefix

namespace Surface.Wasm.Memory.Path
open Pool

variable {ts : Types} {id : Nat} {f : Body} {sig : Signature} {cert : Certificate}
  {a b : Facts} {k : List Task}

theorem schedule_at (ok : localPlan ts id f sig = .ok cert) (reach : At ts f sig a k) :
    Schedule ⟨ts,id,sig.result,cert.logs⟩ a k := by
  induction reach with
  | start e =>
    obtain ⟨_,h,s⟩ := schedule_plan ok
    rw [h] at e; cases e; exact s
  | atom _ e ih =>
    cases ih with
    | atom h rest => rw [show scan ts _ _ = _ from h] at e; cases e; exact rest
    | choose => contradiction
  | join _ e ih =>
    cases ih with
    | join h rest => rw [show rename ts _ _ _ = _ from h] at e; cases e; exact rest
  | choose _ hit e ih =>
    cases ih with
    | atom h => contradiction
    | choose _ rest => exact rest _ _ _ hit _ e
  | endCase _ hit e ih =>
    cases ih with
    | last h => contradiction
    | branch _ rest => exact rest _ _ hit _ e

-- The scanner has exactly one accepted form of tag expression.
theorem tag_source {v : Nat} {op : Operand} (ok : scan ts a (.set v (.tag op)) = .ok b) :
    ∃ r, op = .var r ∧ (a.scalar op = true →
      b = {a with log := Event.lookAt v :: a.log}) := by
  cases op with
  | const => contradiction
  | var r =>
    refine ⟨r,rfl,?_⟩
    intro scalar
    simp only [scan,scalar,↓reduceIte] at ok
    cases ok; rfl

theorem uniform_sites (ok : localPlan ts id f sig = .ok cert)
    (pop : Populated ts f sig) : UniformSites ts f sig cert.plan := by
  intro a v r k prev scalar
  cases schedule_at ok prev with
  | atom scanOk rest =>
    obtain ⟨_,_,record⟩ := tag_source scanOk
    obtain ⟨es,m,sub⟩ := prefix_log pop rest (.atom prev scanOk)
    exact no_site (cert := cert) (v := v) m (sub (by simp [record scalar])) r

theorem ptr_site {r : Nat} {ds : List Nat} {xs : List Operand} {es : List Event} {logs : List (List Event)}
    (ok : scan ts a (.callPtr ds (.var r) xs) = .ok b)
    (valid : validate logs = .ok cert) (m : es ∈ cert.logs) (sub : b.log ⊆ es) :
    ∃ fields d rest, a.roots.lookup r = some (.closure fields) ∧ ds = d::rest ∧
      widths cert.plan d r = [fields.length+1] ∧ ∀ log ∈ cert.logs, Event.lookAt d ∉ log := by
  obtain ⟨fields,d,rest,h,e,_,_,hit⟩ := scan_ptr ok
  obtain ⟨find,w⟩ := validate_site valid m (sub hit)
  exact ⟨fields,d,rest,h,e,w,cert.owned _ (List.mem_of_find?_eq_some find)⟩

end Surface.Wasm.Memory.Path
