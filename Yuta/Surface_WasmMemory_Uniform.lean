import Yuta.Surface_WasmMemory_Prefix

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

theorem indexed_plan {plan : PoolPlan} (ok : localPlan ts id f sig = .ok cert)
    (eq : plan = cert.plan) : Indexed ⟨ts,id,sig.result,cert.logs⟩ plan := by
  exact fun es m => (recorded_plan ok eq es m).opened

theorem recorded_at {plan : PoolPlan} (ok : localPlan ts id f sig = .ok cert)
    (eq : plan = cert.plan) (pop : Populated ts f sig) (reach : At ts f sig a k) :
    Recorded plan a.log := by
  obtain ⟨es,m,sub⟩ := prefix_log pop (schedule_at ok reach) reach
  exact (recorded_plan ok eq es m).restrict sub

variable {r v : Nat} {plan : PoolPlan}

theorem Recorded.scalar (record : Recorded plan b.log)
    (ok : scan ts a (.set v (.tag (.var r))) = .ok b) (noneRoot : a.roots.lookup r = none) :
    widths plan v r = [] := by
  rcases scan_tag ok with ⟨_,e⟩ | ⟨_,_,hit,_⟩
  · exact record.shared v (by simp [e]) r
  · rw [noneRoot] at hit; contradiction

theorem uniform_sites (ok : localPlan ts id f sig = .ok cert)
    (pop : Populated ts f sig) : UniformSites ts f sig cert.plan := by
  intro a v r k prev scalar
  cases schedule_at ok prev with
  | atom scanOk _ =>
    exact (recorded_at ok rfl pop (.atom prev scanOk)).scalar scanOk
      (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp scalar).1)

theorem ptr_site {r : Nat} {ds : List Nat} {xs : List Operand} {es : List Event} {logs : List (List Event)}
    (ok : scan ts a (.callPtr ds (.var r) xs) = .ok b)
    (valid : validate logs = .ok cert) (m : es ∈ cert.logs) (sub : b.log ⊆ es) :
    ∃ fields d rest, a.roots.lookup r = some (.closure fields) ∧ ds = d::rest ∧
      widths cert.plan d r = [fields.length+1] ∧ ∀ log ∈ cert.logs, Event.lookAt d ∉ log := by
  obtain ⟨fields,d,rest,h,e,_,_,hit⟩ := scan_ptr ok
  obtain ⟨find,w⟩ := validate_site valid m (sub hit)
  exact ⟨fields,d,rest,h,e,w,cert.owned _ (List.mem_of_find?_eq_some find)⟩

end Surface.Wasm.Memory.Path
