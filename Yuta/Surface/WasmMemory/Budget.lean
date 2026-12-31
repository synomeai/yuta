import Yuta.Surface.WasmMemory.Sites

namespace Surface.Wasm.Memory.Path
open Pool Pool.Budget

def Done (job : Job α) (x : α) : Prop :=
  ∃ start stop, job.run.run start = some (.ok x,stop)

variable {α β : Type}

theorem Done.bind {job : Job α} {f : α → Job β} {y : β}
    (d : Done (job >>= f) y) : ∃ x, Done job x ∧ Done (f x) y := by
  obtain ⟨i,j,d⟩ := d
  change (job.run.run i >>= fun z => (ExceptT.bindCont f z.1).run z.2) = some (.ok y,j) at d
  cases h : job.run.run i with
  | none => simp [h,ExceptT.bindCont] at d
  | some p =>
    obtain ⟨a,k⟩ := p
    cases a with
    | error => simp [h,ExceptT.bindCont] at d
    | ok x =>
      simp [h,ExceptT.bindCont] at d
      exact ⟨x,⟨i,k,h⟩,k,j,d⟩

theorem Done.test {x : Test α} {a : α} (d : Done (Budget.test x) a) : x = .ok a := by
  obtain ⟨i,j,h⟩ := d
  exact (Prod.mk.inj (Option.some.inj (show some (x,i) = some (.ok a,j) from h))).1

theorem Done.pure {x y : α} (d : Done (pure x) y) : y = x := by
  obtain ⟨i,j,h⟩ := d
  change some (Except.ok x,i) = some (Except.ok y,j) at h
  exact (Except.ok.inj (Prod.mk.inj (Option.some.inj h)).1).symm

theorem Done.impossible {e : Reason} {x : α} (d : Done (throw e) x) : False := by
  obtain ⟨i,j,h⟩ := d
  change some (Except.error e,i) = some (Except.ok x,j) at h
  cases h

theorem Done.loop {xs : List α} {before out : List β}
    {step : α → List β → Job (ForInStep (List β))}
    (d : Done (forIn xs before step) out)
    (P : α → List β → Prop)
    (one : ∀ a acc r, Done (step a acc) r →
      ∃ mid, r = .yield mid ∧ acc ⊆ mid ∧ ∀ end_, mid ⊆ end_ → P a end_) :
    before ⊆ out ∧ ∀ a ∈ xs, P a out := by
  induction xs generalizing before with
  | nil =>
    rw [List.forIn_nil] at d
    rw [d.pure]
    simp
  | cons a xs ih =>
    rw [List.forIn_cons] at d
    obtain ⟨r,e,f⟩ := d.bind
    obtain ⟨mid,rfl,sub,ok⟩ := one a before r e
    obtain ⟨rest,all⟩ := ih f
    refine ⟨List.Subset.trans sub rest,?_⟩
    intro b m
    rcases List.mem_cons.mp m with rfl | m
    · exact ok _ rest
    · exact all b m

theorem done_plan {ts : Types} {id : Nat} {f : Body} {a : Signature} {c : Certificate}
    (e : localPlan ts id f a = .ok c) :
    ∃ s logs, Facts.bindRow {} (List.range f.params) a.args = .ok s ∧
      Done (paths ts id a.result 1000 s f.code f.last) logs ∧ validate logs = .ok c := by
  have d : Done (plan ts id f a) c := by
    unfold localPlan atRate Budget.run at e
    split at e <;> cases e
    next h => exact ⟨_,_,h⟩
  unfold plan at d
  obtain ⟨s,b,d⟩ := d.bind
  obtain ⟨logs,p,v⟩ := d.bind
  exact ⟨s,logs,b.test,p,v.test⟩

end Surface.Wasm.Memory.Path
