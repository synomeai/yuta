import Yuta.Surface.WasmMemory.Uniform

namespace Surface.Wasm.Memory.Path
open Pool Pool.Budget

-- Unlike Replay, this tree needs no successful execution, even of a prefix.
inductive Schedule (p : Policy) : Facts → List Task → Prop where
  | atom {a b i k} (ok : scan p.ts a i = .ok b) (tail : Schedule p b k) :
      Schedule p a (.ins i :: k)
  | join {a b ds xs k} (ok : rename p.ts a ds xs = .ok b) (tail : Schedule p b k) :
      Schedule p a (.join ds xs :: k)
  | choose {a w cs ds k} (arms : ∀ code ys j, cs[j]? = some (code,ys) →
      (∃ b, Pool.arm p.ts a w cs.length j = .ok b))
      (rest : ∀ code ys j, cs[j]? = some (code,ys) → ∀ b, Pool.arm p.ts a w cs.length j = .ok b →
        Schedule p b (code.map Task.ins ++ .join ds ys :: k)) :
      Schedule p a (.ins (.switch w cs ds) :: k)
  | last {a b e} (ok : close p.ts p.id p.result a e = .ok b)
      (mem : b.log.reverse ∈ p.logs) : Schedule p a [.last e]
  | branch {a w cs} (arms : ∀ block j, cs[j]? = some block →
      (∃ b, Pool.arm p.ts a w cs.length j = .ok b))
      (rest : ∀ block j, cs[j]? = some block → ∀ b, Pool.arm p.ts a w cs.length j = .ok b → Schedule p b (tasks block)) :
      Schedule p a [.last (.switch w cs)]

variable {p : Policy} {a : Facts} {n : Nat} {code : List Ins} {k : List Task}
  {ss out : List Facts}

theorem schedule_blocks (ok : Done (blocks p.ts n ss code) out) (m : a ∈ ss)
    (cont : ∀ b ∈ out, Schedule p b k) : Schedule p a (code.map Task.ins ++ k) := by
  induction n generalizing ss out code k a with
  | zero =>
    cases code with
    | nil => rw [blocks.eq_1] at ok; rw [ok.pure] at cont; exact cont _ m
    | cons => rw [blocks.eq_2] at ok; exact False.elim ok.impossible; simp
  | succ n ih =>
    cases code with
    | nil => rw [blocks.eq_1] at ok; rw [ok.pure] at cont; exact cont _ m
    | cons i is =>
      obtain ⟨mid,h,tail⟩ := blocks_head ok
      have check := h a m
      simp only [List.map_cons,List.cons_append]
      cases i with
      | set | call | callPtr =>
        obtain ⟨b,u,v⟩ := check
        exact .atom v (ih tail u cont)
      | switch =>
        apply Schedule.choose
        · intro c ys j hit
          obtain ⟨b,_,u,_⟩ := check.2 c ys j hit
          exact ⟨b,u⟩
        intro c ys j hit
        obtain ⟨b,ends,u,v,joins⟩ := check.2 c ys j hit
        intro b' eq
        rw [u] at eq
        cases eq
        refine ih v (by simp) ?_
        intro t tm
        obtain ⟨z,q,e⟩ := joins t tm
        exact .join e (ih tail q cont)

theorem schedule_paths {e : Last} {logs : List (List Event)}
    (d : Done (paths p.ts p.id p.result n a code e) logs) (inc : logs ⊆ p.logs) :
    Schedule p a (tasks (code,e)) := by
  induction n generalizing a code e logs with
  | zero => rw [paths.eq_1] at d; exact False.elim d.impossible
  | succ n ih =>
    obtain ⟨ends,b,each⟩ := paths_head d
    apply schedule_blocks b (by simp)
    intro t m
    have h := each t m
    cases e with
    | switch =>
      apply Schedule.branch
      · rintro ⟨c,e⟩ j hit
        obtain ⟨z,_,d,_⟩ := h.2 c e j hit
        exact ⟨z,d⟩
      rintro ⟨c,e⟩ j hit
      obtain ⟨z,ls,d,sub,incl⟩ := h.2 c e j hit
      intro z' eq
      rw [d] at eq
      cases eq
      exact ih sub (List.Subset.trans incl inc)
    | give | again | call | callPtr =>
      obtain ⟨z,d,_,mem⟩ := h
      exact .last d (inc mem)

theorem schedule_next {c : Context} {s t : State} {l : List Task}
    (h : Schedule p a k) (one : Step c s k t l) :
    ∃ b, audit p.ts a s k = .ok b ∧ Schedule p b l := by
  cases one with
  | set | direct | indirect =>
    cases h with
    | atom ok tail => exact ⟨_,ok,tail⟩
  | join => cases h with | join ok tail => exact ⟨_,ok,tail⟩
  | choose hit =>
    cases h with
    | atom ok => contradiction
    | choose arms rest =>
      obtain ⟨b,d⟩ := arms _ _ _ hit
      exact ⟨b,d,rest _ _ _ hit b d⟩
  | endCase hit =>
    cases h with
    | last ok => contradiction
    | branch arms rest =>
      obtain ⟨b,d⟩ := arms _ _ hit
      exact ⟨b,d,rest _ _ hit b d⟩

theorem schedule_plan {ts : Types} {id : Nat} {f : Body} {sig : Signature} {cert : Certificate}
    (accepted : localPlan ts id f sig = .ok cert) :
    ∃ a, Facts.bindRow {} (List.range f.params) sig.args = .ok a ∧
      Schedule ⟨ts,id,sig.result,cert.logs⟩ a (tasks (f.code,f.last)) := by
  obtain ⟨a,logs,b,d,v⟩ := done_plan accepted
  refine ⟨a,b,schedule_paths (p := ⟨ts,id,sig.result,cert.logs⟩) d ?_⟩
  change logs ⊆ cert.logs
  rw [(validate_inv v).1]
  exact List.Subset.refl _

end Surface.Wasm.Memory.Path
