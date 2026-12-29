import Yuta.Surface.WasmMemory.Schedule
namespace Surface.Wasm.Memory.Path
open Pool

-- An empty switch traps, but produces no terminal log even for the
-- instructions before it. Record this extra syntactic condition explicitly.
def Populated (ts : Types) (f : Body) (sig : Signature) :=
  ∀ a k, At ts f sig a k → match k with
    | .ins (.switch _ cs _)::_ => cs ≠ []
    | [.last (.switch _ cs)] => cs ≠ []
    | _ => True

variable {p : Policy} {a : Facts} {k : List Task} {f : Body} {sig : Signature}

theorem prefix_log (pop : Populated p.ts f sig) (s : Schedule p a k)
    (prev : At p.ts f sig a k) : ∃ es ∈ p.logs, a.log ⊆ es := by
  induction s with
  | atom ok _ ih =>
    obtain ⟨es,m,sub⟩ := ih (.atom prev ok)
    exact ⟨es,m,List.Subset.trans (scan_history ok).log sub⟩
  | join ok _ ih =>
    obtain ⟨es,m,sub⟩ := ih (.join prev ok)
    exact ⟨es,m,List.Subset.trans (rename_history ok).log sub⟩
  | last ok m =>
    exact ⟨_,m,fun _ h => List.mem_reverse.mpr ((close_history ok).log h)⟩
  | @choose a w cs ds k arms _ ih =>
    have ne : cs ≠ [] := pop _ _ prev
    cases cs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨c,ys⟩ := z
      obtain ⟨b,ok⟩ := arms c ys 0 rfl
      obtain ⟨es,m,sub⟩ := ih c ys 0 rfl b ok (.choose prev (j := 0) rfl ok)
      exact ⟨es,m,List.Subset.trans (arm_history ok).log sub⟩
  | @branch a w cs arms _ ih =>
    have ne : cs ≠ [] := pop _ _ prev
    cases cs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨b,ok⟩ := arms z 0 rfl
      obtain ⟨es,m,sub⟩ := ih z 0 rfl b ok (.endCase prev (j := 0) rfl ok)
      exact ⟨es,m,List.Subset.trans (arm_history ok).log sub⟩

def Indexed (p : Policy) (plan : PoolPlan) :=
  ∀ es ∈ p.logs, ∀ site, Event.openCell site ∈ es →
    widths plan site.tag site.root = site.widths

theorem prefix_site {plan : PoolPlan} {b : Facts} {i : Ins}
    (indexed : Indexed p plan) (pop : Populated p.ts f sig)
    (prev : At p.ts f sig a (.ins i::k)) (ok : scan p.ts a i = .ok b)
    (tail : Schedule p b k) (site : ParkSite) (hit : Event.openCell site ∈ b.log) :
    widths plan site.tag site.root = site.widths := by
  obtain ⟨es,m,sub⟩ := prefix_log pop tail (.atom prev ok)
  exact indexed _ m _ (sub hit)

theorem registered_width {plan : PoolPlan} {v r n : Nat}
    (m : n ∈ widths plan v r) (pos : 0 < n) : n ∈ plan.sizes := by
  unfold widths at m
  cases e : plan.sites.find? (fun a => a.tag == v && a.root == r) with
  | none => simp [e] at m
  | some a =>
    simp [e] at m
    exact List.mem_flatMap.mpr ⟨a,List.mem_of_find?_eq_some e,
      List.mem_filter.mpr ⟨m,decide_eq_true pos⟩⟩

end Surface.Wasm.Memory.Path
