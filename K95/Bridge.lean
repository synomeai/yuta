import K95.Environment

namespace Yuta.K95
open K92 K93 K94

-- A telescope of live closed arguments. The i-th application evaluates
-- its argument with n+i+1 fuel in the empty lexical environment.
inductive Ready (n : Nat) : List IR → List Val → Prop where
  | nil : Ready n [] []
  | snoc {xs vs x v} : Ready n xs vs →
      run (n+xs.length+1) [] x = .ok v → Ready n (xs ++ [x]) (v::vs)

def wrap : Nat → IR → IR
  | 0,b => b
  | k+1,b => wrap k (.lam b)

theorem prefixClosure {n xs vs} (h : Ready n xs vs) (b : IR) :
    run (n+xs.length+1) [] (xs.foldl IR.app (wrap xs.length (.lam b))) =
      .ok (.closure b vs) := by
  induction h generalizing b with
  | nil => rw [List.length_nil,Nat.add_zero,List.foldl_nil,wrap,run]; rfl
  | @snoc xs vs x v rest hv ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_cons,List.length_nil,wrap,← Nat.add_assoc]
    rw [run,ih]
    change (run (n+xs.length+1) [] x >>= fun y =>
      run (n+xs.length+1) (y::vs) (.lam b)) = _
    rw [hv]
    change run (n+xs.length+1) (v::vs) (.lam b) = _
    rw [run]; rfl

-- No assumption about the consumer, including fold, nested closures,
-- divergence at this budget, or errors. The last argument can also fail.
theorem applyFrame {n xs vs} (h : Ready n xs vs) (b x : IR) :
    run (n+xs.length+2) [] (.app (xs.foldl IR.app (wrap xs.length (.lam b))) x) =
    (do let v ← run (n+xs.length+1) [] x; run (n+xs.length+1) (v::vs) b) := by
  rw [run,prefixClosure h]; rfl

theorem skipGhost (n : Nat) (vs : List Val) (b : IR) :
    run (n+1) vs (.ghost b) = run n (.empty::vs) b := by rw [run]

-- A single change of context consists of relocating declarations and
-- supplying local terms. A subsequent specialization fuses in the target.
theorem transport {e f : Env} {m : Map} {t u : T} {σ τ : Nat → T}
    (l : Layout m e f) (ht : relocate m t = .ok u)
    (hs : ∀ i, relocate m (σ i) = .ok (τ i)) (ρ : Nat → T) :
    (relocate m (substT e σ t)).map (substT f ρ) =
      .ok (substT f (fun i => substT f ρ (τ i)) u) := by
  rw [moveSubst l ht hs,← fusion]; rfl

-- An installation with the wrong port identity is not justified by
-- the transport law, even if the local term syntax happens to agree.
theorem fromAudit {ps c s n wire} (h : audit ps c s n = .ok wire) :
    ∃ a, resolveClient ps c s n = .ok a ∧
      (∃ ir, emitClosed a n = .ok ir) ∧ emitOpen a n = .ok wire := by
  unfold audit at h
  cases r : resolveClient ps c s n <;> rw [r] at h
  · contradiction
  case ok a =>
    change (emitClosed a n >>= fun _ => emitOpen a n) = _ at h
    cases z : emitClosed a n <;> rw [z] at h
    · contradiction
    exact ⟨a,rfl,⟨_,z⟩,h⟩

end Yuta.K95

namespace Yuta.K95
open K92 K93 K94
private theorem successBind {a : Except ε α} {f : α → Except ε β} {b : β}
    (h : a >>= f = .ok b) : ∃ x, a = .ok x ∧ f x = .ok b := by
  cases a with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩

theorem resolved {ps c s n a} (h : resolveClient ps c s n = .ok a) :
    build ps n = .ok a.registry ∧ prepare a.registry c n = .ok a.user ∧
    a.keys = s.binding ∧ Images a.registry n s.binding a.user.ports a.terms ∧
    verifyAll a.registry a.user.names n 0
      (a.user.laws.map (plug a.registry.full a.terms)) s.proofs = .ok () := by
  unfold resolveClient at h
  obtain ⟨r,hr,h⟩ := successBind h
  obtain ⟨u,hu,h⟩ := successBind h
  obtain ⟨xs,hs,h⟩ := successBind h
  obtain ⟨⟨⟩,hp,h⟩ := successBind h
  cases h
  exact ⟨hr,hu,rfl,selected hs,hp⟩

private theorem fromMap {a : Except ε α} {f : ε → δ} {x : α}
    (h : a.mapError f = .ok x) : a = .ok x := by
  cases a <;> cases h; rfl

theorem loaded {ps c s wire w g n w' v}
    (h : load ps c s wire w g n = .ok (w',v)) :
    ∃ expected, audit ps c s n = .ok expected ∧ (wire != expected) = false ∧
      admit w g s.binding = .ok w' ∧ evaluate expected n = .ok v := by
  unfold load at h
  obtain ⟨x,hx,h⟩ := successBind h
  dsimp only at h
  split at h
  · contradiction
  rename_i same
  obtain ⟨_,hw,h⟩ := successBind h
  obtain ⟨_,hv,h⟩ := successBind h
  cases h
  exact ⟨x,fromMap hx,by simpa using same,fromMap hw,fromMap hv⟩
end Yuta.K95
