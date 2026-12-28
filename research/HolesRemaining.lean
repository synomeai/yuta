import research.HolesFoundState

/-! B3.2g. A residual is a requirement on completions at a chosen boundary. -/
namespace Remaining
variable {A B C D : Type}

def pull (plug : A → B) (post : B → C) : A → C := post ∘ plug
theorem stages (f : A → B) (g : B → C) (p : C → D) :
    pull f (pull g p) = pull (g ∘ f) p := rfl

namespace Words
abbrev Goal (A B : Type) := List A → List B
def atPrefix (g : Goal A B) (p : List A) := pull (p ++ ·) g

-- No as-yet-unreported common prefix.
def Normal (r : Goal A B) := ∀ u : List B, (∀ t, u <+: r t) → u = []
structure Split (g : Goal A B) where
  sent : List B
  rest : Goal A B
  law : ∀ t, g t = sent ++ rest t
  ready : Normal rest

theorem splitExists (g : Goal A B) : Nonempty (Split g) := by
  classical
  by_cases h : Normal g
  · exact ⟨⟨[],g,by simp,h⟩⟩
  unfold Normal at h
  replace h := Classical.not_forall.mp h
  obtain ⟨u,hn⟩ := h
  have common : ∀ t, u <+: g t := Classical.byContradiction (fun e => hn (fun v => False.elim (e v)))
  have ne : u ≠ [] := fun e => hn (fun _ => e)
  let f : Goal A B := fun t => (g t).drop u.length
  have sub (t) : g t = u ++ f t := by
    obtain ⟨v,hv⟩ := common t
    simp [f,← hv]
  have smaller : (f []).length < (g []).length := by
    have e := congrArg List.length (sub [])
    rw [List.length_append] at e
    have : 0 < u.length := by cases u <;> simp_all
    omega
  obtain ⟨s⟩ := splitExists f
  exact ⟨⟨u++s.sent,s.rest,fun t => by rw [sub t,s.law,List.append_assoc],s.ready⟩⟩
termination_by (g []).length
decreasing_by exact smaller

theorem cancel {f g : Goal A B} (a : Normal f) (b : Normal g) {u v : List B}
    (eq : ∀ t, u ++ f t = v ++ g t) : u = v ∧ f = g := by
  have same : u = v := by
    rcases List.append_eq_append_iff.mp (eq []) with ⟨s,hs,_⟩|⟨s,hs,_⟩
    · subst v
      have z := a s (fun t => ⟨g t,by
        have h := eq t; rw [List.append_assoc] at h
        exact (List.append_cancel_left h).symm⟩)
      simp [z]
    · subst u
      have z := b s (fun t => ⟨f t,by
        have h := eq t; rw [List.append_assoc] at h
        exact List.append_cancel_left h⟩)
      simp [z]
  subst v
  exact ⟨rfl,funext fun t => List.append_cancel_left (eq t)⟩

noncomputable def norm (g : Goal A B) := Classical.choice (splitExists g)
noncomputable def R (g : Goal A B) (p : List A) := (norm (atPrefix g p)).rest
noncomputable def advance (r : Goal A B) (a : A) := norm (atPrefix r [a])

-- Prefix extension induces both the output and the next residual.
theorem step (g : Goal A B) (p : List A) (a : A) :
    (norm (atPrefix g (p++[a]))).sent =
      (norm (atPrefix g p)).sent ++ (advance (R g p) a).sent ∧
    R g (p++[a]) = (advance (R g p) a).rest := by
  apply cancel (norm _).ready (advance _ _).ready
  intro t
  rw [← (norm (atPrefix g (p++[a]))).law,List.append_assoc,
    ← (advance (R g p) a).law]
  change g ((p++[a])++t) = _ ++ (norm (atPrefix g p)).rest ([a]++t)
  rw [← (norm (atPrefix g p)).law,List.append_assoc]
  rfl

-- Any implementation with irreversible output must distinguish different
-- normalized residuals, even if it buffers MORE than needed.
theorem minimal (g : Goal A B) (state : List A → C) (emit : List A → List B)
    (finish : C → Goal A B)
    (ok : ∀ p t, g (p++t) = emit p ++ finish (state p) t) {p q}
    (h : state p = state q) : R g p = R g q := by
  have factor (s : List A) : R g s = (norm (finish (state s))).rest := by
    apply (cancel (norm (atPrefix g s)).ready (norm (finish (state s))).ready
      (u := (norm (atPrefix g s)).sent)
      (v := emit s ++ (norm (finish (state s))).sent) ?_).2
    intro t
    rw [← (norm (atPrefix g s)).law,List.append_assoc,← (norm (finish (state s))).law]
    exact ok s t
  rw [factor p,factor q,h]

-- Obtain a reachable carrier. Unreachable encodings are never required.
def State (g : Goal A B) := {r : Goal A B // ∃ p, R g p = r}
noncomputable def start (g : Goal A B) : State g := ⟨R g [],[],rfl⟩
noncomputable def update {g : Goal A B} (s : State g) (a : A) : State g :=
  ⟨(advance s.val a).rest,by
    obtain ⟨p,e⟩ := s.property
    exact ⟨p++[a],by rw [(step g p a).2,e]⟩⟩

theorem copy (p : List A) : R (id : Goal A A) p = id := by
  have n : Normal (id : Goal A A) := by intro s h; simpa using h []
  exact (cancel (norm (atPrefix id p)).ready n (u := (norm (atPrefix id p)).sent)
    (v := p) (fun t => ((norm (atPrefix id p)).law t).symm)).2

theorem reverse (p : List Bool) :
    R List.reverse p = fun xs => xs.reverse ++ p.reverse := by
  have n : Normal (fun xs : List Bool => xs.reverse ++ p.reverse) := by
    intro s h
    have f := h [false]
    have t := h [true]
    cases s <;> simp_all
  exact (cancel (norm (atPrefix List.reverse p)).ready n
    (u := (norm (atPrefix List.reverse p)).sent) (v := []) (fun t => by
      rw [← (norm (atPrefix List.reverse p)).law]
      simp [atPrefix,pull])).2

structure Machine (A B C : Type) where
  last : C → List B
  send : C → A → List B
  next : C → A → C

def eval (m : Machine A B C) (s : C) : Goal A B
  | [] => m.last s
  | a::xs => m.send s a ++ eval m (m.next s a) xs

def Local (m : Machine A B C) (meaning : C → Goal A B) :=
  (∀ s, m.last s = meaning s []) ∧
  ∀ s a xs, m.send s a ++ meaning (m.next s a) xs = meaning s (a::xs)

-- The representation lemma is exactly the local certificate when all
-- carrier elements are intended to denote valid states.
theorem certificate (m : Machine A B C) (meaning : C → Goal A B) :
    Local m meaning ↔ ∀ s xs, eval m s xs = meaning s xs := by
  constructor
  · intro h s xs
    induction xs generalizing s with
    | nil => exact h.1 s
    | cons a xs ih => rw [eval,ih,h.2]
  · intro h
    refine ⟨fun s => h s [],fun s a xs => ?_⟩
    rw [← h,← h,eval]

noncomputable def canonical (g : Goal A B) : Machine A B (State g) :=
  ⟨fun s => s.val [],fun s a => (advance s.val a).sent,update⟩

theorem localLaw (g : Goal A B) : Local (canonical g) Subtype.val :=
  ⟨fun _ => rfl,fun s a xs => ((advance s.val a).law xs).symm⟩

theorem realizes (g : Goal A B) (xs : List A) :
    (norm g).sent ++ eval (canonical g) (start g) xs = g xs := by
  rw [(certificate _ _).mp (localLaw g)]
  have e : atPrefix g [] = g := by funext t; simp [atPrefix,pull]
  change _ ++ R g [] xs = _
  rw [R,e,← (norm g).law]

-- In the reverse example the pending output is an ordinary list. Its
-- meaning forces the update; the lemma does not depend on a search order.
def revMachine : Machine Bool Bool (List Bool) :=
  ⟨id,fun _ _ => [],fun acc x => x::acc⟩

theorem recovered :
    Local revMachine (fun acc xs => xs.reverse ++ acc) := by
  constructor
  · simp [revMachine]
  · intro s a xs; simp [revMachine]

theorem exactWorker (s xs : List Bool) :
    eval revMachine s xs = FoundState.worker xs s := by
  rw [(certificate _ _).mp recovered,FoundState.workerLaw]

theorem forcedUpdate (next : List Bool → Bool → List Bool)
    (ok : Local (⟨id,fun _ _ => [],next⟩ : Machine Bool Bool (List Bool))
      (fun s xs => xs.reverse ++ s)) : ∀ s a, next s a = a::s := by
  intro s a; simpa using ok.2 s a []

end Words

-- Multi-answer contracts: what can be forgotten depends on whether one
-- implementation or all allowed replacements are to be retained.
namespace Choices
def Uniform (obs : A → B) (allow : A → C → Prop) :=
  ∃ f : B → C, ∀ a, allow a (f (obs a))

theorem uniformIff (obs : A → B) (allow : A → C → Prop) :
    Uniform obs allow ↔ ∀ b, ∃ c, ∀ a, obs a = b → allow a c := by
  constructor
  · rintro ⟨f,h⟩ b
    exact ⟨f b,fun a e => e ▸ h a⟩
  · intro h
    exact ⟨fun b => (h b).choose,fun a => (h _).choose_spec a rfl⟩

theorem lossy :
    Uniform (fun _ : Bool => ()) (fun x y : Bool => x = y ∨ y = false) ∧
    ¬ Residual.Exact (fun x y : Bool => x = y ∨ y = false) (fun _ => ()) := by
  refine ⟨⟨fun _ => false,fun _ => .inr rfl⟩,fun h => ?_⟩
  have := (h true false).mp rfl true
  simp at this

theorem triple :
    (∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j) ∧
    ¬ Uniform (fun _ : Fin 3 => ()) (fun i j : Fin 3 => j ≠ i) := by
  refine ⟨by decide,?_⟩
  rintro ⟨f,h⟩
  exact h (f ()) rfl

end Choices
end Remaining
