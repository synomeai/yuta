import Yuta.Surface.Change

/-! Exact minimisation for a specified set of observations. Two distinct
questions share one search: what implies a result, and which concrete
bodies suffice to construct an open derivation? Neither search assumes
that a failed attempt to prove equality is a counterexample. -/
namespace Surface.Recheck.Minimal

variable {α β : Type}

/-- Preserve source order. This search is for small, explicit vocabularies. -/
def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => let rest := subsets xs; rest ++ rest.map (x :: ·)

theorem subsets_iff (xs ys : List α) : ys ∈ subsets xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [subsets]
  | cons x xs ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    simp [and_comm, eq_comm]

variable [DecidableEq α]

/-- Keep the successful candidates. Compare against every successful smaller
candidate, since hiding a definition need not preserve elaboration. -/
def search (pool : List α) (ok : List α → Bool) :=
  if ok [] then [[]] else
  let good := (subsets pool).filter ok
  good.filter fun xs => good.all fun ys => decide (ys.Sublist xs → ys = xs)

def MinimalFor (pool : List α) (ok : List α → Prop) (xs : List α) :=
  xs.Sublist pool ∧ ok xs ∧ ∀ ys, ys.Sublist xs → ok ys → ys = xs

theorem search_iff (pool : List α) (ok : List α → Bool) (P : List α → Prop)
    (spec : ∀ xs, ok xs = true ↔ P xs) (xs : List α) :
    xs ∈ search pool ok ↔ MinimalFor pool P xs := by
  unfold search
  split
  · rename_i h
    have p := (spec []).mp h
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨List.nil_sublist _,p,fun _ s _ => List.sublist_nil.mp s⟩
    · exact fun m => (m.2.2 [] (List.nil_sublist _) p).symm
  simp only [List.mem_filter, subsets_iff, spec, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨sub,h⟩,m⟩ => ⟨sub,h,fun ys s p => m ys ⟨s.trans sub,p⟩ s⟩,
    fun ⟨sub,h,m⟩ => ⟨⟨sub,h⟩,fun ys hy s => m ys s hy.2⟩⟩

/-- A model may be infinite. The premise is implication on admissible
replacements, relative to one fixed reference version. -/
def Sufficient (allowed : β → Prop) (holds : β → α → Prop) (goal : β → Prop)
    (xs : List α) := ∀ w, allowed w → (∀ x ∈ xs, holds w x) → goal w

/-- A single deletion characterizes necessity, even over infinite worlds. -/
theorem required_iff (allowed : β → Prop) (holds : β → α → Prop) (goal : β → Prop)
    (xs : List α) (x : α) :
    (∀ ys ⊆ xs, Sufficient allowed holds goal ys → x ∈ ys) ↔
    ∃ w, allowed w ∧ ¬goal w ∧ ∀ y ∈ xs, y ≠ x → holds w y := by
  classical
  constructor
  · intro least
    apply Classical.byContradiction; intro no
    have ok : Sufficient allowed holds goal (xs.filter (· != x)) := by
      intro w hw assm
      apply Classical.byContradiction; intro bad
      exact no ⟨w,hw,bad,fun y hy ne => assm y (by simp [hy,ne])⟩
    have h := least _ List.filter_sublist.subset ok
    simp at h
  · intro witnesses ys sub ok
    apply Classical.byContradiction; intro miss
    obtain ⟨w,hw,bad,rest⟩ := witnesses
    exact bad (ok w hw fun y hy => rest y (sub hy) (fun eq => miss (eq ▸ hy)))

/-- Each retained premise needs a replacement refuting the goal while
preserving all the other retained premises. Conversely these witnesses
rule out *every* strictly smaller support, even for infinite models. -/
theorem witnesses_iff (allowed : β → Prop) (holds : β → α → Prop) (goal : β → Prop)
    (xs : List α) :
    (∀ ys ⊆ xs, Sufficient allowed holds goal ys → xs ⊆ ys) ↔
    ∀ x ∈ xs, ∃ w, allowed w ∧ ¬goal w ∧ ∀ y ∈ xs, y ≠ x → holds w y := by
  simp only [← required_iff]
  exact ⟨fun h x hx ys sub ok => h ys sub ok hx,
    fun h ys sub ok x hx => h x hx ys sub ok⟩

/-- For a finite model retain only the failures of the observation.
A passing check in a bad world cannot distinguish it from the reference. -/
def supports (worlds : List β) (pool : List α) (test : β → α → Bool) (goal : β → Bool) :=
  let bad := worlds.filter fun w => !goal w
  let useful := pool.filter fun x => bad.any fun w => !test w x
  search useful fun xs => bad.all fun w => !(xs.all (test w))

theorem supports_iff (worlds : List β) (pool : List α) (test : β → α → Bool)
    (goal : β → Bool) (xs : List α) :
    xs ∈ supports worlds pool test goal ↔
      MinimalFor pool (Sufficient (· ∈ worlds) (fun w x => test w x = true)
        (fun w => goal w = true)) xs := by
  let bad := worlds.filter fun w => !goal w
  let useful := fun x => bad.any fun w => !test w x
  let ok := Sufficient (· ∈ worlds) (fun w x => test w x = true) (fun w => goal w = true)
  apply Iff.trans (b := MinimalFor (pool.filter useful) ok xs)
  case h₂ =>
    constructor
    · exact fun h => ⟨h.1.trans List.filter_sublist,h.2⟩
    · rintro ⟨sub,h,m⟩
      have keep : xs.filter useful = xs := by
        apply m _ List.filter_sublist
        intro w hw pass
        apply Classical.byContradiction
        intro fail
        apply fail
        apply h w hw
        intro x hx
        apply Classical.byContradiction
        intro no
        exact no (pass x (List.mem_filter.mpr ⟨hx,List.any_eq_true.mpr
          ⟨w,List.mem_filter.mpr ⟨hw,by simpa using fail⟩,by simpa using no⟩⟩))
      exact ⟨by simpa only [keep] using sub.filter useful,h,m⟩
  unfold supports
  dsimp only
  apply search_iff
  intro ys
  simp only [List.all_eq_true, List.mem_filter, Bool.not_eq_true']
  constructor
  · intro h w hw pass
    apply Classical.byContradiction; intro bad
    have f := h w ⟨hw,by simpa using bad⟩
    simp [List.all_eq_true.mpr pass] at f
  · intro h w hw
    cases e : ys.all (test w) with
    | false => rfl
    | true => exact absurd (h w hw.1 (List.all_eq_true.mp e)) (by simp [hw.2])

/-- A candidate belongs to every sufficient set iff deleting it from
the full vocabulary already permits a counterexample. -/
def forced (worlds : List β) (pool : List α) (test : β → α → Bool) (goal : β → Bool) :=
  pool.filter fun x => worlds.any fun w =>
    !goal w && pool.all (fun y => y == x || test w y)

theorem forced_iff (worlds : List β) (pool : List α) (test : β → α → Bool)
    (goal : β → Bool) (x : α) :
    x ∈ forced worlds pool test goal ↔ x ∈ pool ∧
      ∀ ys ⊆ pool, Sufficient (· ∈ worlds) (fun w y => test w y = true)
        (fun w => goal w = true) ys → x ∈ ys := by
  simp only [forced, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  apply and_congr_right
  intro _
  rw [required_iff]
  have alt (y : α) (p : Prop) : (y = x ∨ p) ↔ (y ≠ x → p) := by
    by_cases h : y = x <;> simp [h]
  simp only [Bool.not_eq_true, alt]

theorem least_iff (worlds : List β) (pool : List α) (test : β → α → Bool)
    (goal : β → Bool) :
    let ok := Sufficient (· ∈ worlds) (fun w x => test w x = true) (fun w => goal w = true)
    (∃ xs ⊆ pool, ok xs ∧ ∀ ys ⊆ pool, ok ys → xs ⊆ ys) ↔
      ok (forced worlds pool test goal) := by
  intro ok
  constructor
  · rintro ⟨xs,sub,safe,least⟩ w hw pass
    exact safe w hw fun x hx => pass x ((forced_iff ..).mpr
      ⟨sub hx,fun ys hy h => least ys hy h hx⟩)
  · intro h
    exact ⟨_,List.filter_sublist.subset,h,fun ys hy ok' _ hx =>
      ((forced_iff ..).mp hx).2 ys hy ok'⟩

omit [DecidableEq α] in
/-- A finite table can justify an unrestricted claim only with coverage.
It suffices to represent every bad world by a bad row passing at least
the same tests. This hypothesis is not inferred from sampling. -/
theorem transfer (allowed : β → Prop) (holds : β → α → Prop) (goal : β → Prop)
    (worlds : List β) (sound : ∀ v ∈ worlds, allowed v)
    (cover : ∀ w, allowed w → ¬goal w →
      ∃ v ∈ worlds, ¬goal v ∧ ∀ x, holds w x → holds v x) (xs : List α) :
    Sufficient (· ∈ worlds) holds goal xs ↔ Sufficient allowed holds goal xs := by
  constructor
  · intro h w hw pass
    apply Classical.byContradiction
    intro bad
    obtain ⟨v,hv,fail,more⟩ := cover w hw bad
    exact fail (h v hv fun x hx => more x (pass x hx))
  · exact fun h w hw => h w (sound w hw)

omit [DecidableEq α] in
/-- Even infinitely many replacements have a finite separating family
for a fixed finite vocabulary. This existence proof does not decide
whether a counterexample exists for a particular program. -/
theorem finite_basis (allowed : β → Prop) (holds : β → α → Prop)
    (goal : β → Prop) (pool : List α) :
    ∃ worlds : List β, worlds.length ≤ (subsets pool).length ∧
      (∀ v ∈ worlds, allowed v ∧ ¬goal v) ∧
      ∀ xs, xs.Sublist pool →
        (Sufficient (· ∈ worlds) holds goal xs ↔ Sufficient allowed holds goal xs) := by
  classical
  let bad := fun (xs : List α) (w : β) =>
    allowed w ∧ ¬goal w ∧ ∀ x ∈ xs, holds w x
  let pick := fun xs => if h : ∃ w, bad xs w then some h.choose else none
  refine ⟨(subsets pool).filterMap pick,List.length_filterMap_le ..,?_⟩
  have valid : ∀ w ∈ (subsets pool).filterMap pick, allowed w ∧ ¬goal w := by
    intro w hw
    obtain ⟨xs,_,hit⟩ := List.mem_filterMap.mp hw
    unfold pick at hit
    split at hit
    · rename_i h
      obtain rfl := Option.some.inj hit
      exact ⟨h.choose_spec.1,h.choose_spec.2.1⟩
    · contradiction
  refine ⟨valid,fun xs sub => ⟨?_,fun ok v hv => ok v (valid v hv).1⟩⟩
  intro ok w hw pass
  apply Classical.byContradiction
  intro fail
  have h : ∃ v, bad xs v := ⟨w,hw,fail,pass⟩
  have mem : h.choose ∈ (subsets pool).filterMap pick :=
    List.mem_filterMap.mpr ⟨xs,(subsets_iff ..).mpr sub,by simp [pick,h]⟩
  exact h.choose_spec.2.1 (ok h.choose mem h.choose_spec.2.2)

/-- A concrete refutation for every element of an output support. -/
theorem necessary {worlds : List β} {pool xs : List α} {test : β → α → Bool}
    {goal : β → Bool} (h : xs ∈ supports worlds pool test goal) :
    ∀ x ∈ xs, ∃ w ∈ worlds, goal w ≠ true ∧
      ∀ y ∈ xs, y ≠ x → test w y = true := by
  apply (witnesses_iff (· ∈ worlds) (fun w x => test w x = true)
    (fun w => goal w = true) xs).mp
  intro ys sub ok
  have m := ((supports_iff ..).mp h).2.2
  have eq := m (xs.filter ys.contains) List.filter_sublist (by
    intro w hw pass
    exact ok w hw fun y hy => pass y (by simp [sub hy,hy]))
  intro x hx
  have mem : x ∈ xs.filter ys.contains := by rwa [eq]
  exact List.contains_iff_mem.mp (List.mem_filter.mp mem).2

/-- Concrete definitions required by the checker for a fixed declaration.
Only declaration jobs should be abstracted, never provider groups. -/
def bodies (j : Job) : List String :=
  j.input.flatMap fun m => (itemsOf m).filterMap fun i =>
    let k := m.name ++ "." ++ i.name
    if k != j.name && (i matches .fn {body := some _, ..}) then some k else none

def contexts (old : History) (j : Job) :=
  search (bodies j) fun ks => (check old (j.abstractExcept ks)).judgment.result.isOk

/-- Resolve the job before abstracting. Do not turn the body of a
whole provider group, or an absent observation, into assumptions. -/
def declaration (old : History) (files : Sources) (key : String) :
    Err (List (List String)) := do
  let jobs ← plan .declarations files old
  let [j] := jobs.filter (·.name == key) | throw s!"expected a single declaration {key}"
  unless (keysOf j.input).contains key && j.input.all (·.of.isNone) do
    throw s!"cannot abstract a grouped check for {key}"
  return contexts old j

theorem contexts_iff (old : History) (j : Job) (ks : List String) :
    ks ∈ contexts old j ↔ MinimalFor (bodies j)
      (fun keep => ∃ b, Approved build (j.abstractExcept keep).input b) ks := by
  apply search_iff
  intro keep
  rw [check_eq]
  let ms := (j.abstractExcept keep).input
  have spec (b : World) : accept ms = .ok b ↔ Approved build ms b :=
    approved_iff ⟨ms,accept ms,rfl⟩ b
  change (accept ms).isOk = true ↔ ∃ b, Approved build ms b
  simp only [← spec]
  cases accept ms <;> simp [Except.isOk,Except.toBool]

/-- For a fixed family of edits find sets of checks whose success
implies that every requested judgment succeeds. Include rejected edits. -/
def passed (rs : List Report) (k : String) :=
  (rs.any (·.name == k)) && rs.all fun r => r.name != k || r.judgment.result.isOk

def rechecks (edits : List (List Report)) (watch : List String) :=
  let pool := (edits.flatMap (fun rs => rs.map (·.name))).eraseDups
  supports edits pool passed (fun rs => watch.all (passed rs))

theorem passed_iff (rs : List Report) (k : String) :
    passed rs k = true ↔ (∃ r ∈ rs, r.name = k) ∧
      ∀ r ∈ rs, r.name = k → ∃ b, Approved build r.judgment.input b := by
  simp only [passed, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  simp only [← approved_iff r.judgment]
  by_cases eq : r.name = k <;> cases r.judgment.result <;> simp [eq,Except.isOk,Except.toBool]

def Accepted (rs : List Report) (k : String) :=
  (∃ r ∈ rs, r.name = k) ∧ ∀ r ∈ rs, r.name = k → ∃ b, Approved build r.judgment.input b

theorem rechecks_iff (edits : List (List Report)) (watch ks : List String) :
    ks ∈ rechecks edits watch ↔
      MinimalFor (edits.flatMap (fun rs => rs.map (·.name))).eraseDups
        (Sufficient (· ∈ edits) Accepted (fun rs => ∀ k ∈ watch, Accepted rs k)) ks := by
  unfold rechecks
  rw [supports_iff]
  simp only [List.all_eq_true, passed_iff, Accepted]
  rfl

/-- Choose from supplied proof blocks. The final joint checker remains
authoritative, including for proofs with dependencies on other blocks. -/
def proofs (c : Change) (extra : List Spec) :=
  search (extra.map (·.name)).eraseDups fun ks =>
    (c.finish (extra.filter fun m => ks.contains m.name)).isOk

theorem proofs_iff (c : Change) (extra : List Spec) (ks : List String) :
    ks ∈ proofs c extra ↔ MinimalFor (extra.map (·.name)).eraseDups
      (fun keep => ∃ w, Approved allAtOnce
        (oneName (c.versions.all ++ c.comparison.toList ++
          extra.filter (fun m => keep.contains m.name))) w) ks := by
  apply search_iff
  intro keep
  simp only [← Change.finish_iff c]
  cases c.finish (extra.filter fun m => keep.contains m.name) <;>
    simp [Except.isOk,Except.toBool]

/-- These observations are deliberately about the printed answer at
specified arguments. A failed call is an error, never an unequal result. -/
structure Call where
  key : String
  args : List String := []
  deriving Repr, DecidableEq

inductive Premise where
  | definition (key : String)
  | answer (call : Call)
  deriving Repr, DecidableEq

structure Row where
  index : Nat
  agreed : List Premise
  changed : List Call
  deriving Repr

def Row.holds (r : Row) (p : Premise) := r.agreed.contains p
def Row.preserves (r : Row) := r.changed.isEmpty

def answers (rows : List Row) (pool : List Premise) :=
  supports rows pool.eraseDups Row.holds Row.preserves

theorem answers_iff (rows : List Row) (pool keep : List Premise) :
    keep ∈ answers rows pool ↔ MinimalFor pool.eraseDups
      (Sufficient (· ∈ rows) (fun r x => x ∈ r.agreed) (fun r => r.changed = [])) keep := by
  unfold answers
  rw [supports_iff]
  simp [Row.holds,Row.preserves]

def counterexample (rows : List Row) (keep : List Premise) (p : Premise) :=
  rows.find? fun r => !r.preserves && keep.all fun q => q == p || r.holds q

theorem counterexample_exists {rows : List Row} {pool keep : List Premise}
    (h : keep ∈ answers rows pool) {p : Premise} (hp : p ∈ keep) :
    (counterexample rows keep p).isSome = true := by
  obtain ⟨r,hr,bad,rest⟩ := necessary h p hp
  simp only [counterexample,List.find?_isSome,Bool.and_eq_true,List.all_eq_true]
  refine ⟨r,hr,by simpa using bad, ?_⟩
  intro q hq
  by_cases e : q = p
  · simp [e]
  · simp [rest q hq e]

private theorem filter_success (p : α → Err Bool) (xs ys : List α)
    (ok : xs.filterM p = .ok ys) :
    (∀ x ∈ xs, ∃ b, p x = .ok b) ∧
    (∀ x, x ∈ ys ↔ x ∈ xs ∧ p x = .ok true) := by
  have loop (zs acc out : List α) (h : List.filterAuxM p zs acc = .ok out) :
      (∀ x ∈ zs, ∃ b, p x = .ok b) ∧
      (∀ x, x ∈ out ↔ x ∈ acc ∨ x ∈ zs ∧ p x = .ok true) := by
    induction zs generalizing acc with
    | nil =>
      change Except.ok acc = (Except.ok out : Err _) at h
      cases h
      simp
    | cons a zs ih =>
      rw [List.filterAuxM] at h
      cases e : p a with
      | error err => rw [e] at h; contradiction
      | ok b =>
        rw [e] at h
        obtain ⟨valid,mem⟩ := ih (cond b (a::acc) acc) h
        refine ⟨?_,?_⟩
        · simpa [e] using valid
        · intro x
          rw [mem,List.mem_cons]
          by_cases ex : x = a <;> cases b <;> simp [ex,e,or_comm]
  unfold List.filterM at ok
  cases h : List.filterAuxM p xs [] with
  | error err => rw [h] at ok; contradiction
  | ok out =>
    rw [h] at ok
    change Except.ok out.reverse = (Except.ok ys : Err _) at ok
    cases ok
    simpa using loop xs [] out h

def different {old ms prev ns} (a : Session old ms) (b : Session prev ns)
    (call : Call) : Err Bool := do
  let x ← a.checked.run call.key call.args
  let y ← b.checked.run call.key call.args
  pure (x != y)

def agrees {old ms prev ns} (a : Session old ms) (b : Session prev ns)
    (p : Premise) : Err Bool := do
  match p with
  | .definition k =>
    let some l := (meant ms).lookup k | throw s!"unknown old declaration {k}"
    let some r := (meant ns).lookup k | throw s!"unknown new declaration {k}"
    pure (l.item.same r.item)
  | .answer call => return !(← different a b call)

def compare {old ms prev ns} (a : Session old ms) (b : Session prev ns)
    (index : Nat) (pool : List Premise) (watch : List Call) : Err Row := do
  let agreed ← pool.filterM (agrees a b)
  return ⟨index,agreed,← watch.filterM (different a b)⟩

theorem compare_sound {old ms prev ns} {a : Session old ms} {b : Session prev ns}
    {i pool watch r} (ok : compare a b i pool watch = .ok r) :
    (∀ p, p ∈ r.agreed ↔ p ∈ pool ∧ agrees a b p = .ok true) ∧
    (∀ c ∈ watch, ∃ x y, a.checked.run c.key c.args = .ok x ∧
      b.checked.run c.key c.args = .ok y ∧ (c ∈ r.changed ↔ x ≠ y)) := by
  unfold compare at ok
  cases h : pool.filterM (agrees a b) with
  | error err => rw [h] at ok; contradiction
  | ok ps =>
    rw [h] at ok
    cases k : watch.filterM (different a b) with
    | error err => rw [k] at ok; contradiction
    | ok cs =>
      rw [k] at ok
      change Except.ok (Row.mk i ps cs) = (Except.ok r : Err _) at ok
      cases ok
      refine ⟨(filter_success _ _ _ h).2,?_⟩
      intro c hc
      obtain ⟨valid,mem⟩ := filter_success _ _ _ k
      obtain ⟨v,hv⟩ := valid c hc
      unfold different at hv
      cases e : a.checked.run c.key c.args with
      | error err => rw [e] at hv; contradiction
      | ok x =>
        rw [e] at hv
        cases f : b.checked.run c.key c.args with
        | error err => rw [f] at hv; contradiction
        | ok y =>
          refine ⟨x,y,rfl,rfl,?_⟩
          change c ∈ cs ↔ x ≠ y
          rw [mem]
          simp [hc,different,e,f,bind,pure,Except.bind,Except.pure]

/-- Rows are indexed by the supplied edits, starting at zero. Always add
the reference itself so that even an empty family checks the calls. -/
def explore {old ms} (a : Session old ms) (edits : List Sources)
    (pool : List Premise) (watch : List Call) (replace : Option (List String) := none) :
    Err (List Row) := do
  let base ← compare a a edits.length pool watch
  let rows ← edits.zipIdx.mapM fun (files,i) => do
    let next ← a.advance files
    if let some keys := replace then discard (a.change next.2 keys [])
    compare a next.2 i pool watch
  return rows ++ [base]

/-- Offer definitions on the derivation slice and point observations
of nullary operations. Parameterised calls require explicit arguments. -/
def candidates {old ms} (a : Session old ms) (replace : List String) (watch : List Call) :=
  let b := a.graph
  let keys := b.slice replace (watch.map (·.key))
  keys.flatMap fun k =>
    let base := [Premise.definition k]
    match b.source.lookup k with
    | some ⟨.fn {law := false, params := [], tparams := [], ..},_⟩ =>
      if watch.any (·.key == k) || !(keysOf (interface ms)).contains k then base
      else base ++ [.answer ⟨k,[]⟩]
    | _ => base

/-- The goal is observable output. The graph only proposes premises. -/
def analyse {old ms} (a : Session old ms) (edits : List Sources)
    (replace : List String) (watch : List Call) : Err (List Row × List (List Premise)) := do
  let pool := candidates a replace watch
  let rows ← explore a edits pool watch (some replace)
  return (rows,answers rows pool)

/-- Include failures as well as successes. A renamed or missing job
cannot silently stand for the successful check of a different one. -/
def checkEdits (old : History) (edits : List Sources) (watch : List String) :
    Err (List (List String)) := do
  let rows ← edits.mapM fun files => recheck old files .declarations
  for k in watch do
    unless rows.any (fun rs => rs.any (·.name == k)) do throw s!"unknown judgment {k}"
  return rechecks rows watch

end Surface.Recheck.Minimal
