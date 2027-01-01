import Yuta.Kernel_FoundState

/-! B3.2g. A residual is a requirement on completions at a chosen boundary. -/
namespace Remaining
variable {A B C : Type}

namespace Words
abbrev Goal (A B : Type) := List A → List B
def atPrefix (g : Goal A B) (p : List A) := g ∘ (p ++ ·)

-- With no access to the rest of the prefix, a summary must carry enough
-- information even if the producer may have already emitted some output.
structure Stream (A B S : Type) where
  state : List A → S
  emitted : List A → List B
  finish : S → Goal A B

def Realizes (p : Stream A B C) (spec : Goal A B) :=
  ∀ xs rest, p.emitted xs ++ p.finish (p.state xs) rest = spec (xs ++ rest)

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

/-- Normalizing after irreversible output appends any further common prefix
to that output. The normalized remainder is independent of the split point. -/
theorem normalizeAfter {g f : Goal A B} {u : List B}
    (law : ∀ t, u ++ f t = g t) :
    (norm g).sent = u ++ (norm f).sent ∧ (norm g).rest = (norm f).rest := by
  apply cancel (norm g).ready (norm f).ready
  intro t
  rw [← (norm g).law, List.append_assoc, ← (norm f).law, law]

theorem step (g : Goal A B) (p : List A) (a : A) :
    (norm (atPrefix g (p++[a]))).sent =
      (norm (atPrefix g p)).sent ++ (advance (R g p) a).sent ∧
    R g (p++[a]) = (advance (R g p) a).rest := by
  apply normalizeAfter (f := atPrefix (R g p) [a])
  intro t
  change _ ++ (norm (atPrefix g p)).rest ([a] ++ t) = g ((p++[a])++t)
  rw [← (norm (atPrefix g p)).law,List.append_assoc]
  rfl

open Yuta.Information (Image emit Factors Keeps)

/-- Even when a stream buffers extra output, its state determines the
normalized remainder. Normalizing its finish function supplies the decoder. -/
theorem minimal {g : Goal A B} (p : Stream A B C) (ok : Realizes p g) :
    Keeps p.state (R g) := by
  have factor : Factors (R g) p.state :=
    ⟨fun s => (norm (p.finish s)).rest, fun xs =>
      (normalizeAfter (g := atPrefix g xs) (f := p.finish (p.state xs))
        (u := p.emitted xs) (ok xs)).2.symm⟩
  exact factor.keeps

abbrev State (g : Goal A B) := Image (R g)
noncomputable def start (g : Goal A B) : State g := emit (R g) []
noncomputable def update {g : Goal A B} (s : State g) (a : A) : State g :=
  ⟨(advance s.val a).rest,by
    obtain ⟨p,e⟩ := s.property
    exact ⟨p++[a],by rw [(step g p a).2,e]⟩⟩

/-- A stream with no common prefix left to send already computes the
canonical residual. -/
theorem residualOfNormal {g : Goal A B} (p : Stream A B C) (ok : Realizes p g)
    (xs : List A) (ready : Normal (p.finish (p.state xs))) :
    R g xs = p.finish (p.state xs) :=
  (cancel (norm (atPrefix g xs)).ready ready (u := (norm (atPrefix g xs)).sent)
    (v := p.emitted xs) (fun t => ((norm (atPrefix g xs)).law t).symm.trans
      (ok xs t).symm)).2

def immediate : Stream A A Unit := ⟨fun _ => (), id, fun _ rest => rest⟩
theorem immediateCopy : Realizes (immediate (A := A)) id := fun _ _ => rfl

def buffer : Stream A A (List A) :=
  ⟨List.reverse,fun _ => [],fun acc rest => rest.reverse ++ acc⟩
theorem bufferReverse : Realizes (buffer (A := A)) List.reverse := by
  intro xs rest; simp [buffer]

theorem copy (p : List A) : R (id : Goal A A) p = id := by
  apply residualOfNormal immediate immediateCopy p
  intro s h
  simpa [immediate] using h []

-- Two distinct possible last letters rule out any common output prefix.
theorem reverseNormal (acc : List Bool) :
    Normal (fun xs : List Bool => xs.reverse ++ acc) := by
  intro s h
  cases s with
  | nil => rfl
  | cons b bs =>
    obtain ⟨_, f⟩ := h [false]
    obtain ⟨_, t⟩ := h [true]
    have e : false = true := (List.cons.inj f).1.symm.trans (List.cons.inj t).1
    contradiction

theorem reverse (p : List Bool) :
    R List.reverse p = fun xs => xs.reverse ++ p.reverse :=
  residualOfNormal buffer bufferReverse p (reverseNormal p.reverse)

-- This lower bound needs no choice of a normalized split.
theorem delayed (p : Stream Bool Bool C) (h : Realizes p List.reverse) (xs : List Bool) :
    p.emitted xs = [] := by
  apply reverseNormal xs.reverse
  intro t
  exact ⟨p.finish (p.state xs) t, (h xs t).trans (List.reverse_append ..)⟩

theorem reverseNeedsMemory (p : Stream Bool Bool C) (h : Realizes p List.reverse) :
    Function.Injective p.state := by
  intro xs ys eq
  have a := h xs []
  have b := h ys []
  simp only [delayed p h, List.nil_append,List.append_nil,eq] at a b
  simpa using congrArg List.reverse (a.symm.trans b)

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

/-- Running the transitions actually reaches the representative named by
each prefix. This also holds when resuming after an earlier prefix. -/
theorem resume (g : Goal A B) (p xs : List A) :
    xs.foldl update (emit (R g) p) = emit (R g) (p ++ xs) := by
  induction xs generalizing p with
  | nil => simp
  | cons a xs ih =>
    have next : update (emit (R g) p) a = emit (R g) (p ++ [a]) :=
      Subtype.ext (step g p a).2.symm
    rw [List.foldl_cons, next, ih, List.append_assoc]
    rfl

noncomputable def canonicalStream (g : Goal A B) : Stream A B (State g) :=
  ⟨fun p => p.foldl update (start g), fun p => (norm (atPrefix g p)).sent, eval (canonical g)⟩

/-- The lower bound is attained at every prefix, including the empty one. -/
theorem realizes (g : Goal A B) : Realizes (canonicalStream g) g := by
  intro p xs
  change _ ++ eval (canonical g) (p.foldl update (emit (R g) [])) xs = _
  rw [resume, List.nil_append, (certificate _ _).mp (localLaw g)]
  exact ((norm (atPrefix g p)).law xs).symm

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
open Yuta.Information (Uniform)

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
