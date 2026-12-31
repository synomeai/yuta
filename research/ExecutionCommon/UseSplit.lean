import ResultSub

/-! Two observations of one use derivation. No new executable judgement.
The result account describes possible input dependencies, not exact reachability. -/
namespace UseSplit
open UK2 UK3 Param Yuta.Memory
open ResultSub (supp present)
open ReadSub (both need args)

-- The residual account may overlap the retained one at a many input.
def Part (u : Uses) (m : ReadSub.Mask) : Prop :=
  ∃ keep rest, u = plus keep rest ∧ supp keep = m

variable {u v : Uses} {m n : ReadSub.Mask}

theorem empty (u : Uses) : Part u ReadSub.zero :=
  ⟨UK3.zero,u,(zeroPlus _).symm,rfl⟩

-- Any subset of the live support gives an exact split of both channels.
-- This includes intermediate returns as well as the final result.
theorem ofSubset (h : ∀ i, m i = true → supp u i = true) : Part u m := by
  refine ⟨fun i => if m i then u i else 0,fun i => if m i then 0 else u i,?_,?_⟩
  · funext i
    dsimp only [plus]
    cases m i <;> simp only [Bool.false_eq_true,↓reduceIte]
    · exact (YutaUsage.Rig.za _).symm
    · rw [YutaUsage.Rig.ac,YutaUsage.Rig.za]
  · funext i
    cases e : m i
    · simp only [supp,e,Bool.false_eq_true,↓reduceIte]; rfl
    · simp only [supp,e,↓reduceIte]; exact h i e

-- Captures and the conservative branch rule use the entire read mask.
theorem ofMask (h : Yuta.Memory.Mask u m) : Part u m := by
  apply ofSubset
  intro i hit
  unfold supp
  cases z : (u i).get 1
  · exact Bool.noConfusion (hit.symm.trans ((h i).1 z))
  · rfl
  · rfl

theorem Part.add (a : Part u m) (b : Part v n) : Part (plus u v) (both m n) := by
  obtain ⟨k,r,rfl,rfl⟩ := a
  obtain ⟨l,s,rfl,rfl⟩ := b
  exact ⟨plus k l,plus r s,by rw [plusAssoc,plusLeft r,← plusAssoc],ResultSub.add k l⟩

theorem Part.weight (a : Part u m) (b : YutaUsage.Mode) (on : b.live = true) :
    Part (times b.weight u) m := by
  obtain ⟨k,r,rfl,rfl⟩ := a
  refine ⟨_,_,scaleAdd _ _ _,?_⟩
  funext i
  change present (b.weight.get 1 * (k i).get 1) = present ((k i).get 1)
  cases b with
  | pass mode => cases mode <;> first | contradiction | cases (k i).get 1 <;> rfl
  | _ => contradiction

theorem Part.dropTwo (a : Part u m) : Part (tail (tail u)) (ReadSub.bind m 2) := by
  obtain ⟨k,r,rfl,rfl⟩ := a
  exact ⟨tail (tail k),tail (tail r),rfl,rfl⟩

-- Follow Paid itself. A call or split consumes the subject shell.
-- A constructor keeps the full result dependencies of its live children.
theorem fromPaid {d g t z} (p : Paid d g t z u) :
    ∀ full, Part u ((need z).ask full) := by
  induction p using Paid.rec
    (motive_2 := fun _ _ _ es v _ => Part v ((args es).ask true))
    (motive_3 := fun _ _ _ _ _ _ _ => True) with
  | var h =>
    intro full
    cases full
    · exact empty _
    · exact ofMask (Paid.var (d := d) h).tracks
  | imm => exact fun _ => empty _
  | lam p _ _ _ =>
    have h := p.tracks
    rw [← ReadSub.usage] at h
    exact fun _ => ofMask (fun i => h (i+1))
  | app _ _ _ _ l r => exact fun _ => (l false).add r
  | pack _ _ h | intro _ _ _ h => exact fun _ => h
  | split _ _ _ _ _ _ l r => exact fun _ => (l false).add (r true).dropTwo
  | elim _ _ _ _ arms bill l _ =>
    intro full
    have a := arms.tracks bill
    rw [← ReadSub.usesArms] at a
    exact (l false).add (ofMask a)
  | nil => exact empty _
  | skip _ _ h =>
    obtain ⟨k,r,e,s⟩ := h
    rw [e]
    exact ⟨k,_,plusLeft _ _ _,s⟩
  | keep on _ _ l r => exact ((l true).weight _ on).add r
  | _ => intros; trivial

-- Same source generator, including arbitrary valid renamings.
theorem fromSpends {s g h t ρ} (c : BindingFlow.Source s g t)
    (maps : Param.Maps s (Fused.sub ρ) g h) (closed : (flat s).slots = [])
    (sp : Spends (flat s) h (UK3.run (Fused.sub ρ) t) u) :
    let q : BindingFlow.Produced := c.gen ρ
    Yuta.Memory.Mask u q.schedule.uses ∧ ∀ full, Part u (q.ask full) := by
  obtain ⟨z,p⟩ := erasePaid closed sp
  rw [← c.correct maps p.tree]
  dsimp only
  rw [(BindingFlow.result z).1,(BindingFlow.result z).2.1,Tree.use]
  exact ⟨p.tracks,fromPaid p⟩

theorem emitted {s g t z} (c : UnifiedRelease.Source s g t)
    (p : Paid (flat s) g t z u) :
    let q := UnifiedRelease.emit c
    Yuta.Memory.Mask u q.body.uses ∧ ∀ full, Part u (q.ask full) := by
  change Yuta.Memory.Mask u (UnifiedRelease.emit c).rights.use ∧
    ∀ full, Part u ((UnifiedRelease.emit c).rights.ask full)
  rw [(UnifiedRelease.outputs c p).1,ReadSub.usage]
  exact ⟨p.tracks,fromPaid p⟩

theorem Part.substitute (a : Part u m) (w : Uses) :
    Part (Usage.replaceTop w u) (fun i => (m 0 && supp w i) || m (i+1)) := by
  obtain ⟨k,r,rfl,rfl⟩ := a
  exact ⟨_,_,(Usage.replaceLinear w).add k r,ResultSub.subst w k⟩

theorem Part.swap (a : Part u m) (b : Part v n) :
    Part (plus v u) (both m n) := by
  rw [plusComm]
  exact a.add b

-- A once slot cannot be charged on both sides. No such claim for many.
theorem once {k r : Uses} {i} (e : u = plus k r) (o : (u i).get 1 = 1) :
    supp k i = !supp r i := by
  rw [e] at o
  change (k i).get 1 + (r i).get 1 = 1 at o
  unfold supp
  cases a : (k i).get 1 <;> cases b : (r i).get 1 <;>
    rw [a,b] at o <;> first | rfl | contradiction

-- The existing immediate-release decision can inspect any retained
-- representative. This does not turn the rest account into a free list.
theorem after {s g t z} (c : BindingFlow.Source s g t)
    (p : Paid (flat s) g t z u) (x : BindingFlow.Produced) (xs : BindingRelease.ScopeCode) :
    let q := BindingFlow.produce c
    ∃ k r, u = plus k r ∧ supp k = q.ask true ∧
      DirectAfter.after g q (x :: xs) =
        if g[0]?.map Binder.mode == some linear && x.fresh && !supp k 0
        then PaidCode.After.freeTop else .keep := by
  intro q
  have a : Part u (q.ask true) := by
    unfold q BindingFlow.produce
    rw [← c.atId p.tree,(BindingFlow.result z).2.1]
    exact fromPaid p true
  obtain ⟨k,r,e,h⟩ := a
  exact ⟨k,r,e,h,by rw [h]; rfl⟩

end UseSplit
