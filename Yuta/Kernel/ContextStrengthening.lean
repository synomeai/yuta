import Yuta.Kernel.Minimality
import Yuta.Kernel.TypingSubstitution

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

/-- Traverse newest first. Only retained annotations enlarge the demand.
The index is Unit when the caller needs no original positions. -/
@[specialize] private def selectCtx {α ι : Type} (next : ι → ι)
    (empty : α) (keep : ι → Binder → α → α) (skip : α → α) : Ctx → Nat → ι → α
  | [], _, _ => empty
  | b :: g, m, i =>
    if m.testBit 0 then
      keep i b (selectCtx next empty keep skip g ((m >>> 1) ||| footprint b.ty) (next i))
    else skip (selectCtx next empty keep skip g (m >>> 1) (next i))

private def retain (b : Binder) (r : Ctx × Sub) : Ctx × Sub :=
  (onBinder r.2 b :: r.1, up r.2)

-- The image of a discarded index is unconstrained.
private def discard (r : Ctx × Sub) : Ctx × Sub :=
  (r.1, fun | 0 => .var 0 | i+1 => r.2 i)

def shrinkCtx (g : Ctx) (m : Nat) : Ctx × Sub :=
  selectCtx id ([], Expr.var) (fun _ => retain) discard g m ()

theorem shrinkCtx_cons (b : Binder) (g : Ctx) (m : Nat) :
    shrinkCtx (b::g) m = if m.testBit 0 then
      let r := shrinkCtx g ((m >>> 1) ||| footprint b.ty)
      (onBinder r.2 b :: r.1, up r.2)
    else
      let r := shrinkCtx g (m >>> 1)
      (r.1, fun | 0 => .var 0 | i+1 => r.2 i) := by
  unfold shrinkCtx
  rw [selectCtx]
  split <;> rfl

variable {d : Sig} {g : Ctx}

/-- Retained positions are renamed, even for a context with untyped binders. -/
theorem shrink_ren (g : Ctx) (m : Nat) :
    On (ImageAt VarAt (shrinkCtx g m).2 g (shrinkCtx g m).1) m := by
  induction g generalizing m with
  | nil => exact On.ofAll ContextMap.empty
  | cons b g ih =>
    rw [shrinkCtx_cons]
    split
    · exact (On.union.mp (ih ((m >>> 1) ||| footprint b.ty))).1.shift
        (ImageAt.bind VarAt.here VarAt.weaken b)
    · rename_i no
      intro i bit
      cases i with
      | zero => exact absurd bit no
      | succ i =>
        intro c e
        have j := ih (m >>> 1) i (by simpa [Nat.testBit_shiftRight,Nat.add_comm] using bit) c (by simpa using e)
        rw [← lift_add (i+1) 1,← runShift,runRun]
        simpa only [Function.comp_def,runVar] using j

theorem shrink_formed (sig : Tidy d) (w : Formed d g) (m : Nat) :
    Formed d (shrinkCtx g m).1 := by
  induction w generalizing m with
  | nil => exact .nil
  | @cons g l b _ ty ih =>
    rw [shrinkCtx_cons]
    split
    · have j := renameOn sig ty (On.union.mp (shrink_ren g ((m >>> 1) ||| footprint b.ty))).2
      rw [runUniv] at j
      exact .cons (ih _) j
    · exact ih _

theorem TypeOf.renameOn (ty : TypeOf d g a) (sig : Tidy d)
    (r : On (ImageAt VarAt s g h) (footprint a)) : TypeOf d h (run s a) := by
  obtain ⟨l,j⟩ := ty
  exact ⟨l,by simpa only [runUniv] using Yuta.Typing.renameOn sig j r⟩

/-- Keep both sides of a judgment, including dependencies used only in types. -/
theorem strengthen (sig : Tidy d) (w : Formed d g) {t a} (j : Types d g t a) (ty : TypeOf d g a) :
    let r := shrinkCtx g (footprint t ||| footprint a)
    Formed d r.1 ∧ Types d r.1 (run r.2 t) (run r.2 a) ∧ TypeOf d r.1 (run r.2 a) := by
  have r := On.union.mp (shrink_ren g (footprint t ||| footprint a))
  exact ⟨shrink_formed sig w _,renameOn sig j r.1,ty.renameOn sig r.2⟩

private def fromOffset : Ctx → Nat → Nat → List Nat :=
  selectCtx Nat.succ [] (fun n _ ids => n :: ids) id

private theorem fromOffset_cons (b : Binder) (g : Ctx) (m n : Nat) :
    fromOffset (b::g) m n = if m.testBit 0 then
      n :: fromOffset g ((m >>> 1) ||| footprint b.ty) (n+1)
    else fromOffset g (m >>> 1) (n+1) := by
  unfold fromOffset
  rw [selectCtx]
  split <;> rfl

private theorem offset_succ (g : Ctx) (m n : Nat) :
    fromOffset g m (n+1) = (fromOffset g m n).map Nat.succ := by
  induction g generalizing m n with
  | nil => rfl
  | cons b g ih => simp only [fromOffset_cons]; split <;> simp only [List.map_cons,ih]

/-- Original indices, in the order used by shrinkCtx. -/
def dependencies (g : Ctx) (m : Nat) := fromOffset g m 0

theorem dependencies_cons (b : Binder) (g : Ctx) (m : Nat) :
    dependencies (b :: g) m =
      if m.testBit 0 then
        0 :: (dependencies g ((m >>> 1) ||| footprint b.ty)).map Nat.succ
      else (dependencies g (m >>> 1)).map Nat.succ := by
  unfold dependencies
  rw [fromOffset_cons]
  split <;> rw [offset_succ]

/-- Cover the requested positions and the annotations of retained binders.
Only positions in this context are candidates. -/
def Covers (g : Ctx) (m : Nat) (p : Nat → Prop) : Prop :=
  (∀ i, i < g.length → m.testBit i = true → p i) ∧
  ∀ i b, g[i]? = some b → p i → ∀ k, i+1+k < g.length →
    (footprint b.ty).testBit k = true → p (i+1+k)

/-- The selected indices cover the roots and are forced in every cover.
Both claims follow the same tail demand, including the retained annotation. -/
theorem _root_.Yuta.Minimality.context (g : Ctx) (m : Nat) :
    Yuta.Minimality.Least (Yuta.Typing.Covers g m) id (fun i => i ∈ Yuta.Typing.dependencies g m) := by
  induction g generalizing m with
  | nil =>
    exact ⟨by simp [Covers],fun _ _ i h => by simp [id,dependencies,fromOffset,selectCtx] at h⟩
  | cons b g ih =>
    let n := if m.testBit 0 then (m >>> 1) ||| footprint b.ty else m >>> 1
    obtain ⟨cover,least⟩ := ih n
    have head : 0 ∈ dependencies (b::g) m ↔ m.testBit 0 = true := by
      rw [dependencies_cons]; split <;> rename_i h <;> simp [h]
    have tail (i : Nat) : i+1 ∈ dependencies (b::g) m ↔ i ∈ dependencies g n := by
      unfold n
      split <;> rename_i h <;> simp [dependencies_cons,h]
    constructor
    · constructor
      · intro i l e
        cases i with
        | zero => exact head.mpr e
        | succ i =>
          apply (tail i).mpr
          apply cover.1 i (by simpa using l)
          have w : (m >>> 1).testBit i = true := by simpa [Nat.testBit_shiftRight,Nat.add_comm] using e
          unfold n; split <;> simp [Nat.testBit_or,w]
      · intro i c f a k l e
        cases i with
        | zero =>
          obtain rfl : b = c := by simpa using f
          rw [show 0+1+k = k+1 by omega,tail]
          apply cover.1 k (by simp at l; omega)
          simp [n,head.mp a,Nat.testBit_or,e]
        | succ i =>
          rw [show i.succ+1+k = i+1+k+1 by omega,tail]
          exact cover.2 i c (by simpa using f) ((tail i).mp a) k (by simp at l; omega) e
    · intro p h i hi
      cases i with
      | zero => exact h.1 0 (by simp) (head.mp hi)
      | succ i =>
        refine least (fun j => p (j+1)) ⟨?_,?_⟩ i ((tail i).mp hi)
        · intro j l e
          have root : (m >>> 1).testBit j = true → p (j+1) :=
            fun bit => h.1 (j+1) (by simp [l]) (by simpa [Nat.testBit_shiftRight,Nat.add_comm] using bit)
          unfold n at e
          split at e
          · rename_i bit
            rw [Nat.testBit_or,Bool.or_eq_true] at e
            exact e.elim root fun w => by
              simpa [Nat.add_comm] using h.2 0 b rfl (h.1 0 (by simp) bit) j (by simp [Nat.add_comm,l]) w
          · exact root e
        · intro j c f a k l e
          rw [show j+1+k+1 = j+1+1+k by omega]
          exact h.2 (j+1) c (by simpa using f) a k (by simp; omega) e

/-- Membership is independent of any particular presentation of the roots. -/
theorem dependencies_iff (g : Ctx) (m i : Nat) :
    i ∈ dependencies g m ↔ ∀ p, Covers g m p → p i :=
  (Yuta.Minimality.context g m).iff_required i

theorem dependencies_mono {g : Ctx} {m n : Nat}
    (inc : ∀ i, i < g.length → m.testBit i = true → n.testBit i = true) :
    dependencies g m ⊆ dependencies g n := by
  have c := (Yuta.Minimality.context g n).1
  exact fun {i} hi => (Yuta.Minimality.context g m).2 _ ⟨fun j l b => c.1 j l (inc j l b), c.2⟩ i hi

/-- Closure commutes with union, including overlapping demands. Only bits
inside the context matter, so the masks may have different representations. -/
theorem dependencies_union (g : Ctx) (m n u : Nat)
    (join : ∀ i, i < g.length → (u.testBit i = true ↔ m.testBit i = true ∨ n.testBit i = true))
    (i : Nat) : i ∈ dependencies g u ↔ i ∈ dependencies g m ∨ i ∈ dependencies g n := by
  constructor
  · intro hi
    apply (dependencies_iff ..).mp hi (fun j => j ∈ dependencies g m ∨ j ∈ dependencies g n)
    have a := (Yuta.Minimality.context g m).1
    have b := (Yuta.Minimality.context g n).1
    exact ⟨fun j l e => ((join j l).mp e).imp (a.1 j l) (b.1 j l),
      fun j x f z k l e => z.imp (fun t => a.2 j x f t k l e) (fun t => b.2 j x f t k l e)⟩
  · exact Or.rec (fun h => dependencies_mono (fun j l e => (join j l).mpr (.inl e)) h)
      (fun h => dependencies_mono (fun j l e => (join j l).mpr (.inr e)) h)

theorem dependencies_length (g : Ctx) (m : Nat) :
    (dependencies g m).length = (shrinkCtx g m).1.length := by
  induction g generalizing m with
  | nil => rfl
  | cons b g ih => simp only [dependencies_cons,shrinkCtx_cons]; split <;> simp [ih]

/-- Retained positions are ordered and contain no repetitions. -/
theorem dependencies_sublist (g : Ctx) (m : Nat) :
    (dependencies g m).Sublist (List.range g.length) := by
  induction g generalizing m with
  | nil => exact .slnil
  | cons b g ih =>
    rw [dependencies_cons,List.length_cons,List.range_succ_eq_map]
    split
    · exact .cons_cons _ ((ih _).map Nat.succ)
    · exact .cons _ ((ih _).map Nat.succ)

/-- Cardinal minimality follows from inclusion. Out-of-scope bits are irrelevant. -/
theorem shrink_min (g : Ctx) (m : Nat) (keep : Nat → Bool)
    (cover : Covers g m (fun i => keep i = true)) :
    (shrinkCtx g m).1.length ≤ (List.range g.length).countP keep := by
  have sub := (dependencies_sublist g m).filter keep
  rw [List.filter_eq_self.mpr ((Yuta.Minimality.context g m).2 _ cover)] at sub
  rw [← dependencies_length,List.countP_eq_length_filter]
  exact sub.length_le

/-- Logical projections can be used separately. When both are requested,
the compiler uses a single traversal, with the same original offsets. -/
def projection (g : Ctx) (m : Nat) := (dependencies g m, shrinkCtx g m)

private def collectCtx : Ctx → Nat → Nat → List Nat × Ctx × Sub :=
  selectCtx Nat.succ ([], [], Expr.var)
    (fun i b r => (i :: r.1, retain b r.2)) (fun r => (r.1, discard r.2))

private theorem collectCtx_eq (g : Ctx) (m n : Nat) :
    collectCtx g m n = (fromOffset g m n, shrinkCtx g m) := by
  induction g generalizing m n with
  | nil => rfl
  | cons b g ih =>
    rw [fromOffset_cons,shrinkCtx_cons]
    unfold collectCtx at *
    rw [selectCtx]
    split <;> rw [ih] <;> rfl

private def projectOnce (g : Ctx) (m : Nat) := collectCtx g m 0

@[csimp] theorem projection_eq : projection = projectOnce := by
  funext g m
  exact (collectCtx_eq g m 0).symm

end Yuta.Typing
