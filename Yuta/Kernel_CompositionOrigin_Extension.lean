import Yuta.Kernel_CompositionOrigin_Substitution
import Yuta.Kernel_TypingSubstitution

/-! Context extension via projections. The raw equations are independent
of typing. The last section uses the kernel's existing transport theorem. -/
namespace CompositionOrigin.Substitution
open Yuta.Term Yuta.Metatheory

def forget : Sub := Expr.var ∘ Nat.succ

theorem variableAt (i : Nat) (s : Sub) : build (.var i) s = s i := rfl

theorem asBuild (r : Nat → Nat) (t : Expr) :
    rename r t = build t (Expr.var ∘ r) := (renameRun ..).trans (correct ..).symm

theorem renameId (t : Expr) : rename id t = t := (asBuild ..).trans (identity t)

theorem renameComp (r s : Nat → Nat) (t : Expr) :
    rename s (rename r t) = rename (s ∘ r) t := by
  simp only [asBuild,fusion]
  rfl

theorem project (s : Sub) : route forget s = s ∘ Nat.succ := rfl

/-- Context extension is uniquely specified by the new component
and the projection back to the old context. -/
theorem pairIff (s r : Sub) (x : Expr) :
    s = pair x r ↔ s 0 = x ∧ route forget s = r := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨p,q⟩
    funext i; cases i with
    | zero => exact p
    | succ i => exact congrFun q i

theorem extensionIff (s r : Sub) :
    r = extend s ↔ r 0 = .var 0 ∧ route forget r = route s forget := by
  have h : weaken ∘ s = route s forget := funext fun i => asBuild _ _
  unfold extend under
  rw [h,pairIff]

theorem commuteWeak (s : Sub) (t : Expr) :
    build (weaken t) (extend s) = weaken (build t s) := by
  have h (a : Expr) : weaken a = build a forget := asBuild _ _
  rw [h,h,fusion,fusion,((extensionIff s _).mp rfl).2]

theorem extendId : extend Expr.var = Expr.var := by
  symm
  exact (extensionIff ..).mpr ⟨rfl,funext fun i => identity _ |>.symm⟩

theorem extendComp (r s : Sub) :
    extend (route r s) = route (extend r) (extend s) := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact (commuteWeak s (r i)).symm

theorem cancelWeak (t x : Expr) (s : Sub) :
    build (weaken t) (pair x s) = build t s := by
  rw [show weaken t = build t forget from asBuild ..,fusion]
  rfl

theorem underRename (r : Nat → Nat) :
    extend (Expr.var ∘ r) = Expr.var ∘ under 0 Nat.succ r := by
  funext i; cases i <;> rfl

/-- Neither projection equation in isolation suffices. -/
theorem missingHead :
    let s : Sub := fun _ => .univ 0
    route forget (pair (.univ 0) (route s forget)) = route s forget ∧
    pair (.univ 0) (route s forget) ≠ extend s := by
  refine ⟨rfl,fun e => ?_⟩
  have h := congrFun e 0
  cases h

theorem missingTail :
    let s : Sub := Expr.var
    let r := pair (.var 0) s
    r 0 = .var 0 ∧ build (.var 1) r = .var 0 ∧ build (.var 1) (extend s) = .var 1 := by
  dsimp only; rw [extendId]; exact ⟨rfl,rfl,rfl⟩

/-- The unchanged environment preserves identity and composition
but can substitute away the very variable just bound. -/
theorem identityFails :
    let E : Sub → Sub := id
    E Expr.var = Expr.var ∧ (∀ r s, E (route r s) = route (E r) (E s)) ∧
    ∃ s, build (.var 0) (E s) ≠ build (.var 0) (extend s) := by
  exact ⟨rfl,fun _ _ => rfl,fun _ => .univ 0,by intro h; cases h⟩

/-- A weakened term ignores the new entry for every environment.
The identity environment alone recovers its syntax in the reverse direction. -/
theorem uniqueWeak (t u : Expr) :
    u = weaken t ↔ ∀ x s, build u (pair x s) = build t s := by
  constructor
  · rintro rfl; exact cancelWeak t
  · intro h
    have eta : pair (.var 0) forget = Expr.var := by funext i; cases i <;> rfl
    have p := h (.var 0) forget
    rw [eta,identity] at p
    exact p.trans (asBuild Nat.succ t).symm

theorem uniqueExtension (s r : Sub) :
    r = extend s ↔ r 0 = .var 0 ∧
      ∀ t, build (weaken t) r = weaken (build t s) := by
  constructor
  · rintro rfl; exact ⟨rfl,commuteWeak s⟩
  · rintro ⟨fresh,commutes⟩
    apply (extensionIff ..).mpr
    exact ⟨fresh,funext fun i => (commutes (.var i)).trans (asBuild Nat.succ (s i))⟩

/-- Projection through any number of binders is the iterated shift. -/
theorem weakenMany (n : Nat) (t : Expr) :
    rename (fun i => i+n) t = lift n t := by
  rw [renameRun]; exact congrFun (runShift n) _

theorem pairComp (x : Expr) (r s : Sub) :
    route (pair x r) s = pair (build x s) (route r s) := by
  funext i; cases i <;> rfl

section Typed
open Yuta.Typing
variable {d : Sig} {g h : Ctx} {s : Sub} {t a : Expr}

/-- A dependent environment over a longer source is exactly its tail
together with an image at the reindexed type. -/
theorem typedPair (b : Binder) (s : Sub) :
    Yuta.Typing.Maps d s (b :: g) h ↔
    Yuta.Typing.Maps d (route forget s) g h ∧
      Types d h (s 0) (build b.ty (route forget s)) := by
  rw [correct]
  exact ContextMap.cons_iff

theorem typedBuild (ok : Tidy d) (j : Types d g t a) (m : Yuta.Typing.Maps d s g h) :
    Types d h (build t s) (build a s) := by
  rw [correct,correct]; exact Yuta.Typing.substitution ok j m

theorem typedRename (ok : Tidy d) (r : Nat → Nat) (j : Types d g t a)
    (m : Ren (Expr.var ∘ r) g h) :
    Types d h (rename r t) (rename r a) := by
  rw [asBuild,asBuild]
  exact typedBuild ok j (Ren.images (fun e => .var e) m)

theorem typedWeak (ok : Tidy d) (j : Types d g t a) (b : Binder) :
    Types d (b :: g) (weaken t) (weaken a) :=
  typedRename ok Nat.succ j (Ren.shift _ _)

theorem typedRoute {k : Ctx} {r : Sub} (ok : Tidy d)
    (m : Yuta.Typing.Maps d s g h) (n : Yuta.Typing.Maps d r h k) :
    Yuta.Typing.Maps d (route s r) g k := by
  have eq : route s r = run r ∘ s := funext fun j => correct _ _
  rw [eq]
  exact Yuta.Typing.Maps.comp ok m n

/-- Derived using the two projections, typed composition and a fresh
variable. No call to mapsNext or ContextMap.bind in this derivation. -/
theorem typedExtension (ok : Tidy d) (m : Yuta.Typing.Maps d s g h) (b : Binder) :
    Yuta.Typing.Maps d (extend s) (b :: g) (⟨b.mode,build b.ty s⟩ :: h) := by
  rw [typedPair,((extensionIff s _).mp rfl).2,← fusion]
  constructor
  · exact typedRoute ok m (Ren.images (fun e => .var e) (Ren.shift _ _))
  · rw [show build (build b.ty s) forget = lift 1 (build b.ty s) by
          rw [← weakenLift]; exact (asBuild ..).symm]
    exact .var (b := ⟨b.mode,build b.ty s⟩) rfl

end Typed
end CompositionOrigin.Substitution
