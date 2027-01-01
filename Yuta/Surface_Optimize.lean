import Yuta.Kernel_Runs

/-! Certified local exchanges on the existing pure machine. A rule may improve
the depth bound. It must preserve every successful value, including closures.
No claim about the uniqueness of storage follows from this relation. -/
namespace Surface.Machine.Optimize
open Yuta.Term Yuta.Metatheory

-- Fusion can increase the required depth. Local simplifications use zero.
def Refines (a b : Code) (extra := 0) := ∀ n g, Keeps (evalAt n g a) (evalAt (n+extra) g b)

theorem Refines.refl (a) : Refines a a := fun _ _ => .refl

theorem Refines.trans {a b c} (h : Refines a b) (k : Refines b c) : Refines a c :=
  fun n g v e => k n g v (h n g v e)

/-- Candidate discovery can fail. Every hit must have a proof. -/
structure Rule where
  find : Code → Option Code
  sound : ∀ a b, find a = some b → Refines a b

def Rule.apply (r : Rule) (a : Code) : Code := (r.find a).getD a

theorem Rule.safe (r : Rule) (a) : Refines a (r.apply a) := by
  unfold Rule.apply
  cases e : r.find a with
  | none => exact .refl _
  | some b => exact r.sound a b e

def selectArg : Code → Option Code
  | .call (.fn (.slot 0)) x => some x
  | .call (.fn (.slot (i+1))) _ => some (.slot i)
  | .call (.fn .absent) _ => some .absent
  | _ => none

def argument : Rule where
  find := selectArg
  sound := by
    intro a b h
    unfold selectArg at h
    split at h <;> cases h
    all_goals
      intro n g v e
      match n with
      | 0 => contradiction
      | 1 => simp [evalAt,evalWith,bindOK] at e
      | n+2 =>
        simp only [evalAt,evalWith.eq_def strict (n+2),bindOK] at e
        obtain ⟨f,hf,x,hx,he⟩ := e
        simp [evalWith,pureOK] at hf
        subst f
        simp [enter,evalWith,pureOK] at he
        subst v
        first
        | exact (evalNext (n+1)).1 _ _ _ hx
        | simp [evalAt,evalWith,pureOK,lookupSlot]

def selectField : Code → Option Code
  | .split (.pair _ _ x _) (.slot 1) => some x
  | .split (.pair _ _ _ y) (.slot 0) => some y
  | _ => none

def projection : Rule where
  find := selectField
  sound := by
    intro a b h
    unfold selectField at h
    split at h <;> cases h
    all_goals
      intro n g v e
      match n with
      | 0 => contradiction
      | 1 => simp [evalAt,evalWith,bindOK] at e
      | n+2 =>
        simp only [evalAt,evalWith,bindOK,pureOK] at e
        obtain ⟨_,⟨x,hx,y,hy,rfl⟩,he⟩ := e
        simp [pureOK] at he
        subst v
        apply (evalNext (n+1)).1
        apply (evalNext n).1
        assumption

/-- The schedule is separate from the rules and their proofs. -/
def sweep (rs : List Rule) (a : Code) := rs.foldl (fun c r => r.apply c) a

theorem sweep_safe (rs : List Rule) (a) : Refines a (sweep rs a) := by
  induction rs generalizing a with
  | nil => exact .refl _
  | cons r rs ih => exact (r.safe a).trans (ih _)

/-- A returned closure exposes its code in Value equality. Open a lambda
only at an immediate call, where the closure cannot escape. -/
def descend (f : Code → Code) : Code → Code
  | .node k j xs => .node k j (xs.map f)
  | .pair l r x y => .pair l r (f x) (f y)
  | .split x b => .split (f x) (f b)
  | .call u x => .call (match u with | .fn b => .fn (f b) | _ => f u) (f x)
  | .elim rs bs x => .elim rs bs (f x)
  | a => a

theorem descend_safe {d : Nat} (f : Code → Code) (h : ∀ a, Refines a (f a) d) (a) :
    Refines a (descend f a) d := by
  intro n g
  cases n with
  | zero => exact fun _ e => absurd e nofun
  | succ n =>
    rw [Nat.succ_add]
    have more {n m : Nat} (le : n ≤ m) (g c) : Keeps (evalAt n g c) (evalAt m g c) :=
      keepsUpto (fun k => (evalNext k).1 g c) le
    have call : ∀ v x, Keeps (enter (evalAt n) v x) (enter (evalAt (n+d)) v x) := by
      intro v x
      cases v with
      | fn => exact more (Nat.le_add_right _ d) _ _
      | _ => exact .refl
    cases a with
    | slot | absent | fn => exact more (by omega) _ _
    | pair =>
      simp only [descend,evalAt,evalWith.eq_def strict (n+1),evalWith.eq_def strict (n+d+1)]
      exact (h _ n g).bind fun _ => (h _ n g).bind fun _ => .refl
    | split =>
      simp only [descend,evalAt,evalWith.eq_def strict (n+1),evalWith.eq_def strict (n+d+1)]
      refine (h _ n g).bind fun v => ?_
      cases v with
      | pair => exact h _ n _
      | _ => exact .refl
    | elim =>
      simp only [descend,evalAt,evalWith.eq_def strict (n+1),evalWith.eq_def strict (n+d+1)]
      exact (h _ n g).bind fun v =>
        keepsUpto (fun k => (evalNext k).2 g _ _ v) (Nat.le_add_right _ d)
    | node k j xs =>
      simp only [descend,evalAt,evalWith.eq_def strict (n+1),evalWith.eq_def strict (n+d+1),Code.layer,List.mapM_map]
      exact (Keeps.mapM (fun c => h c n g) xs).bind fun _ => .refl
    | call u x =>
      simp only [descend,evalAt,evalWith.eq_def strict (n+1),evalWith.eq_def strict (n+d+1)]
      cases u with
      | fn b =>
        cases n with
        | zero => exact fun _ e => absurd e nofun
        | succ m =>
          simp only [Nat.succ_add,evalWith.eq_def strict (m+1) g (.fn _),evalWith.eq_def strict (m+d+1) g (.fn _),
            Code.layer,Eval.binary,pure_bind,enter]
          have hx := h x (m+1) g
          have hb := h b (m+1)
          rw [Nat.succ_add] at hx hb
          exact hx.bind fun v => hb (v::g)
      | _ => exact (h _ n g).bind fun v => (h x n g).bind fun w => call v w

def optimize (rs : List Rule) : Nat → Code → Code
  | 0, a => a
  | n+1, a => sweep rs (descend (optimize rs n) a)

theorem safe (rs : List Rule) (depth : Nat) (a : Code) :
    Refines a (optimize rs depth a) := by
  induction depth generalizing a with
  | zero => exact .refl _
  | succ n ih => exact (descend_safe _ ih a).trans (sweep_safe rs _)

def rules := [argument, projection]

/-- Prepare once outside the loop. Keep the original environment intact. -/
def prepare (rs : List Rule) (depth : Nat) : Value → Value
  | .fn g b => .fn g (optimize rs depth b)
  | v => v

theorem prepare_safe (rs depth f x n) :
    Keeps (enter (evalAt n) f x) (enter (evalAt n) (prepare rs depth f) x) := by
  cases f with
  | fn => exact safe rs depth _ n _
  | _ => exact .refl

/-- Even if optimization makes a previously too-deep call succeed, its
answer agrees with any successful run of the original at a larger bound. -/
theorem prepare_agrees (rs depth f x n m) :
    Agree (enter (evalAt n) f x) (enter (evalAt m) (prepare rs depth f) x) :=
  fun v w a b => enterAgree (prepare rs depth f) x n m v w (prepare_safe rs depth f x n v a) b
end Surface.Machine.Optimize
