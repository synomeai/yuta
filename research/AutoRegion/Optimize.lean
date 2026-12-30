import Yuta.Surface.Runs

/-! Certified local exchanges on the existing pure machine. A rule may improve
the depth bound. It must preserve every successful value, including closures.
No claim about the uniqueness of storage follows from this relation. -/
namespace Surface.Machine.Optimize
open UK2 UK3

def Refines (a b : Code) := ∀ n g, Keeps (evalAt n g a) (evalAt n g b)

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
      | 1 => simp [evalAt,bindOK] at e
      | n+2 =>
        simp only [evalAt.eq_def (n+2),bindOK] at e
        obtain ⟨f,hf,x,hx,he⟩ := e
        simp [evalAt,pureOK] at hf
        subst f
        simp [enter,evalAt,pureOK] at he
        subst v
        first
        | exact (evalNext (n+1)).1 _ _ _ hx
        | simp [evalAt,pureOK]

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
      | 1 => simp [evalAt,bindOK] at e
      | n+2 =>
        simp only [evalAt,bindOK,pureOK] at e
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

theorem descend_safe (f : Code → Code) (h : ∀ a, Refines a (f a)) (a) :
    Refines a (descend f a) := by
  intro n g
  cases n with
  | zero => exact fun _ e => absurd e nofun
  | succ n =>
    cases a with
    | slot | absent | fn => exact .refl
    | pair =>
      simp only [descend,evalAt.eq_def (n+1)]
      exact (h _ n g).bind fun _ => (h _ n g).bind fun _ => .refl
    | split =>
      simp only [descend,evalAt.eq_def (n+1)]
      refine (h _ n g).bind fun v => ?_
      cases v with
      | pair => exact h _ n _
      | _ => exact .refl
    | elim =>
      simp only [descend,evalAt.eq_def (n+1)]
      exact (h _ n g).bind fun _ => .refl
    | node k j xs =>
      simp only [descend,evalAt.eq_def (n+1),List.mapM_map]
      exact (Keeps.mapM (fun c => h c n g) xs).bind fun _ => .refl
    | call u x =>
      simp only [descend,evalAt.eq_def (n+1)]
      cases u with
      | fn b =>
        cases n with
        | zero => exact fun _ e => absurd e nofun
        | succ m =>
          simp only [evalAt.eq_def (m+1),pure_bind,enter]
          exact (h x (m+1) g).bind fun _ => h b (m+1) _
      | _ => exact (h _ n g).bind fun _ => (h x n g).bind fun _ => .refl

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
    Agree (enter (evalAt n) f x) (enter (evalAt m) (prepare rs depth f) x) := by
  intro v w a b
  have c := prepare_safe rs depth f x n v a
  cases e : prepare rs depth f with
  | fn g body =>
    rw [e] at c b
    have up := fun k => (evalNext k).1 (x::g) body
    exact Except.ok.inj ((keepsUpto up (Nat.le_max_left n m) v c).symm.trans
      (keepsUpto up (Nat.le_max_right n m) w b))
  | _ => rw [e] at c b; exact Except.ok.inj (c.symm.trans b)
end Surface.Machine.Optimize
