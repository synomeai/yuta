import K94.Move

namespace Yuta.K94
open K92

-- Weakening and opening private representations do not have to preserve
-- hidden branch layouts. Only eliminators actually present matter here.
def Stable (e f : Env) : T → Prop :=
  T.rec (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop)
    (fun _ => True) (fun _ => True)
    (fun _ _ _ _ a b => a ∧ b) (fun _ _ _ _ a b => a ∧ b)
    (fun _ _ a b => a ∧ b) (fun _ _ _ _ a b => a ∧ b)
    (fun _ _ _ a b c => a ∧ b ∧ c) (fun _ _ _ a b c => a ∧ b ∧ c)
    (fun _ _ _ a b => a ∧ b) (fun _ _ _ _ a b => a ∧ b)
    (fun i k _ _ _ x y z => idx e i = idx f i ∧
      (∀ j, arity e i k j = arity f i k j) ∧ x ∧ y ∧ z)
    True (fun _ _ a b => a ∧ b)

variable {e f : Env}

theorem stableWalk (s : Action) (t : T) (d : Nat) (h : Stable e f t) :
    walk e s d t = walk f s d t := by
  induction t using T.rec (motive_2 := fun ts => ∀ (a : Nat → Nat),
      Stable e f (.fam 0 ts []) →
      (ts.mapIdx fun i x => walk e s (a i) x) =
      (ts.mapIdx fun i x => walk f s (a i) x)) generalizing d with
  | u | v => simp only [walk]
  | pi _ _ _ _ a b | lam _ _ _ _ a b | app _ _ a b | sigma _ _ _ _ a b =>
    rw [walk,walk,a _ h.1,b _ h.2]
  | pack _ _ _ a b c | split _ _ _ a b c =>
    rw [walk,walk,a _ h.1,b _ h.2.1,c _ h.2.2]
  | nil => rfl
  | cons x xs a b g u =>
    have z := b (fun i => g (i+1)) ⟨u.1.2,trivial⟩
    simp only [List.mapIdx_cons,a _ u.1.1]
    exact congrArg (List.cons _) z
  | elim i k _ _ _ a b c =>
    have g : idx e i = idx f i := h.1
    have j : ∀ j, arity e i k j = arity f i k j := h.2.1
    simp only [idx,arity] at g j
    simp only [walk,attachedI,a _ h.2.2.1,b _ h.2.2.2.1,c _ ⟨h.2.2.2.2,trivial⟩]
    simp only [g,j]
  | fam _ _ _ a b | mk _ _ _ _ a b =>
    have g := a (fun _ => d) ⟨h.1,trivial⟩
    have j := b (fun _ => d) ⟨h.2,trivial⟩
    have same {α : Type} (l : List α) (w : α → T) : l.mapIdx (fun _ => w) = l.map w := by
      induction l <;> simp_all
    simp only [same] at g j
    simp only [walk,List.attach_map_val,g,j]

theorem stablePlug (xs : List T) (t : T) (h : Stable e f t)
    (args : ∀ x ∈ xs, Stable e f x) : plug e xs t = plug f xs t := by
  unfold plug substT
  rw [stableWalk _ _ _ h]
  congr 1
  funext d i
  unfold liftT
  apply stableWalk
  dsimp only
  cases a : xs.reverse[i]? with
  | none => trivial
  | some x => exact args x (List.mem_reverse.mp (List.mem_of_getElem? a))

end Yuta.K94

namespace Yuta.K94
open K92 K93

theorem extendLayout {m : Map} {e : Env} (extra : Env)
    (h : ∀ i j, resolve m i = .ok j → i = j ∧ i < e.length) :
    Layout m e (e ++ extra) := by
  constructor
  · intro i j r
    obtain ⟨rfl,lt⟩ := h i j r
    simp [idx,List.getElem?_append_left lt]
  · intro i j r k b
    obtain ⟨rfl,lt⟩ := h i j r
    simp [arity,List.getElem?_append_left lt]

end Yuta.K94
