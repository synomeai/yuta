import Init

namespace Yuta

/-- Heterogeneous lists in positional correspondence. -/
inductive Paired {α : Type u} {β : Type v} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Paired R [] []
  | cons {a b as bs} (head : R a b) (rest : Paired R as bs) : Paired R (a::as) (b::bs)

variable {α : Type u} {β : Type v} {R : α → β → Prop} {xs : List α} {ys : List β}

theorem Paired.size (h : Paired R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

-- Each left-hand slot selects a related value at the same index.
theorem Paired.atIndex {a} {i : Nat}
    (pairs : Paired R xs ys) (slot : xs[i]? = some a) :
    ∃ b, ys[i]? = some b ∧ R a b := by
  induction pairs generalizing i with
  | nil => cases i <;> cases slot
  | cons head _ ih =>
    cases i with
    | zero => cases slot; exact ⟨_,rfl,head⟩
    | succ i => exact ih slot

theorem Paired.mapRight {γ : Type} {S : α → γ → Prop}
    (pairs : Paired R xs ys) (f : β → γ) (map : ∀ {a b}, R a b → S a (f b)) :
    Paired S xs (ys.map f) := by
  induction pairs with
  | nil => exact .nil
  | cons h _ ih => exact .cons (map h) ih

/-- Lift a pointwise implication through a change of the left labels. -/
theorem Paired.ofMapLeft {γ : Type} {S : γ → β → Prop} {f : α → γ}
    (pairs : Paired S (xs.map f) ys) (step : ∀ {a b}, S (f a) b → R a b) : Paired R xs ys := by
  induction xs generalizing ys with
  | nil => cases pairs; exact .nil
  | cons a xs ih =>
    cases pairs with
    | cons head tail => exact .cons (step head) (ih tail)

theorem Paired.nil_iff : Paired R [] ys ↔ ys = [] :=
  ⟨by rintro h; cases h; rfl,by rintro rfl; exact .nil⟩

theorem Paired.cons_nil {x} : ¬ Paired R (x :: xs) [] := fun h => nomatch h

theorem Paired.cons_iff {x y} : Paired R (x :: xs) (y :: ys) ↔ R x y ∧ Paired R xs ys :=
  ⟨by rintro h; cases h; constructor <;> assumption,fun h => .cons h.1 h.2⟩

/-- The length condition rules out truncation at either end of the zip. -/
theorem Paired.iff_zip :
    Paired R xs ys ↔ xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, R p.1 p.2 := by
  induction xs generalizing ys with
  | nil =>
    cases ys
    · exact ⟨fun _ => ⟨rfl,fun p h => by cases h⟩,fun _ => .nil⟩
    · exact ⟨(fun h => nomatch h),fun h => by cases h.1⟩
  | cons x xs ih =>
    cases ys
    · exact ⟨(fun h => nomatch h),fun h => by cases h.1⟩
    · rw [Paired.cons_iff,List.length_cons,List.length_cons,Nat.succ.injEq,List.zip_cons_cons,
        List.forall_mem_cons,ih,and_left_comm]

section
variable {E : α → β → Prop} {us : List α} {vs : List β}

theorem Paired.mono {F : α → β → Prop} (h : Paired E xs ys) (w : ∀ {x y}, E x y → F x y) : Paired F xs ys := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons (w a) ih

/-- The motive sees the unprocessed inputs, the two reversed prefixes
and the remaining computations. It can quantify over the current heap.
Only the continuation chooses which pairs of results must be related. -/
theorem Paired.mapM {M N : Type → Type} [Monad M] [Monad N] {γ δ : Type}
    {f : α → M γ} {g : β → N δ} (pairs : Paired R xs ys)
    (P : List α → List β → List γ → List δ → M (List γ) → N (List δ) → Prop)
    (done : ∀ vs ps, P [] [] vs ps (pure vs.reverse) (pure ps.reverse))
    (step : ∀ {x y xs ys vs ps} {l : γ → M (List γ)} {r : δ → N (List δ)},
      R x y → (∀ v p, P xs ys (v::vs) (p::ps) (l v) (r p)) →
      P (x::xs) (y::ys) vs ps (f x >>= l) (g y >>= r)) :
    P xs ys [] [] (xs.mapM f) (ys.mapM g) := by
  suffices ∀ vs ps, P xs ys vs ps (List.mapM.loop f xs vs) (List.mapM.loop g ys ps) from this [] []
  induction pairs with
  | nil => exact done
  | cons h _ ih =>
    intro vs ps
    rw [List.mapM.loop,List.mapM.loop]
    exact step h fun _ _ => ih _ _

/-- Equal results are the special case where the two prefixes coincide. -/
theorem Paired.mapM_same {M N : Type → Type} [Monad M] [Monad N] {γ : Type}
    {f : α → M γ} {g : β → N γ} {L : M (List γ) → N (List γ) → Prop}
    (pairs : Paired R xs ys)
    (done : ∀ vs, L (pure vs) (pure vs))
    (step : ∀ {x y} {l : γ → M (List γ)} {r : γ → N (List γ)},
      R x y → (∀ a, L (l a) (r a)) → L (f x >>= l) (g y >>= r)) :
    L (xs.mapM f) (ys.mapM g) := by
  refine pairs.mapM (f := f) (g := g) (fun _ _ vs ps a b => vs = ps → L a b) ?_ ?_ rfl
  · rintro vs _ rfl
    exact done _
  · rintro x y xs ys vs _ l r h ih rfl
    exact step h fun v => ih v v rfl

/-- A successful traversal pairs every input with its result, in order. -/
theorem Paired.mapM_iff {ε : Type v} {f : α → Except ε β} :
    xs.mapM f = .ok ys ↔ Paired (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil => simp [Paired.nil_iff, pure, Except.pure, eq_comm]
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases hx : f x <;> cases ht : xs.mapM f <;> cases ys <;>
      simp [Paired.cons_iff, Paired.cons_nil, ← ih, hx, ht, bind, Except.bind, pure, Except.pure]

theorem mapMore {ε : Type v} {f g : α → Except ε β}
    (step : ∀ {x y}, f x = .ok y → g x = .ok y) (h : xs.mapM f = .ok ys) :
    xs.mapM g = .ok ys :=
  Paired.mapM_iff.mpr ((Paired.mapM_iff.mp h).mono step)

theorem Paired.append (h : Paired E xs ys) (k : Paired E us vs) : Paired E (xs ++ us) (ys ++ vs) := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih
theorem Paired.reverse (h : Paired E xs ys) : Paired E xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => rw [List.reverse_cons,List.reverse_cons]; exact ih.append (.cons a .nil)
theorem Paired.take (h : Paired E xs ys) (n) : Paired E (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp only [List.take_nil]; exact .nil
  | cons a _ ih => cases n with | zero => exact .nil | succ n => exact .cons a (ih n)
theorem Paired.drop (h : Paired E xs ys) (n) : Paired E (xs.drop n) (ys.drop n) := by
  induction h generalizing n with
  | nil => simp only [List.drop_nil]; exact .nil
  | cons a h ih => cases n with | zero => exact .cons a h | succ n => exact ih n
theorem Paired.get (h : Paired E xs ys) {i : Nat} {x : α} {y : β}
    (e : xs[i]? = some x) (f : ys[i]? = some y) : E x y := by
  obtain ⟨_,g,p⟩ := h.atIndex e
  cases Option.some.inj (g.symm.trans f)
  exact p

end

section
variable {α : Type u} {E : α → α → Prop} {xs ys : List α}

theorem Paired.mapBoth {β : Type} {F : β → β → Prop} (h : Paired E xs ys) (f : α → β)
    (step : ∀ {x y}, E x y → F (f x) (f y)) : Paired F (xs.map f) (ys.map f) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (step a) ih

theorem Paired.map_iff {β : Type} {F : β → β → Prop} {f : α → β} :
    Paired F (xs.map f) (ys.map f) ↔ Paired (fun a b => F (f a) (f b)) xs ys := by
  refine ⟨?_, fun h => h.mapBoth f (fun a => a)⟩
  induction xs generalizing ys with
  | nil => cases ys <;> intro h <;> cases h; exact .nil
  | cons _ _ ih =>
    cases ys with
    | nil => intro h; cases h
    | cons => intro h; cases h with | cons a b => exact .cons a (ih b)

theorem Paired.refl (r : ∀ x, E x x) : ∀ xs, Paired E xs xs
  | [] => .nil
  | _::xs => .cons (r _) (Paired.refl r xs)

theorem Paired.same [Std.Refl E] (xs : List α) : Paired E xs xs := Paired.refl Std.Refl.refl xs

theorem Paired.symm (r : ∀ {x y}, E x y → E y x) (h : Paired E xs ys) : Paired E ys xs := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons (r a) ih
theorem Paired.trans {zs} (r : ∀ {x y z}, E x y → E y z → E x z) (h : Paired E xs ys) (k : Paired E ys zs) : Paired E xs zs := by
  induction h generalizing zs with
  | nil => exact k
  | cons a _ ih => cases k with | cons b k => exact .cons (r a b) (ih k)
/-- A list is changed in one place after the other. -/
theorem Paired.along (r : ∀ x, E x x) (t : ∀ {x y z}, E x y → E y z → E x z) (h : Paired E xs ys) (F : List α → α)
    (w : ∀ us {x y} vs, E x y → E (F (us ++ x::vs)) (F (us ++ y::vs))) : E (F xs) (F ys) := by
  suffices ∀ l, E (F (l ++ xs)) (F (l ++ ys)) by simpa using this []
  induction h with
  | nil => exact fun _ => r _
  | @cons x y xs ys a _ ih => exact fun l => t (w l xs a) (by simpa using ih (l ++ [y]))
end

end Yuta
