import K10.Zero.Transport
import K10.Zero.Opaque

namespace Yuta.K10.Z.F19
open K1 Mixed UseTree Transport

-- A common move is needed on every observation class. Classical existence
-- does not give a computable solver. Unreachable observations need a default.
theorem uniform {W O A : Type} (obs : W → O) (good : W → A → Prop) :
    (∃ f : O → A, ∀ w, good w (f (obs w))) ↔
    ∀ o, ∃ a, ∀ w, obs w = o → good w a := by
  constructor
  · rintro ⟨f,h⟩ o
    exact ⟨f o, fun w e => e ▸ h w⟩
  · intro h
    exact ⟨fun o => Classical.choose (h o),
      fun w => Classical.choose_spec (h (obs w)) w rfl⟩

-- No implementable observation-based strategy can use the missing bit.
theorem hidden {W O A : Type} (obs : W → O) (good : W → A → Prop)
    (u v : W) (equal : obs u = obs v)
    (conflict : ∀ a, good u a → good v a → False) :
    ¬ ∃ f : O → A, ∀ w, good w (f (obs w)) := by
  rintro ⟨f,h⟩
  exact conflict _ (h u) (equal.symm ▸ h v : good v (f (obs u)))

-- When can a joint solution be projected into two independent holes?
theorem independent {X Y : Type} (S : X → Y → Prop) :
    (∀ x y, (∃ v, S x v) → (∃ u, S u y) → S x y) ↔
    (∀ x y u v, S x v → S u y → S x y) := by
  constructor
  · exact fun h x y u v l r => h x y ⟨v,l⟩ ⟨u,r⟩
  · rintro h x y ⟨v,l⟩ ⟨u,r⟩
    exact h x y u v l r

-- Fixed intermediate resource interface H makes independent replacement safe
-- for the demand matrix obligation. This does not assert full term preservation.
theorem link {n m p : Nat} {G : Z.Env n} {H : Z.Env m} {J : Z.Env p}
    {M : Mat D m n} {N : Mat D p m}
    (l : verify G H M = true) (r : verify H J N = true) :
    verify G J (mul N M) = true :=
  verify_exact.mpr ((verify_exact.mp l).comp (verify_exact.mp r))

-- The result type is an additional obligation even for code-identical imports.
theorem exchange {f x y : Term 0} {a b k A B q r}
    (head : (norm <$> inferWith norm .nil f) = some (.pi k .index A B))
    (left : check (.app f x) = some (a,q))
    (right : check (.app f y) = some (b,r)) (expected : Term 0)
    (fits : norm a = norm expected) (same : norm b = norm a) :
    norm b = norm expected ∧ executable (.app f x) = executable (.app f y) :=
  ⟨same.trans fits, Opaque.replaceCode head left right⟩
end Yuta.K10.Z.F19
