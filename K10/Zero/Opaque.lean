import K10.Zero.Projection

/- A single closed import slot. The consumer sees only its type and role.
   A family-only export never entitles the importer to a witness or code. -/
namespace Yuta.K10.Z.Opaque
open K7 (Plan)

def grant : Phase → Mode
  | .formation => .index
  | .value => .pass .reuse

-- This boundary models reusable imports only. The provider's certification
-- must be checked separately from the consumer's type-correct application.
def certify (phase : Phase) (signature body : Term 0) : Bool := Id.run do
  let some (.univ _) := norm <$> inferWith norm .nil signature | return false
  let some actual := inferWith norm .nil body | return false
  unless contracts signature && contracts body && norm actual == norm signature do return false
  match phase with
  | .formation => return family (norm signature)
  | .value => return shareable (norm signature) && (check body).isSome

def accept (phase : Phase) (signature : Term 0) (client : Term 1) : Bool :=
  (check (.lam .once (grant phase) signature client)).isSome

theorem appPlan {f x : Term 0} {a k A B q}
    (head : (norm <$> inferWith norm .nil f) = some (.pi k .index A B))
    (ok : check (.app f x) = some (a,q)) : ∃ u, scan .nil f = some (u,q) := by
  obtain ⟨_,_,u,h⟩ := checked ok
  simp only [scan,head,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,e,h⟩ := h
  cases e
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨v,p⟩,hv,⟨z,r⟩,_,h⟩ := h
  cases h
  exact ⟨v,hv⟩

-- The result types can depend on the chosen provider. No conversion between
-- those types is implied by equality of the programs that are emitted.
theorem replaceCode {f x y : Term 0} {a b k A B q r}
    (head : (norm <$> inferWith norm .nil f) = some (.pi k .index A B))
    (left : check (.app f x) = some (a,q))
    (right : check (.app f y) = some (b,r)) :
    executable (.app f x) = executable (.app f y) := by
  obtain ⟨_,l⟩ := appPlan head left
  obtain ⟨_,s⟩ := appPlan head right
  rw [l] at s
  cases s
  simp [executable,left,right]

theorem replaceRun {f x y : Term 0} {a b k A B q r}
    (head : (norm <$> inferWith norm .nil f) = some (.pi k .index A B))
    (left : check (.app f x) = some (a,q))
    (right : check (.app f y) = some (b,r)) (fuel : Nat) (env : List K7.Value) :
    (executable (.app f x)).bind (K7.run fuel env) =
    (executable (.app f y)).bind (K7.run fuel env) := by
  rw [replaceCode head left right]
end Yuta.K10.Z.Opaque
