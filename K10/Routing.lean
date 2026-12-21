import K10
namespace Yuta.K10.Routing

-- Output position j selects one input slot. Partial lookup rejects bad indices.
def route (xs : List α) : List Nat → Option (List α)
  | [] => some []
  | i::is => do return (← xs[i]?) :: (← route xs is)

theorem lookup {xs ys : List α} {p : List Nat} (h : route xs p = some ys) (i : Nat) :
    ys[i]? = p[i]?.bind (fun k => xs[k]?) := by
  induction p generalizing ys i with
  | nil => simp [route] at h; subst ys; simp
  | cons j js ih =>
    simp only [route,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨a,e,b,r,rfl⟩ := h
    cases i with
    | zero => simpa using e.symm
    | succ k => simpa using ih r k

theorem compose {xs ys : List α} {p : List Nat} (h : route xs p = some ys) (c : List Nat) :
    route ys c = (route p c).bind (route xs) := by
  induction c with
  | nil => rfl
  | cons i is ih =>
    rw [route,lookup h,ih,route]
    cases p[i]? <;> cases route p is <;> simp [route]

-- Sufficient for all inputs, even when distinct slots contain equal values.
theorem delivers {p c goal : List Nat} (e : route p c = some goal)
    {xs ys : List α} (h : route xs p = some ys) :
    route ys c = route xs goal := by rw [compose h,e]; rfl

def free (p : List Nat) := (List.range p.length).all fun i => p[i]? != some i
theorem moved {p : List Nat} (ok : free p = true) (i : Nat) (hi : i < p.length) :
    p[i]? ≠ some i := by
  exact of_decide_eq_true (by simpa using List.all_eq_true.mp ok i (List.mem_range.mpr hi))

theorem identityRoute (xs : List α) : route xs (List.range xs.length) = some xs := by
  suffices ∀ (ys : List α) (j : Nat), xs.drop j = ys →
      route xs (List.range' j ys.length) = some ys by
    rw [List.range_eq_range']
    exact this xs 0 (by simp)
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons a ys ih =>
    intro j h
    have e := congrArg List.head? h
    have t := congrArg List.tail h
    simp at e t
    simp [List.range',route,e,ih (j+1) t]

theorem required {p c goal inv : List Nat} (h : route p c = some goal)
    (leftInv : route c inv = some (List.range p.length)) :
    route goal inv = some p := by
  rw [compose h,leftInv]
  exact identityRoute p


-- This condition is both necessary and sufficient within the fixed arity.
theorem uniqueProvider {p c inv goal : List Nat}
    (right : route p c = some goal) (left : route c inv = some (List.range p.length))
    (alt : List Nat) (size : alt.length = p.length) :
    route alt c = some goal ↔ alt = p := by
  constructor
  · intro eq
    have h := required eq (inv := inv) (by rw [size]; exact left)
    rw [required right left] at h
    exact (Option.some.inj h).symm
  · rintro rfl; exact right
end Yuta.K10.Routing
