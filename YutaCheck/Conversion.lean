import YutaCore.UsageLaws

/-! Depth in this module counts nested contractions, not syntax nodes.
An exhausted allowance never establishes a negative judgment. -/
namespace YutaCheck
open YutaCore YutaUsage

inductive Fault where
  | universe | function | pair | mismatch | sharing | binder | capture | budget
  deriving DecidableEq, Repr

inductive Issue where
  | unknown
  | rejected (cause : Fault)
  deriving DecidableEq, Repr

abbrev Result := Except Issue

def lambdaHead : Term n → Bool
  | .lam .. => true
  | _ => false

def packedHead : Term n → Bool
  | .pack .. => true
  | _ => false

def Normal : {n : Nat} → Term n → Prop
  | _, .univ _ | _, .var _ => True
  | _, .pi _ _ a b | _, .lam _ _ a b | _, .sigma _ _ a b => Normal a ∧ Normal b
  | _, .app f x => Normal f ∧ Normal x ∧ lambdaHead f = false
  | _, .pack s x y => Normal s ∧ Normal x ∧ Normal y
  | _, .split r m t => Normal r ∧ Normal m ∧ Normal t ∧ packedHead r = false

theorem rigid {t u : Term n} (p : Path t u) (h : Normal t) : t = u := by
  induction p with
  | refl => rfl
  | trans _ _ l r => exact (l h).trans (r (l h ▸ h))
  | beta | openPair => simp [Normal,lambdaHead,packedHead] at h
  | pi _ _ a b | lam _ _ a b | sigma _ _ a b =>
    unfold Normal at h
    rw [a h.1,b h.2]
  | app _ _ f x =>
    unfold Normal at h
    rw [f h.1,x h.2.1]
  | pack _ _ _ s x y =>
    unfold Normal at h
    rw [s h.1,x h.2.1,y h.2.2]
  | split _ _ _ r m t =>
    unfold Normal at h
    rw [r h.1,m h.2.1,t h.2.2.1]

abbrev NF (t : Term n) := {u : Term n // Path t u ∧ Normal u}

def pass (again : ∀ {n}, (t : Term n) → Result (NF t)) :
    {n : Nat} → (t : Term n) → Result (NF t)
  | _, .univ _ => .ok ⟨_,.refl,trivial⟩
  | _, .var _ => .ok ⟨_,.refl,trivial⟩
  | _, .pi _ _ a t => do
    let ⟨_,p,h⟩ ← pass again a
    let ⟨_,q,j⟩ ← pass again t
    return ⟨_,.pi p q,h,j⟩
  | _, .lam _ _ a t => do
    let ⟨_,p,h⟩ ← pass again a
    let ⟨_,q,j⟩ ← pass again t
    return ⟨_,.lam p q,h,j⟩
  | _, .sigma _ _ a t => do
    let ⟨_,p,h⟩ ← pass again a
    let ⟨_,q,j⟩ ← pass again t
    return ⟨_,.sigma p q,h,j⟩
  | _, .pack s x y => do
    let ⟨_,p,h⟩ ← pass again s
    let ⟨_,q,j⟩ ← pass again x
    let ⟨_,r,l⟩ ← pass again y
    return ⟨_,.pack p q r,h,j,l⟩
  | _, .app f x => do
    let ⟨F,p,h⟩ ← pass again f
    let ⟨X,q,j⟩ ← pass again x
    if e : lambdaHead F = false then
      return ⟨_,.app p q,h,j,e⟩
    else
      match eq : F with
      | .lam _ _ _ t =>
        let ⟨Z,r,l⟩ ← again (inst t X)
        return ⟨Z,.trans (.app (eq ▸ p) q) (.trans .beta r),l⟩
      | _ => throw .unknown
  | _, .split r m t => do
    let ⟨R,p,h⟩ ← pass again r
    let ⟨_,q,j⟩ ← pass again m
    let ⟨T,s,k⟩ ← pass again t
    if e : packedHead R = false then
      return ⟨_,.split p q s,h,j,k,e⟩
    else
      match eq : R with
      | .pack _ x y =>
        let ⟨Z,v,l⟩ ← again (unpack T x y)
        return ⟨Z,.trans (.split (eq ▸ p) q s) (.trans .openPair v),l⟩
      | _ => throw .unknown

def norm : Nat → {n : Nat} → (t : Term n) → Result (NF t)
  | 0 => pass (fun _ => .error .unknown)
  | k+1 => pass (norm k)

theorem distinct {a b x y : Term n} (p : Path a x) (q : Path b y)
    (h : Normal x) (j : Normal y) (ne : x ≠ y) : ¬ Join a b := by
  intro w
  obtain ⟨_,u,v⟩ := (p.join.flip.trans w).trans q.join
  exact ne ((rigid u h).trans (rigid v j).symm)

def compareTypes (fuel : Nat) (a b : Term n) : Result (Decidable (Join a b)) := do
  if e : a = b then return .isTrue (e ▸ Path.refl : Path a b).join
  let ⟨x,p,h⟩ ← norm fuel a
  let ⟨y,q,j⟩ ← norm fuel b
  if e : x = y then return .isTrue ⟨y,e ▸ p,q⟩
  else return .isFalse (distinct p q h j e)

def convert (fuel : Nat) (a b : Term n) : Result (PLift (Join a b)) := do
  match ← compareTypes fuel a b with
  | .isTrue h => return ⟨h⟩
  | .isFalse _ => throw (.rejected .mismatch)

end YutaCheck
