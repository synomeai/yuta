import YutaLink.Link

namespace Incremental
open YutaLink YutaCore YutaUsage

structure Request where
  fuel : Nat
  body : Term 0
  goal : Term 0
  deriving DecidableEq

def full (r : Request) := YutaCheck.certify r.fuel .nil r.body r.goal

structure Entry where
  req : Request
  result : YutaCheck.Result {p // Accepted .nil req.body req.goal p}
  valid : result = full req

def warm (r : Request) : Entry := ⟨r,full r,rfl⟩

def fetch (r : Request) : List Entry → Entry
  | [] => warm r
  | e::es => if e.req = r then e else fetch r es

theorem found (r : Request) (es : List Entry) : (fetch r es).req = r := by
  induction es with
  | nil => rfl
  | cons e es ih => by_cases h : e.req = r <;> simp [fetch,h,ih]

def useEntry (r : Request) (e : Entry) (h : e.req = r) :
    YutaCheck.Result {p // Accepted .nil r.body r.goal p} :=
  h ▸ e.result

theorem useExact (r : Request) (e : Entry) (h : e.req = r) :
    useEntry r e h = full r := by
  subst r
  exact e.valid

def cached (es : List Entry) (fuel : Nat) (t a : Term 0) :=
  useEntry ⟨fuel,t,a⟩ _ (found ⟨fuel,t,a⟩ es)

theorem exactCheck (es : List Entry) :
    cached es = fun k t a => YutaCheck.certify k .nil t a := by
  funext k t a
  exact useExact _ _ (found ⟨k,t,a⟩ es)

-- Keep registry selection and the entire audit on the current input.
def incremental (es : List Entry) (fuel : Nat) (client : Client n) (registry : Registry n)
    (choice : Choice n) (resources : Allocation) :
    Result (Product client registry choice resources) := do
  let chosen ← select registry choice
  let ds : Table n := fun i => (chosen i).val
  let a ← audit client.contract ds resources
  let ps ← collect fun i =>
    (cached es fuel (images ds i)
      (sub (images ds) (lookup client.contract i))).mapError Problem.checker
  return ⟨ds,fun i => (ps i).val,fun i => (chosen i).property,a.down,fun i => (ps i).property⟩

theorem exactLink (es : List Entry) (fuel : Nat) (x : Client n) (env : Registry n)
    (c : Choice n) (a : Allocation) :
    incremental es fuel x env c a = link fuel x env c a := by
  unfold incremental
  rw [exactCheck]
  rfl

theorem sound {x : Client n} {env : Registry n} {c : Choice n} {a : Allocation}
    (p : Product x env c a) : Accepted .nil p.entry p.expected p.plan := p.sound

def request (fuel : Nat) (g : Ctx n) (ds : Table n) (i : Fin n) : Request :=
  ⟨fuel,images ds i,sub (images ds) (lookup g i)⟩

def populate (fuel : Nat) (g : Ctx n) (ds : Table n) :=
  (List.finRange n).map fun i => warm (request fuel g ds i)

end Incremental

namespace Incremental
open YutaCore YutaUsage YutaLink

theorem liftAgree {σ τ : Sub n m} (p : Fin (n+1) → Bool)
    (h : ∀ i, p i.succ = true → σ i = τ i) :
    ∀ i, p i = true → under σ i = under τ i := by
  intro i
  cases i using Fin.cases with
  | zero => intro; rfl
  | succ j => exact fun e => congrArg wk (h j e)

theorem footprint (t : Term n) (σ τ : Sub n m)
    (h : ∀ i, mentions t i = true → σ i = τ i) : sub σ t = sub τ t := by
  induction t generalizing m with
  | univ => rfl
  | var j => exact h j (by simp [mentions])
  | pi _ _ a b ia ib | lam _ _ a b ia ib | sigma _ _ a b ia ib =>
    have l := ia σ τ (fun i e => h i (by simp [mentions,e]))
    have r := ib (under σ) (under τ) (liftAgree _ (fun i e => h i (by simp [mentions,e])))
    simp [sub,l,r]
  | app f a i j =>
    have l := i σ τ (fun k e => h k (by simp [mentions,e]))
    have r := j σ τ (fun k e => h k (by simp [mentions,e]))
    simp [sub,l,r]
  | pack s a b i j k =>
    have l := i σ τ (fun u e => h u (by simp [mentions,e]))
    have r := j σ τ (fun u e => h u (by simp [mentions,e]))
    have z := k σ τ (fun u e => h u (by simp [mentions,e]))
    simp [sub,l,r,z]
  | split a b c i j k =>
    have l := i σ τ (fun u e => h u (by simp [mentions,e]))
    have r := j (under σ) (under τ) (liftAgree _ (fun u e => h u (by simp [mentions,e])))
    have z := k (under (under σ)) (under (under τ))
      (liftAgree _ (liftAgree _ (fun u e => h u (by simp [mentions,e]))))
    simp [sub,l,r,z]

theorem sameRequest (fuel : Nat) (g : Ctx n) (old new : Table n) (i : Fin n)
    {a b : Allocation} (x : Audited g old a) (y : Audited g new b)
    (body : (old i).source = (new i).source)
    (dep : ∀ j, (mentions (old i).source j || mentions (lookup g i) j) = true →
        images old j = images new j) :
    request fuel g old i = request fuel g new i := by
  have one : images old i = images new i := by
    rw [← x.rebuilt i,← y.rebuilt i,← body]
    exact footprint _ _ _ (fun j e => dep j (by simp [e]))
  have two := footprint (lookup g i) (images old) (images new)
    (fun j e => dep j (by simp [e]))
  unfold request
  rw [one,two]
end Incremental
