import YutaRun.Ready

namespace YutaRun.Derive
open YutaCore YutaUsage ModuleBoundary Readiness

inductive Issue where
  | normalization (why : YutaCheck.Issue)
  | universe | unsupported | erasedRead | notFunction | notPair | mismatch
  | projection (slot : Nat)
  deriving DecidableEq, Repr

abbrev Result := Except Issue
deriving instance DecidableEq, Repr for Ty

-- A neutral type supports opaque transport. It gives no right to call
-- or destructure the value. Only a visible Pi or Sigma grants that.
def shape : {n : Nat} → Term n → Result Ty
  | _, .var _ | _, .app .. | _, .split .. => pure .data
  | _, .univ _ => throw .universe
  | _, .pi _ b a z => do
    let arg ← if b.live then shape a else pure .off
    return .fn arg (← shape z)
  | _, .sigma b c a z => do
    let x ← if b.live then shape a else pure .off
    let y ← if c.live then shape z else pure .off
    return .pair x y
  | _, _ => throw .unsupported

def project (fuel : Nat) (a : Term n) : Result Ty := do
  let u ← (YutaCheck.norm fuel a).mapError Issue.normalization
  shape u.val

theorem canonical {a b : Term n} (eq : YutaCore.Join a b)
    {m k : Nat} {x : YutaCheck.NF a} {y : YutaCheck.NF b}
    (l : YutaCheck.norm m a = .ok x) (r : YutaCheck.norm k b = .ok y) :
    project m a = project k b := by
  have h : x.val = y.val := by
    apply Classical.byContradiction; intro ne
    exact YutaCheck.distinct x.property.1 y.property.1 x.property.2 y.property.2 ne eq
  simp [project,l,r,Except.mapError,bind,Except.bind,h]

def collect {F : Fin n → Type} (f : (i : Fin n) → Result (F i)) :
    Result ((i : Fin n) → F i) :=
  match n with
  | 0 => .ok fun i => Fin.elim0 i
  | _+1 => do
    let x ← f 0
    let xs ← collect fun i => f i.succ
    return Fin.cases x xs

def profile (fuel : Nat) (I : Interface) (σ : Sub I.n m) : Result (Profile I) := do
  let ts ← collect (F := fun i => {t : Ty // t.on = (modes I.ctx i).live}) fun i => do
    if on : (modes I.ctx i).live = true then
      let t ← project fuel (sub σ (lookup I.ctx i))
      if good : t.on = true then return ⟨t,good.trans on.symm⟩
      throw .unsupported
    else return ⟨.off,(Bool.eq_false_iff.mpr on).symm⟩
  return ⟨fun i => if h : i < I.n then (ts ⟨i,h⟩).val else .off,
    fun i => by simp [(ts i).property],fun i h => by simp [Nat.not_lt.mpr h]⟩

abbrev Inferred (s : Scope) (c : Code) := {a : Ty // Checks s c a}

-- Traverse emitted code, consulting the original binder annotation only
-- at lambdas. Never try to infer a lambda's domain from untyped VM code.
def infer (fuel : Nat) : {n : Nat} → (s : Scope) → Term n → (c : Code) →
    Result (Inferred s c)
  | _, s, _, .slot i => do
    if on : (s i).on = true then return ⟨s i,.var on⟩
    throw .erasedRead
  | _, _, _, .absent => pure ⟨.off,.absent⟩
  | _, s, .lam _ _ a z, .lam b c => do
    let arg ← if b then project fuel a else pure .off
    let t ← infer fuel (cons arg s) z c
    if e : arg.on = b then
      return ⟨.fn arg t.val,by rw [← e]; exact .lam t.property⟩
    throw .mismatch
  -- Keep the VM binder and its off slot. Specialize the annotations under it
  -- using the erased argument while it is still present in the source.
  | _, s, .app (.lam _ _ _ z) x, .app (.lam false body) .absent => do
    let t ← infer fuel (cons .off s) (wk (inst z x)) body
    return ⟨t.val,.app (a := .off) (.lam t.property) .absent⟩
  | _, s, .app f x, .app op u => do
    let ⟨.fn a b,h⟩ ← infer fuel s f op | throw .notFunction
    let ⟨t,r⟩ ← infer fuel s x u
    if e : t = a then return ⟨b,.app h (e ▸ r)⟩
    throw .mismatch
  | _, s, .pack _ x y, .pair a b => do
    let l ← infer fuel s x a
    let r ← infer fuel s y b
    return ⟨.pair l.val r.val,.pair l.property r.property⟩
  | _, s, .split x _ y, .split a b => do
    let ⟨.pair l r,h⟩ ← infer fuel s x a | throw .notPair
    let t ← infer fuel (cons r (cons l s)) y b
    return ⟨t.val,.split h t.property⟩
  | _, _, _, _ => throw .unsupported

variable {I J : Interface}

def check (fuel : Nat) (s : Scope) (t : Term n) (c : Code) (expected : Ty) :
    Result (PLift (Checks s c expected)) := do
  let ⟨a,h⟩ ← infer fuel s t c
  if eq : a = expected then return ⟨eq ▸ h⟩
  throw .mismatch

def verify (fuel : Nat) (f : Component I J) (s : Profile I) (u : Profile J) :
    Result (PLift (Projects f s u)) := do
  let ps ← collect (F := fun i => PLift ((modes J.ctx i).live = true →
      ∃ c, emit (f.plan i) = some c ∧ Checks s.ty c (u.ty i.val))) fun i => do
    if on : (modes J.ctx i).live = true then
      match eq : emit (f.plan i) with
      | none => throw (.projection i.val)
      | some c =>
        let p ← check fuel s.ty (f.term i) c (u.ty i.val)
        return ⟨fun _ => ⟨c,eq,p.down⟩⟩
    else return ⟨fun e => False.elim (on e)⟩
  return ⟨fun i => (ps i).down⟩

structure Certificate (f : Component I J) where
  source : Profile I
  target : Profile J
  checked : Projects f source target

def derive (fuel : Nat) (f : Component I J) : Result (Certificate f) := do
  let s ← profile fuel I Term.var
  let u ← profile fuel J f.term
  let e ← verify fuel f s u
  return ⟨s,u,e.down⟩

theorem Certificate.ready {f : Component I J} (c : Certificate f)
    (env : Realizes c.source g) :
    ∃ d, Realizes c.target d ∧ ∀ {t A : Term J.n} {p},
      Accepted J.ctx t A p → Binding.Ready d g p f.plan :=
  derived c.checked env

-- At a public boundary a consumer may ask for less information. This
-- forgets structure without changing the VM value or the logical type.
def View (a b : Ty) := ∀ v, Models a v → Models b v

def forget : (a b : Ty) → Result (PLift (View a b))
  | .off, .off => pure ⟨fun _ h => h⟩
  | a, .data => do
    if h : a.on = true then return ⟨fun _ m => m.mode.trans h⟩
    throw .mismatch
  | .pair a b, .pair x y => do
    let l ← forget a x
    let r ← forget b y
    return ⟨by
      intro v m
      rw [Models] at m
      obtain ⟨u,w,rfl,hu,hw⟩ := m
      exact ⟨_,_,rfl,l.down u hu,r.down w hw⟩⟩
  | .fn a b, .fn x y => do
    if h : a = x then
      let r ← forget b y
      return ⟨by
        intro v m
        subst x
        rw [Models] at m
        obtain ⟨c,d,rfl,call⟩ := m
        refine ⟨_,_,rfl,fun u hu => ?_⟩
        obtain ⟨w,hw,mw⟩ := call u hu
        exact ⟨w,hw,r.down w mw⟩⟩
    else throw .mismatch
  | _, _ => throw .mismatch

def exportView (fuel : Nat) (s : Scope) (t : Term n) (c : Code) (publicTy : Ty) :
    Result (PLift (∀ g, FitsEnv s g → ∃ v, Meaning.Runs g c v ∧ Models publicTy v)) := do
  let ⟨a,h⟩ ← infer fuel s t c
  let view ← forget a publicTy
  return ⟨fun _ env => by
    obtain ⟨v,r,m⟩ := fundamental h env
    exact ⟨v,r,view.down v m⟩⟩

end YutaRun.Derive
