import YutaRun.Realization

namespace YutaRun.Residual
open YutaCore YutaUsage YutaRun.Readiness YutaRun.Derive

-- A public runtime signature can fix its skeleton before linking.
-- An unresolved position retains a type expression in its original scope.
inductive Layout : Nat → Type where
  | off : Layout n
  | pending (a : Term n) : Layout n
  | fn (arg : Layout n) (out : Layout (n+1)) : Layout n
  | pair (fst : Layout n) (snd : Layout (n+1)) : Layout n

variable {n m k : Nat}

def build : {n : Nat} → Term n → Layout n
  | _, .pi _ b a z => .fn (if b.live then build a else .off) (build z)
  | _, .sigma b c a z =>
    .pair (if b.live then build a else .off) (if c.live then build z else .off)
  | _, t => .pending t

def bind : {n m : Nat} → Sub n m → Layout n → Layout m
  | _, _, _, .off => .off
  | _, _, σ, .pending t => .pending (sub σ t)
  | _, _, σ, .fn a b => .fn (bind σ a) (bind (under σ) b)
  | _, _, σ, .pair a b => .pair (bind σ a) (bind (under σ) b)

def resolve (fuel : Nat) : {n : Nat} → Layout n → Result Ty
  | _, .off => .ok .off
  | _, .pending a => project fuel a
  | _, .fn a b => do return .fn (← resolve fuel a) (← resolve fuel b)
  | _, .pair a b => do return .pair (← resolve fuel a) (← resolve fuel b)

theorem identity (a : Layout n) : bind Term.var a = a := by
  induction a <;> simp [bind,under_var, *]

theorem compose (σ : Sub n m) (τ : Sub m k) (a : Layout n) :
    bind τ (bind σ a) = bind (sub τ ∘ σ) a := by
  induction a generalizing m k <;> simp [bind,sub_sub,under_comp, *]

private theorem normPi (fuel : Nat) (u : Calls) (b : Mode) (a : Term n) (z : Term (n+1)) :
    YutaCheck.norm fuel (.pi u b a z) = (do
      let ⟨_,p,h⟩ ← YutaCheck.norm fuel a
      let ⟨_,q,j⟩ ← YutaCheck.norm fuel z
      return ⟨_,.pi p q,h,j⟩) := by cases fuel <;> rfl

private theorem normSigma (fuel : Nat) (b c : Mode) (a : Term n) (z : Term (n+1)) :
    YutaCheck.norm fuel (.sigma b c a z) = (do
      let ⟨_,p,h⟩ ← YutaCheck.norm fuel a
      let ⟨_,q,j⟩ ← YutaCheck.norm fuel z
      return ⟨_,.sigma p q,h,j⟩) := by cases fuel <;> rfl

-- Only full normalization success is required. This covers erased
-- positions too, though resolving the skeleton may skip them entirely.
theorem exactShape (fuel : Nat) (σ : Sub n m) (a : Term n)
    {v : YutaCheck.NF (sub σ a)} (ok : YutaCheck.norm fuel (sub σ a) = .ok v) :
    resolve fuel (bind σ (build a)) = shape v.val := by
  induction a generalizing m with
  | pi u b a z l r =>
    change YutaCheck.norm fuel (.pi u b (sub σ a) (sub (under σ) z)) = .ok v at ok
    rw [normPi] at ok
    cases ha : YutaCheck.norm fuel (sub σ a) <;>
      cases hz : YutaCheck.norm fuel (sub (under σ) z) <;>
      simp [ha,hz,Bind.bind,Except.bind,pure,Except.pure] at ok
    have hv := congrArg Subtype.val (Except.ok.inj ok)
    rw [← hv]
    cases e : b.live <;> simp [build,e,bind,resolve,shape,l σ ha,r (under σ) hz,pure,Except.pure]
  | sigma b c a z l r =>
    change YutaCheck.norm fuel (.sigma b c (sub σ a) (sub (under σ) z)) = .ok v at ok
    rw [normSigma] at ok
    cases ha : YutaCheck.norm fuel (sub σ a) <;>
      cases hz : YutaCheck.norm fuel (sub (under σ) z) <;>
      simp [ha,hz,Bind.bind,Except.bind,pure,Except.pure] at ok
    have hv := congrArg Subtype.val (Except.ok.inj ok)
    rw [← hv]
    cases e : b.live <;> cases w : c.live <;>
      simp [build,e,w,bind,resolve,shape,l σ ha,r (under σ) hz,pure,Except.pure]
  | _ => simp [build,bind,resolve,project,ok,Except.mapError,Bind.bind,Except.bind]

theorem commutes (fuel : Nat) (σ : Sub n m) (a : Term n)
    {v : YutaCheck.NF (sub σ a)} (ok : YutaCheck.norm fuel (sub σ a) = .ok v) :
    resolve fuel (bind σ (build a)) = project fuel (sub σ a) := by
  rw [exactShape fuel σ a ok]
  simp [project,ok,Except.mapError,Bind.bind,Except.bind]

theorem conversion {a b : Term n} (eq : YutaCore.Join a b) (σ : Sub n m)
    {l r : Nat} {x : YutaCheck.NF (sub σ a)} {y : YutaCheck.NF (sub σ b)}
    (hx : YutaCheck.norm l (sub σ a) = .ok x)
    (hy : YutaCheck.norm r (sub σ b) = .ok y) :
    resolve l (bind σ (build a)) = resolve r (bind σ (build b)) := by
  rw [commutes l σ a hx,commutes r σ b hy]
  exact canonical (eq.replace σ) hx hy

-- A projected result is stable under every further reduction of a
-- suitable reduct. Erased subterms need not have normal forms.
def Stable (a : Term n) (t : Ty) :=
  ∃ v, Path a v ∧ ∀ w, Path v w → shape w = .ok t

theorem Stable.unique {a b : Term n} {t u : Ty} (eq : YutaCore.Join a b)
    (ha : Stable a t) (hb : Stable b u) : t = u := by
  obtain ⟨_,p,h⟩ := ha
  obtain ⟨_,q,j⟩ := hb
  obtain ⟨w,l,r⟩ := (p.join.flip.trans eq).trans q.join
  exact Except.ok.inj ((h w l).symm.trans (j w r))

theorem stableProject (fuel : Nat) {a : Term n} {t : Ty}
    (h : project fuel a = .ok t) : Stable a t := by
  cases e : YutaCheck.norm fuel a with
  | error => simp [project,e,Except.mapError,Bind.bind,Except.bind] at h
  | ok x =>
    simp [project,e,Except.mapError,Bind.bind,Except.bind] at h
    refine ⟨_,x.property.1,fun w hw => ?_⟩
    rwa [← YutaCheck.rigid hw x.property.2]

private theorem field (a : Term n) (b : Mode) (x : Result Ty)
    (ih : ∀ {t}, x = .ok t → Stable a t)
    {v : Ty} (h : (if b.live then x else .ok .off) = .ok v) :
    ∃ z, Path a z ∧ ∀ w, Path z w →
      (if b.live then shape w else .ok .off) = .ok v := by
  split at h
  · rename_i on
    obtain ⟨z,p,r⟩ := ih h
    exact ⟨z,p,fun w hw => by rw [ite_eq_left on]; exact r w hw⟩
  · rename_i off
    exact ⟨a,.refl,fun _ _ => by rw [ite_eq_right off]; exact h⟩

theorem stable (fuel : Nat) (σ : Sub n m) (a : Term n) {t : Ty}
    (ok : resolve fuel (bind σ (build a)) = .ok t) : Stable (sub σ a) t := by
  induction a generalizing m t with
  | pi u b a z l r =>
    have e : (do
        let x ← (if b.live then resolve fuel (bind σ (build a)) else .ok .off)
        let y ← resolve fuel (bind (under σ) (build z))
        return Ty.fn x y) = (.ok t : Result Ty) := by
      cases h : b.live <;> simpa [build,h,bind,resolve] using ok
    cases hx : (if b.live then resolve fuel (bind σ (build a)) else .ok .off) <;>
      cases hy : resolve fuel (bind (under σ) (build z)) <;>
      rw [hx,hy] at e <;> simp [Bind.bind,Except.bind,pure,Except.pure] at e
    subst t
    obtain ⟨x,hx',vx⟩ := field _ b _ (fun h => l σ h) hx
    obtain ⟨y,hy',vy⟩ := r (under σ) hy
    refine ⟨_,.pi hx' hy',fun w hw => ?_⟩
    obtain ⟨_,_,rfl,p,q⟩ := piHead hw
    specialize vx _ p
    specialize vy _ q
    cases i : b.live <;>
      simp_all only [shape, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq]
  | sigma b c a z l r =>
    have e : (do
        let x ← (if b.live then resolve fuel (bind σ (build a)) else .ok .off)
        let y ← (if c.live then resolve fuel (bind (under σ) (build z)) else .ok .off)
        return Ty.pair x y) = (.ok t : Result Ty) := by
      cases h : b.live <;> cases j : c.live <;> simpa [build,h,j,bind,resolve] using ok
    cases hx : (if b.live then resolve fuel (bind σ (build a)) else .ok .off) <;>
      cases hy : (if c.live then resolve fuel (bind (under σ) (build z)) else .ok .off) <;>
      rw [hx,hy] at e <;> simp [Bind.bind,Except.bind,pure,Except.pure] at e
    subst t
    obtain ⟨x,hx',vx⟩ := field _ b _ (fun h => l σ h) hx
    obtain ⟨y,hy',vy⟩ := field _ c _ (fun h => r (under σ) h) hy
    refine ⟨_,.sigma hx' hy',fun w hw => ?_⟩
    obtain ⟨_,_,rfl,p,q⟩ := sigmaHead hw
    specialize vx _ p
    specialize vy _ q
    cases i : b.live <;> cases j : c.live <;>
      simp_all only [shape, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq]
  | _ => exact stableProject fuel ok

-- Equal after specialization is enough. Neither full normalization
-- nor identical budgets, source syntax or substitutions are required.
theorem coherent {a : Term n} {b : Term k} {σ : Sub n m} {τ : Sub k m}
    {l r : Nat} {x y : Ty} (eq : YutaCore.Join (sub σ a) (sub τ b))
    (hx : resolve l (bind σ (build a)) = .ok x)
    (hy : resolve r (bind τ (build b)) = .ok y) : x = y :=
  Stable.unique eq (stable l σ a hx) (stable r τ b hy)

-- Discharge the formal parameter of a public type family. In particular
-- instantiate the output of an erased Pi BEFORE collapsing it to data.
def applyArg (a : Layout (n+1)) (x : Term n) := bind (single x) a

theorem instantiate (σ : Sub n m) (a : Layout (n+1)) (x : Term n) :
    bind σ (applyArg a x) = applyArg (bind (under σ) a) (sub σ x) := by
  unfold applyArg
  rw [compose,compose]
  apply congrArg (fun f => bind f a)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (inst_wk (σ i) (sub σ x)).symm

open ModuleBoundary Realization

-- Each use carries successful resolution evidence. An unresolved view
-- cannot turn into an empty set of obligations.
structure Request (body : Term (n+1)) (arg : Term n) where
  fuel : Nat
  ty : Ty
  ok : resolve fuel (applyArg (build body) arg) = .ok ty

def request (fuel : Nat) (body : Term (n+1)) (arg : Term n) :
    Result (Request body arg) :=
  match e : resolve fuel (applyArg (build body) arg) with
  | .ok t => .ok ⟨fuel,t,e⟩
  | .error issue => .error issue

variable {I : Interface} {α : Type}

def demand (i : Fin I.n) {body : Term (n+1)} {args : α → Term n}
    (requests : (a : α) → Request body (args a)) : Contract I :=
  allAt (fun a j t => j = i ∧ t = .fn .off (requests a).ty)

theorem demand_congr (i : Fin I.n) {a b : Term (n+1)} {xs ys : α → Term n}
    (first : (z : α) → Request a (xs z)) (second : (z : α) → Request b (ys z))
    (eq : ∀ z, YutaCore.Join (inst a (xs z)) (inst b (ys z))) :
    demand (I := I) i first = demand (I := I) i second := by
  have same : (fun z => (first z).ty) = (fun z => (second z).ty) := by
    funext z
    exact coherent (σ := single (xs z)) (τ := single (ys z)) (a := a) (b := b)
      (eq z) (first z).ok (second z).ok
  exact congrArg (fun F : α → Ty => allAt (I := I)
    (fun a j t => j = i ∧ t = .fn .off (F a))) same

end YutaRun.Residual
