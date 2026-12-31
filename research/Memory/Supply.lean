import research.Memory.Resource
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Fits Q rank)
abbrev ReadsAt := Nat → Bool

def Points (b : Book) (v : Value) (t : Expr) :=
  Says b.terms v t ∧ ∀ i, v = .ptr i → i < b.objs.length

def retire (x : Slot) : Slot := if x.mode.runtime == .once then ⟨.index,tomb x.val⟩ else x

def burn (f : ReadsAt) : Rho → Rho
  | [] => []
  | x::r => (if f 0 then x.map retire else x)::burn (fun i => f (i+1)) r

def selectEnv (f : ReadsAt) : Rho → Rho
  | [] => []
  | x::r => (if f 0 then x else none)::selectEnv (fun i => f (i+1)) r

/-- The type promises copyability for logical repetition, even if this slot moves once. -/
def Shareable (share : Nat → Prop) (m : YutaUsage.Grant) (v : Value) :=
  m.logical = .many → ∀ i, v = .ptr i → share i

theorem Shareable.allows {share m v} (a : Shareable share m v) : Allows share m v :=
  fun e => a (e.symm ▸ rfl)

structure Stock (s : Yuta.Typing.Sig) (b : Book) (g : Ctx) (σ : Sub) (r : Rho)
    (u : Uses) (f : ReadsAt) : Prop where
  size : r.length = g.length
  read : ∀ i, f i = true → ∃ x a, r[i]? = some (some x) ∧ g[i]? = some a ∧
    x.mode = a.mode ∧ x.mode.live = true ∧ Points b x.val (σ i) ∧
    Shareable (shareAt s b.ty) x.mode x.val ∧ (x.mode.runtime = .once → (u i).get 1 = 1)

variable {s : Yuta.Typing.Sig} {b c : Book} {g : Ctx} {σ : Sub} {r : Rho}
  {f l : ReadsAt} {u v : Uses} {x : Slot} {val : Value} {t : Expr} {i : Nat}

theorem Points.says (q : Points b val t) {names ty} (eq : Agrees b names ty) : Says names val t := by
  obtain ⟨a,d⟩ := q
  cases a with
  | @address i => rw [← (eq i (d i rfl)).1]; exact .address
  | univ => exact .univ
  | pi => exact .pi
  | sigma => exact .sigma
  | fam => exact .fam

theorem Points.ext (q : Points b val t) (e : Ext b c) : Points c val t :=
  ⟨q.says e.2,fun i z => Nat.lt_of_lt_of_le (q.2 i z) e.1.length_le⟩

theorem Points.allow {names ty m} (q : Points b val t) (eq : Agrees b names ty)
    (a : Shareable (shareAt s b.ty) m val) : Shareable (shareAt s ty) m val := by
  intro z i get
  unfold shareAt
  rw [(eq _ (q.2 i get)).2]
  exact a z i get

theorem Stock.ext (q : Stock s b g σ r u f) (e : Ext b c) : Stock s c g σ r u f := by
  refine ⟨q.size,?_⟩
  intro i hit
  obtain ⟨x,a,get,atA,m,h,p,z,w⟩ := q.read i hit
  exact ⟨x,a,get,atA,m,h,p.ext e,p.allow e.2 z,w⟩

@[simp] theorem burn_len (f : ReadsAt) (r : Rho) : (burn f r).length = r.length := by
  induction r generalizing f <;> simp [burn, *]
@[simp] theorem select_len (f : ReadsAt) (r : Rho) : (selectEnv f r).length = r.length := by
  induction r generalizing f <;> simp [selectEnv, *]

theorem burn_at (f : ReadsAt) (r : Rho) (i : Nat) :
    (burn f r)[i]? = if f i then (r[i]?).map (Option.map retire) else r[i]? := by
  induction r generalizing f i with
  | nil => simp [burn]
  | cons a r ih => cases i with
    | zero => cases h : f 0 <;> simp [burn,h]
    | succ i => exact ih _ i

theorem select_at (f : ReadsAt) (r : Rho) (i : Nat) :
    (selectEnv f r)[i]?.join = if f i then r[i]?.join else none := by
  induction r generalizing f i with
  | nil => simp [selectEnv]
  | cons a r ih => cases i <;> simp [selectEnv,ih]

theorem selected {z : Slot} (e : (selectEnv f r)[i]? = some (some z)) :
    f i = true ∧ r[i]? = some (some z) := by
  have eq := select_at f r i
  rw [e] at eq
  cases h : f i <;> cases w : r[i]? <;> simp [h,w] at eq ⊢
  exact eq.symm

theorem Stock.capture (q : Stock s b g σ r u f) :
    Gather f r (selectEnv f r) (burn f r) := by
  suffices ∀ r f, (∀ i, f i = true → ∃ x : Slot, r[i]? = some (some x) ∧ x.mode.live = true) →
      Gather f r (selectEnv f r) (burn f r) by
    apply this
    intro i hit
    obtain ⟨x,_,m,_,_,l,_⟩ := q.read i hit
    exact ⟨x,m,l⟩
  intro rho
  induction rho with
  | nil => exact fun _ _ => .nil
  | cons a rho ih =>
    intro f get
    have rest := ih (fun i => f (i+1)) (fun i => get (i+1))
    cases e : f 0 with
    | false =>
      simp only [selectEnv,burn,e,Bool.false_eq_true,↓reduceIte]
      exact .skip e rest
    | true =>
      obtain ⟨⟨m,v⟩,eq,on⟩ := get 0 e
      simp at eq
      subst a
      simp only [selectEnv,burn,e,↓reduceIte]
      obtain ⟨y,h⟩ := liveFetch on v
      cases h <;> exact .take e (by first | exact .linearMove | exact .mixedMove | exact .shared) rest

theorem Stock.selected (q : Stock s b g σ r u f) :
    Stock s b g σ (selectEnv f r) u f := by
  refine ⟨by simp [q.size],?_⟩
  intro i hit
  obtain ⟨x,a,get,atA,h⟩ := q.read i hit
  refine ⟨x,a,?_,atA,h⟩
  have z := select_at f r i
  rw [hit,get] at z
  cases eq : (selectEnv f r)[i]? <;> simp [eq] at z ⊢
  exact z

theorem Stock.first (q : Stock s b g σ r (plus u v) (fun i => f i || l i))
    (mask : Mask u f) : Stock s b g σ r u f := by
  refine ⟨q.size,?_⟩
  intro i hit
  obtain ⟨x,a,get,atA,m,h,p,z,w⟩ := q.read i (by simp [hit])
  refine ⟨x,a,get,atA,m,h,p,z,?_⟩
  intro lin
  have one : (u i).get 1 + (v i).get 1 = 1 := w lin
  have ne : (u i).get 1 ≠ 0 := fun e => by simp [(mask i).1 e] at hit
  generalize (u i).get 1 = a at *
  generalize (v i).get 1 = b at *
  cases a <;> cases b <;> first | rfl | contradiction

theorem Stock.second (q : Stock s b g σ r (plus u v) (fun i => f i || l i))
    (left : Mask u f) (right : Mask v l) : Stock s b g σ (burn f r) v l := by
  refine ⟨by simp [q.size],?_⟩
  intro i hit
  obtain ⟨x,a,get,atA,m,h,p,z,w⟩ := q.read i (by simp [hit])
  have exactOne : x.mode.runtime = .once → (u i).get 1 = 0 ∧ (v i).get 1 = 1 := by
    intro lin
    have one : (u i).get 1 + (v i).get 1 = 1 := w lin
    have ne : (v i).get 1 ≠ 0 := fun e => by simp [(right i).1 e] at hit
    generalize (u i).get 1 = a at *
    generalize (v i).get 1 = b at *
    cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction
  refine ⟨x,a,?_,atA,m,h,p,z,fun e => (exactOne e).2⟩
  rw [burn_at,get]
  by_cases lin : x.mode.runtime = .once
  · simp [(left i).1 (exactOne lin).1]
  · simp [retire,lin]

theorem burn_or (r : Rho) (f l : ReadsAt) :
    burn (fun i => f i || l i) r = burn l (burn f r) := by
  have z : ∀ x, retire (retire x) = retire x := by
    intro x
    by_cases e : x.mode.runtime = .once <;> simp [retire,e,YutaUsage.Grant.index] at *
  induction r generalizing f l with
  | nil => rfl
  | cons a r ih =>
    cases a <;> cases x : f 0 <;> cases y : l 0 <;> simp [burn,x,y,z,ih]

end Yuta.Memory
