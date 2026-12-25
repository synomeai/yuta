import research.CSZ.Permission
namespace Permission
open Obligation YutaRun YutaRun.Meaning YutaCore YutaUsage
open Future (Need hits tail)
variable {n : Nat}

-- A permission is a guarantee to clients. False leaves the value opaque.
inductive View where
  | off
  | data (shared : Bool)
  | pair (l r : View)
  | fn (calls : Calls) (arg result : View)
  deriving DecidableEq

def View.free : View → Bool
  | .off => true
  | .data b => b
  | .pair a b => a.free && b.free
  | .fn k _ _ => k == .many

def View.erase : View → Readiness.Ty
  | .off => .off
  | .data _ => .data
  | .pair a b => .pair a.erase b.erase
  | .fn _ a b => .fn a.erase b.erase

abbrev View.on (a : View) := a.erase.on
abbrev Scope := Nat → View
def cons (a : View) (s : Scope) : Scope := fun i => Nat.casesOn i a s

def Good : View → Value → Cargo n → Prop
  | .off, v, z => v = .absent ∧ z = .zero
  | .data b, v, z => live v = true ∧ (b = true → bag z = [])
  | .pair a b, v, z => ∃ x y p q, v = .pair x y ∧ z = .pair p q ∧ Good a x p ∧ Good b y q
  | .fn k a b, v, z => ∃ c g f, v = .closure a.on c g ∧ z = .fn f ∧
      (k = .many → bag f = []) ∧
      ∀ x u, Good a x u → ∃ y w, Audit (.pair u f) (x::g) c y w ∧ Good b y w

theorem mode {a v} {z : Cargo n} (h : Good a v z) : live v = a.on := by
  cases a with
  | off => rw [Good] at h; rw [h.1]; rfl
  | data => rw [Good] at h; exact h.1
  | pair => rw [Good] at h; obtain ⟨_,_,_,_,rfl,_⟩ := h; rfl
  | fn => rw [Good] at h; obtain ⟨_,_,_,rfl,_⟩ := h; rfl

theorem free {a v} {z : Cargo n} (h : Good a v z) (e : a.free = true) : bag z = [] := by
  induction a generalizing v z with
  | off => rw [Good] at h; rw [h.2]; rfl
  | data => rw [Good] at h; exact h.2 e
  | pair a b l r =>
    rw [Good] at h
    obtain ⟨_,_,_,_,_,rfl,u,w⟩ := h
    simp only [View.free,Bool.and_eq_true] at e
    simp [bag,l u e.1,r w e.2]
  | fn k a b _ _ =>
    rw [Good] at h
    obtain ⟨_,_,_,_,rfl,t,_⟩ := h
    exact t (by simpa [View.free] using e)

def Local (a : View) (i : Nat) := a.free = true ∨ i = 1
def Captures (s : Scope) (k : Calls) (c : Code) :=
  k = .many → ∀ i, hits c (i+1) ≠ 0 → (s i).free = true

inductive Checks : Scope → Code → View → Prop where
  | var : (s i).on = true → Checks s (.slot i) (s i)
  | absent : Checks s .absent .off
  | lam : Checks (cons a s) c b → Local a (hits c 0) → Captures s k c →
      Checks s (.lam a.on c) (.fn k a b)
  | app : Checks s op (.fn k a b) → Checks s u a → Checks s (.app op u) b
  | pair : Checks s u a → Checks s v b → Checks s (.pair u v) (.pair a b)
  | split : Checks s r (.pair a b) → Checks (cons b (cons a s)) c t →
      Local a (hits c 1) → Local b (hits c 0) → Checks s (.split r c) t

theorem push (s : Scope) (a : View) :
    View.erase ∘ cons a s = Readiness.cons a.erase (View.erase ∘ s) := by
  funext i; cases i <;> rfl

theorem forget {s c t} (h : Checks s c t) :
    Readiness.Checks (View.erase ∘ s) c t.erase := by
  induction h with
  | var on => exact .var on
  | absent => exact .absent
  | lam _ _ _ ih => rw [push] at ih; exact .lam ih
  | app _ _ f x => exact .app f x
  | pair _ _ l r => exact .pair l r
  | split _ _ _ _ l r => rw [push,push] at r; exact .split l r

def tailTy (s : Scope) : Scope := fun i => s (i+1)
inductive Frame : Scope → List Value → Cargo n → Need → Prop where
  | nil : (∀ i, d i = 0) → Frame s [] .zero d
  | skip : d 0 = 0 → Frame (tailTy s) g f (tail d) → Frame s (x::g) (.skip f) d
  | bind : Good (s 0) x a → (bag a ≠ [] → d 0 = 1) →
      Frame (tailTy s) g f (tail d) → Frame s (x::g) (.pair a f) d

variable {s : Scope} {g : List Value} {f : Cargo n} {d : Need}

theorem divide (h : Frame s g f d) (a b : Need) (eq : ∀ i, d i = a i + b i) :
    ∃ l r, Divide f l r ∧ Frame s g l a ∧ Frame s g r b := by
  induction h generalizing a b with
  | nil e =>
    exact ⟨_,_,.nil,.nil (fun i => by have := eq i; have := e i; omega),
      .nil (fun i => by have := eq i; have := e i; omega)⟩
  | skip z _ ih =>
    obtain ⟨l,r,t,u,v⟩ := ih (tail a) (tail b) (fun i => eq (i+1))
    have := eq 0
    exact ⟨_,_,.skip t,.skip (by omega) u,.skip (by omega) v⟩
  | @bind _ _ p _ _ _ ok once _ ih =>
    obtain ⟨l,r,t,u,v⟩ := ih (tail a) (tail b) (fun i => eq (i+1))
    by_cases e : bag p = []
    · exact ⟨_,_,.share e t,.bind ok (fun k => (k e).elim) u,.bind ok (fun k => (k e).elim) v⟩
    have := eq 0
    have := once e
    by_cases k : a 0 = 1
    · exact ⟨_,_,.left t,.bind ok (fun _ => k) u,.skip (by omega) v⟩
    exact ⟨_,_,.right t,.skip (by omega) u,.bind ok (fun _ => by omega) v⟩

theorem empty (h : Frame s g f d) (z : ∀ i, d i = 0) : bag f = [] := by
  induction h with
  | nil => rfl
  | skip _ _ ih => exact ih (fun i => z (i+1))
  | bind _ once _ ih =>
    have e := ih (fun i => z (i+1))
    simp only [bag,e,List.append_nil]
    apply Classical.byContradiction
    intro ne
    have := once ne
    have := z 0
    omega

theorem select (h : Frame s g f d) (j : Nat) (eq : ∀ i, d i = hits (.slot j) i) :
    ∃ x a, Pick f j a ∧ g[j]? = some x ∧ Good (s j) x a := by
  induction h generalizing j with
  | nil e => simpa [e,hits] using eq j
  | skip z _ ih =>
    cases j with
    | zero => simpa [z,hits] using eq 0
    | succ j =>
      obtain ⟨x,a,p,t,k⟩ := ih j (fun i => by simpa [tail,hits] using eq (i+1))
      exact ⟨_,_,.next p,t,k⟩
  | bind ok once h ih =>
    cases j with
    | zero => exact ⟨_,_,.here (empty h (fun i => by simpa [tail,hits] using eq (i+1))),rfl,ok⟩
    | succ j =>
      obtain ⟨x,a,p,t,k⟩ := ih j (fun i => by simpa [tail,hits] using eq (i+1))
      refine ⟨_,_,.past ?_ p,t,k⟩
      apply Classical.byContradiction
      intro ne
      have e := once ne
      simpa [e,hits] using eq 0

theorem clear (h : Frame s g f d)
    (all : ∀ i, d i ≠ 0 → (s i).free = true) : bag f = [] := by
  induction h with
  | nil => rfl
  | skip _ _ ih => exact ih (fun i => all (i+1))
  | bind ok once _ ih =>
    have e := ih (fun i => all (i+1))
    simp only [bag,e,List.append_nil]
    apply Classical.byContradiction
    intro ne
    exact ne (free ok (all 0 (by rw [once ne]; decide)))

theorem localUse {a x i} {u : Cargo n} (ok : Good a x u) (h : Local a i) :
    bag u ≠ [] → i = 1 := fun ne => h.resolve_left (fun k => ne (free ok k))

theorem fundamental {c t} (chk : Checks s c t)
    (env : Frame s g f (hits c)) : ∃ v o, Audit f g c v o ∧ Good t v o := by
  induction chk generalizing g f with
  | @var _ i on =>
    obtain ⟨x,a,p,e,k⟩ := select env i (fun _ => rfl)
    exact ⟨_,_,.slot p e ((mode k).trans on),k⟩
  | absent => exact ⟨_,_,.absent (empty env (fun _ => rfl)),rfl,rfl⟩
  | @lam a s c b k _ use cap ih =>
    refine ⟨_,_,.lam,?_⟩
    rw [Good]
    refine ⟨c,g,f,rfl,rfl,fun e => clear env (cap e),?_⟩
    exact fun x u ok => ih (.bind ok (localUse ok use) env)
  | @app _ op _ _ _ arg _ _ ih iu =>
    obtain ⟨l,r,d,p,q⟩ := divide env (hits op) (hits arg) (fun _ => rfl)
    obtain ⟨_,_,k,m⟩ := ih p
    rw [Good] at m
    obtain ⟨_,_,_,rfl,rfl,_,call⟩ := m
    obtain ⟨x,u,h,b⟩ := iu q
    obtain ⟨_,_,body,out⟩ := call x u b
    exact ⟨_,_,.app d k h (mode b) body,out⟩
  | @pair _ x _ y _ _ _ ih iu =>
    obtain ⟨l,r,d,p,q⟩ := divide env (hits x) (hits y) (fun _ => rfl)
    obtain ⟨_,_,h,u⟩ := ih p
    obtain ⟨_,_,k,w⟩ := iu q
    exact ⟨_,_,.pair d h k,_,_,_,_,rfl,rfl,u,w⟩
  | @split _ x _ _ body _ _ _ left right ih iu =>
    obtain ⟨l,r,d,p,q⟩ := divide env (hits x) (tail (tail (hits body))) (fun _ => rfl)
    obtain ⟨_,_,h,m⟩ := ih p
    rw [Good] at m
    obtain ⟨_,_,_,_,rfl,rfl,u,w⟩ := m
    obtain ⟨_,_,k,z⟩ := iu (.bind w (localUse w right) (.bind u (localUse u left) q))
    exact ⟨_,_,.split d h k,z⟩

#print axioms fundamental
end Permission
