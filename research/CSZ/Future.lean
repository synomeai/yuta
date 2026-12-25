import research.CSZ.ObligationVM
import YutaRun.Derive
namespace Future
open Obligation YutaRun YutaRun.Readiness YutaRun.Meaning
variable {n : Nat}

def Good : Ty → Value → Cargo n → Prop
  | .off, v, z => v = .absent ∧ z = .zero
  | .data, v, _ => live v = true
  | .pair a b, v, z => ∃ x y p q, v = .pair x y ∧ z = .pair p q ∧ Good a x p ∧ Good b y q
  | .fn a b, v, z => ∃ c g f, v = .closure a.on c g ∧ z = .fn f ∧
      ∀ x u, Good a x u → ∃ y w, Audit (.pair u f) (x::g) c y w ∧ Good b y w

theorem mode {a v} {z : Cargo n} (h : Good a v z) : live v = a.on := by
  cases a with
  | off => rw [Good] at h; rw [h.1]; rfl
  | data => exact h
  | pair => rw [Good] at h; obtain ⟨_,_,_,_,rfl,_⟩ := h; rfl
  | fn => rw [Good] at h; obtain ⟨_,_,_,rfl,_⟩ := h; rfl

abbrev Need := Nat → Nat
def tail (d : Need) : Need := fun i => d (i+1)
def hits : Code → Need
  | .absent => fun _ => 0
  | .slot j => fun i => if i = j then 1 else 0
  | .lam _ a => tail (hits a)
  | .pair a b | .app a b => fun i => hits a i + hits b i
  | .split a b => fun i => hits a i + hits b (i+2)

-- Count only locally bound uses. Reusable free slots may occur arbitrarily.
def gate : Code → Bool
  | .absent | .slot _ => true
  | .lam b a => (!b || hits a 0 == 1) && gate a
  | .pair a b | .app a b => gate a && gate b
  | .split a b => gate a && gate b && hits b 0 == 1 && hits b 1 == 1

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

theorem fundamental {c t} (chk : Checks s c t) (safe : gate c = true)
    (env : Frame s g f (hits c)) : ∃ v o, Audit f g c v o ∧ Good t v o := by
  induction chk generalizing g f with
  | @var _ i on =>
    obtain ⟨x,a,p,e,k⟩ := select env i (fun _ => rfl)
    exact ⟨_,_,.slot p e ((mode k).trans on),k⟩
  | absent => exact ⟨_,_,.absent (empty env (fun _ => rfl)),rfl,rfl⟩
  | @lam a s c b _ ih =>
    simp only [gate,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at safe
    refine ⟨_,_,.lam,?_⟩
    rw [Good]
    refine ⟨c,g,f,rfl,rfl,?_⟩
    intro x u ok
    apply ih safe.2
    refine .bind ok ?_ env
    intro ne
    rcases safe.1 with e|e
    · cases a <;> try contradiction
      rw [Good] at ok
      exact (ne (by rw [ok.2]; rfl)).elim
    · exact e
  | @app _ op _ _ arg _ _ ih iu =>
    simp only [gate,Bool.and_eq_true] at safe
    obtain ⟨l,r,d,p,q⟩ := divide env (hits op) (hits arg) (fun _ => rfl)
    obtain ⟨_,_,k,m⟩ := ih safe.1 p
    rw [Good] at m
    obtain ⟨_,_,_,rfl,rfl,call⟩ := m
    obtain ⟨x,u,h,b⟩ := iu safe.2 q
    obtain ⟨_,_,body,out⟩ := call x u b
    exact ⟨_,_,.app d k h (mode b) body,out⟩
  | @pair _ x _ y _ _ _ ih iu =>
    simp only [gate,Bool.and_eq_true] at safe
    obtain ⟨l,r,d,p,q⟩ := divide env (hits x) (hits y) (fun _ => rfl)
    obtain ⟨_,_,h,u⟩ := ih safe.1 p
    obtain ⟨_,_,k,w⟩ := iu safe.2 q
    exact ⟨_,_,.pair d h k,_,_,_,_,rfl,rfl,u,w⟩
  | @split _ x _ _ body _ _ _ ih iu =>
    simp only [gate,Bool.and_eq_true,beq_iff_eq] at safe
    obtain ⟨l,r,d,p,q⟩ := divide env (hits x) (tail (tail (hits body))) (fun _ => rfl)
    obtain ⟨_,_,h,m⟩ := ih safe.1.1.1 p
    rw [Good] at m
    obtain ⟨_,_,_,_,rfl,rfl,u,w⟩ := m
    obtain ⟨_,_,k,z⟩ := iu safe.1.1.2 (.bind w (fun _ => safe.1.2) (.bind u (fun _ => safe.2) q))
    exact ⟨_,_,.split d h k,z⟩
#print axioms fundamental
end Future
