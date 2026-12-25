import YutaCheck.Check
import YutaRun.Meaning

namespace B64Derive
open YutaCore YutaUsage YutaRun YutaRun.Meaning

variable {n fuel : Nat} {Γ : Ctx n} {t A : Term n} {p : Plan n} {c : Code}

-- Quantify only over the live slots in the declared context. Even
-- different tails and different captured-but-unread values are allowed.
def LiveAgreement (Γ : Ctx n) (g h : List Value) :=
  ∀ i : Fin n, (modes Γ i).live = true → Related (read g i.val) (read h i.val)

theorem noninterference (ok : YutaCheck.check fuel Γ t A = .ok p)
    (em : emit p = some c) {g h : List Value} (agree : LiveAgreement Γ g h)
    {v : Value} (run : Runs g c v) :
    ∃ w, Runs h c w ∧ Related v w := by
  apply run.transfer
  intro i hi
  let j : Fin n := ⟨i,bounded em hi⟩
  apply agree j
  cases e : (modes Γ j).live with
  | true => rfl
  | false => exact absurd hi (by rw [show c.reads i = false from
      erasedSilent (YutaCheck.sound ok) em j e]; decide)

theorem observable (ok : YutaCheck.check fuel Γ t A = .ok p)
    (em : emit p = some c) {g h : List Value} (agree : LiveAgreement Γ g h)
    {k : Nat} {v : Value} (run : eval k g c = .ok v) :
    ∃ w m, eval m h c = .ok w ∧ ∀ client env o b,
      (∃ i, eval i (v::env) client = .ok (.atom o b)) ↔
      (∃ i, eval i (w::env) client = .ok (.atom o b)) := by
  obtain ⟨w,r,rel⟩ := noninterference ok em agree (of_eval run)
  obtain ⟨m,hm⟩ := r.eventually
  exact ⟨w,m,hm m (Nat.le_refl _),rel.observe⟩

-- Natural-number cost of the free slots in a code tree. The cost of a
-- closure counts the part of its environment used by its body.
abbrev Weights := Nat → Nat
def push (x : Nat) (ρ : Weights) : Weights
  | 0 => x
  | i+1 => ρ i

def cost (ρ : Weights) : Code → Nat
  | .absent => 0
  | .slot i => ρ i
  | .pair x y | .app x y => cost ρ x + cost ρ y
  | .lam _ body => cost (push 0 ρ) body
  | .split a b => cost ρ a + cost (push 0 (push 0 ρ)) b

def point (i : Nat) : Weights := fun j => if i = j then 1 else 0
def hits (c : Code) (i : Nat) := cost (point i) c

theorem pointSucc (i : Nat) : push 0 (point i) = point (i+1) := by
  funext j; cases j <;> simp [push,point]

def sat : Nat → Q
  | 0 => .none
  | 1 => .once
  | _+2 => .many

theorem satAdd (x y : Nat) : sat (x+y) = sat x + sat y := by
  match x,y with
  | 0, b => rw [Nat.zero_add]; cases h : sat b <;> rfl
  | a, 0 => rw [Nat.add_zero]; cases h : sat a <;> rfl
  | 1, 1 => rfl
  | a+2, 1 => rfl
  | a, b+2 => cases h : sat a <;> rfl

-- Syntactic fragment. An erased argument may contain any proof plan.
-- No extra evidence about branch behaviour or output stocks is requested.
def Plain : {m : Nat} → Plan m → Prop
  | _, .var _ | _, .missing => True
  | _, .lam b a => b ≠ .pass .reuse ∧ Plain a
  | _, .app b f x => b ≠ .pass .reuse ∧ Plain f ∧ (b.live = true → Plain x)
  | _, .pack b d x y => b ≠ .pass .reuse ∧ d ≠ .pass .reuse ∧
      (b.live = true → Plain x) ∧ (d.live = true → Plain y)
  | _, .split b d x y => b = .pass .linear ∧ d = .pass .linear ∧ Plain x ∧ Plain y

private theorem scale (b : Mode) (q : D) (h : b ≠ .pass .reuse) :
    (b.weight * q).get 1 = if b.live then q.get 1 else 0 := by
  cases b with
  | index => rfl
  | pass u =>
    cases u <;> first | contradiction | try rfl
    change ((1 : D) * q).get 1 = q.get 1
    rw [Rig.om]

theorem occurrences (em : emit p = some c) (pl : Plain p) (i : Fin n) :
    sat (hits c i.val) = (p.demand i).get 1 := by
  unfold hits
  induction p generalizing c with
  | missing => contradiction
  | var j =>
    cases em
    by_cases eq : i = j
    · subst j; simp [cost,point,Plan.demand]; rfl
    · simp [cost,point,Plan.demand,eq,show i.val ≠ j.val from fun e => eq (Fin.ext e)]; rfl
  | lam b p ih =>
    cases a : emit p <;> simp [emit,a] at em
    subst c
    rw [cost,pointSucc]
    exact ih a pl.2 i.succ
  | app b f x lf lx =>
    obtain ⟨nb,pf,px⟩ := pl
    change _ = (f.demand i).get 1 + (b.weight * x.demand i).get 1
    rw [scale _ _ nb]
    cases a : emit f <;> cases z : b.live <;> simp [emit,a,z] at em
    · subst c; rw [cost,satAdd,lf a pf]; rfl
    · cases u : emit x <;> simp [u] at em
      subst c; rw [cost,satAdd,lf a pf,lx u (px z)]; rfl
  | pack b d x y l r =>
    obtain ⟨nb,nd,px,py⟩ := pl
    change _ = (b.weight * x.demand i).get 1 + (d.weight * y.demand i).get 1
    rw [scale _ _ nb,scale _ _ nd]
    cases a : emit x <;> cases u : emit y <;> cases z : b.live <;> cases w : d.live <;>
      simp [emit,a,u,z,w] at em
    all_goals subst c; rw [cost,satAdd]
    all_goals try rw [l a (px z)]
    all_goals try rw [r u (py w)]
    all_goals rfl
  | split b d x y l r =>
    cases a : emit x <;> cases u : emit y <;> simp [emit,a,u] at em
    subst c
    rw [cost,satAdd,pointSucc,pointSucc,l a pl.2.2.1]
    exact congrArg ((x.demand i).get 1 + ·) (r u pl.2.2.2 i.succ.succ)

def Balanced : Code → Prop
  | .absent | .slot _ => True
  | .lam live body => Balanced body ∧ (live = true → hits body 0 = 1)
  | .app f x | .pair f x => Balanced f ∧ Balanced x
  | .split x y => Balanced x ∧ Balanced y ∧ hits y 0 = 1 ∧ hits y 1 = 1

theorem once (em : emit p = some c) (pl : Plain p) (i : Fin n)
    (fits : Fits (.pass .linear) (p.demand i)) : hits c i.val = 1 := by
  have h := occurrences em pl i
  rw [fits.exact rfl] at h
  generalize hits c i.val = k at *
  match k with
  | 0 | _+2 => contradiction
  | 1 => rfl

theorem balanced {active : Bool} (u : Uses Γ active t p) (em : emit p = some c)
    (pl : Plain p) : Balanced c := by
  induction u generalizing c with
  | skip | univ | pi | sigma => contradiction
  | var => cases em; trivial
  | @lam _ _ b _ _ p _ _ fit _ ih =>
    cases a : emit p <;> simp [emit,a] at em
    subst c
    refine ⟨ih a pl.2,fun live => ?_⟩
    have hb : b = .pass .linear := by
      have := pl.1
      cases b with
      | index => contradiction
      | pass m => cases m <;> first | rfl | contradiction
    subst b
    exact once a pl.2 0 fit
  | @app _ _ _ _ _ b _ _ p _ q _ _ _ _ l r =>
    cases a : emit p <;> cases z : b.live <;> simp [emit,a,z] at em
    · subst c; exact ⟨l a pl.2.1,True.intro⟩
    · cases u : emit q <;> simp [u] at em
      subst c; exact ⟨l a pl.2.1,r u (pl.2.2 z)⟩
  | @pack _ _ b d _ _ _ _ p _ q _ _ _ l r =>
    cases a : emit p <;> cases v : emit q <;> cases z : b.live <;> cases w : d.live <;>
      simp [emit,a,v,z,w] at em
    all_goals subst c; constructor
    all_goals first | exact True.intro | exact l a (pl.2.2.1 z) | exact r v (pl.2.2.2 w)
  | @split _ _ _ _ b d _ _ p _ q _ _ _ _ _ f g l r =>
    cases a : emit p <;> cases v : emit q <;> simp [emit,a,v] at em
    subst c
    obtain ⟨rfl,rfl,hx,hy⟩ := pl
    exact ⟨l a hx,r v hy,once v hy 0 g,once v hy 1 f⟩
end B64Derive
