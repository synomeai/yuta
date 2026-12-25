import research.B64Derive.Projection

/- Reference evaluation before emission. Index-only positions are already
   opaque in Plan; consuming erased arguments and fields still evaluate.
   Calling/splitting checks the dynamic binder modes of the incoming value. -/
namespace B64Derive
open YutaCore YutaUsage YutaRun YutaRun.Meaning

inductive Full where
  | opaqueVal
  | atom (o : Origin) (b : UInt8)
  | pair (b d : Mode) (x y : Full)
  | closure {n : Nat} (b : Mode) (p : Plan (n+1)) (env : List Full)

def get (g : List Full) (i : Nat) := g[i]?.getD .opaqueVal

inductive Before : {n : Nat} → List Full → Plan n → Full → Prop where
  | missing : Before g (.missing (n := n)) .opaqueVal
  | var : Before g (.var i) (get g i.val)
  | lam : Before g (.lam b p) (.closure b p g)
  | pair : Before g p x → Before g q y → Before g (.pack b d p q) (.pair b d x y)
  | app : Before g f (.closure b body cap) → Before g a x →
      Before (x::cap) body y → Before g (.app b f a) y
  | split : Before g p (.pair b d x y) → Before (y::x::g) q z →
      Before g (.split b d p q) z

-- Logical inputs are paired only with runtime inputs used by the closure.
inductive Sim : Bool → Full → Value → Prop where
  | off : Sim false x .absent
  | atom : Sim true (.atom o b) (.atom o b)
  | pair : Sim b.live x a → Sim d.live y z → Sim true (.pair b d x y) (.pair a z)
  | lam {p : Plan (n+1)} (em : emit p = some c) (safe : p.noLeak)
      (binder : b.live = false → p.reads 0 = false)
      (cap : ∀ i : Fin n, p.reads i.succ = true → Sim true (get g i.val) (read h i.val)) :
      Sim true (.closure b p g) (.closure b.live c h)

theorem Sim.liveEq {x v b} (s : Sim b x v) : live v = b := by cases s <;> rfl

theorem Sim.visible {x v b} (s : Sim b x v) (e : b = true) : Sim true x v := e ▸ s

def Linked {n : Nat} (p : Plan n) (g : List Full) (h : List Value) :=
  ∀ i : Fin n, p.reads i = true → Sim true (get g i.val) (read h i.val)

def Projected {n : Nat} (p : Plan n) (g : List Full) (x : Full) :=
  ∀ {h c}, p.noLeak → emit p = some c → Linked p g h →
    ∃ v, Runs h c v ∧ Sim true x v

theorem optional {n : Nat} {p : Plan n} {g x h c} {b : Bool}
    (ih : Projected p g x) (safe : p.noLeak)
    (em : (if b then emit p else some Code.absent) = some c)
    (env : b = true → Linked p g h) : ∃ v, Runs h c v ∧ Sim b x v := by
  cases b with
  | false => cases em; exact ⟨_,.absent,.off⟩
  | true => exact ih safe em (env rfl)

private theorem pairEm {n : Nat} {b d : Mode} {p q : Plan n} {c}
    (em : emit (.pack b d p q) = some c) :
    ∃ l r, (if b.live then emit p else some Code.absent) = some l ∧
      (if d.live then emit q else some Code.absent) = some r ∧ c = .pair l r := by
  cases a : emit p <;> cases u : emit q <;> cases z : b.live <;> cases w : d.live <;>
    simp [emit,a,u,z,w] at em ⊢ <;> exact em.symm

private theorem appEm {n : Nat} {b : Mode} {p q : Plan n} {c}
    (em : emit (.app b p q) = some c) :
    ∃ l r, emit p = some l ∧ (if b.live then emit q else some Code.absent) = some r ∧
      c = .app l r := by
  cases a : emit p <;> cases u : emit q <;> cases z : b.live <;>
    simp [emit,a,u,z] at em ⊢ <;> exact em.symm

private theorem required {b a : Bool} (h : b = false → a = false) (r : a = true) : b = true := by
  cases b <;> simp_all

theorem simulation {n : Nat} {p : Plan n} {g x} (r : Before g p x) :
    Projected p g x := by
  induction r <;> intro h c safe em env
  case missing => contradiction
  case var i =>
    cases em
    have rel := env i (by simp [Plan.reads])
    exact ⟨_,read_ok rel.liveEq,rel⟩
  case lam b p =>
    cases e : emit p <;> simp [emit,e] at em
    subst c
    exact ⟨_,.lam,.lam e safe.2 safe.1 (fun i => env i)⟩
  case pair p x q y b d _ _ l r =>
    obtain ⟨_,_,a,z,rfl⟩ := pairEm em
    obtain ⟨_,ra,sa⟩ := optional (h := h) l safe.1 a fun e i hi => env i (by simp [Plan.reads,e,hi])
    obtain ⟨_,rz,sz⟩ := optional (h := h) r safe.2 z fun e i hi => env i (by simp [Plan.reads,e,hi])
    exact ⟨_,.pair ra rz,.pair sa sz⟩
  case app f b _ body cap a x y _ _ _ lf la lb =>
    obtain ⟨_,_,e,ea,rfl⟩ := appEm em
    obtain ⟨_,rf,sf⟩ := lf (h := h) safe.1 e fun i hi => env i (by simp [Plan.reads,hi])
    cases sf with
    | @lam _ _ _ frame _ _ eb sb binder captured =>
      obtain ⟨v,ra,sa⟩ := optional (h := h) la safe.2 ea fun w i hi => env i (by simp [Plan.reads,w,hi])
      obtain ⟨w,rw,sw⟩ := lb (h := v::frame) sb eb (by
        intro i
        refine Fin.cases ?_ (fun j => captured j) i
        intro hi
        exact sa.visible (required binder hi))
      exact ⟨_,.app rf ra sa.liveEq rw,sw⟩
  case split p b d x y q z _ _ lp lq =>
    cases a : emit p <;> cases u : emit q <;> simp [emit,a,u] at em
    subst c
    obtain ⟨_,rp,sp⟩ := lp (h := h) safe.2.2.1 a fun i hi => env i (by simp [Plan.reads,hi])
    cases sp with
    | @pair _ x' _ y' _ _ sx sy =>
      obtain ⟨_,rq,sq⟩ := lq (h := y'::x'::h) safe.2.2.2 u (by
        intro i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k hk => env k (by simp [Plan.reads,hk])) j) i
        · intro hi; exact sy.visible (required safe.2.1 hi)
        · intro hi; exact sx.visible (required safe.1 hi))
      exact ⟨_,.split rp rq,sq⟩

def Represents {n : Nat} (Γ : Ctx n) (g : List Full) (h : List Value) :=
  ∀ i : Fin n, (modes Γ i).live = true → Sim true (get g i.val) (read h i.val)

theorem eraseChecked {n : Nat} {Γ : Ctx n} {t A : Term n} {p : Plan n}
    {c g x h} (a : Accepted Γ t A p) (em : emit p = some c)
    (input : Represents Γ g h) (r : Before g p x) :
    ∃ v, Runs h c v ∧ Sim true x v := by
  apply simulation r a.usage.noLeak em
  intro i hi
  exact input i (required (a.silent i) hi)

end B64Derive
