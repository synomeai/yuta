import research.ResourceClients

/-! Comparing a joint decision with separately visible budget checks.
Counts are unbounded. Erasure keeps logical uses and removes runtime uses.
No binder annotations or finite grades occur in the client language. -/
namespace Yuta.ResourceClients.Erasure

structure Use where
  total : Nat
  live : Nat
  valid : live ≤ total

def erase (x : Use) : Use := ⟨x.total,0,Nat.zero_le _⟩
def add (x y : Use) : Use :=
  ⟨x.total+y.total,x.live+y.live,Nat.add_le_add x.valid y.valid⟩
def mul (x y : Use) : Use :=
  ⟨x.total*y.total,x.live*y.live,Nat.mul_le_mul x.valid y.valid⟩

inductive Context where
  | hole
  | plus (a : Use) (c : Context)
  | scale (a : Use) (c : Context)
  | hide (c : Context)

def eval (x : Use) : Context → Use
  | .hole => x
  | .plus a c => add a (eval x c)
  | .scale a c => mul a (eval x c)
  | .hide c => erase (eval x c)

def project (runtime : Bool) : Context → Client
  | .hole => .hole
  | .plus a c => .add (if runtime then a.live else a.total) (project runtime c)
  | .scale a c => .repeat (if runtime then a.live else a.total) (project runtime c)
  | .hide c => if runtime then .repeat 0 (project runtime c) else project runtime c

theorem channels (x : Use) (c : Context) :
    (eval x c).total = run x.total (project false c) ∧
    (eval x c).live = run x.live (project true c) := by
  induction c <;> simp_all [eval,add,mul,erase,project,run]

def Separate (L R : Nat) (x y : Use) := ∀ c,
  ((eval x c).total ≤ L ↔ (eval y c).total ≤ L) ∧
  ((eval x c).live ≤ R ↔ (eval y c).live ≤ R)

def Joint (L R : Nat) (x y : Use) := ∀ c,
  ((eval x c).total ≤ L ∧ (eval x c).live ≤ R ↔
   (eval y c).total ≤ L ∧ (eval y c).live ≤ R)

def both (L R : Nat) (x : Use) := (cap L x.total, cap R x.live)

theorem scalar (k x y : Nat) (e : cap k x = cap k y) (c : Client) :
    run x c ≤ k ↔ run y c ≤ k := by
  have h := (exactCap (S := fun a => a = k) (K := k) rfl
    (fun a p => Nat.le_of_eq p) x y).mpr e
  simpa [view] using Eq.to_iff (congrFun (congrFun h k) c)

def visible (n : Nat) : Use := ⟨n,n,Nat.le_refl _⟩

theorem separateExact (L R : Nat) (x y : Use) :
    Separate L R x y ↔ both L R x = both L R y := by
  constructor
  · intro h
    have t (n) := (h (.plus (visible n) .hole)).1
    have r (n) := (h (.plus (visible n) .hole)).2
    simp only [eval,add,visible] at t r
    simp only [both,Prod.mk.injEq,Fin.ext_iff,cap]
    have := t (L-x.total)
    have := t (L-y.total)
    have := r (R-x.live)
    have := r (R-y.live)
    omega
  · intro h c
    simp only [both,Prod.mk.injEq] at h
    rw [(channels x c).1,(channels y c).1,(channels x c).2,(channels y c).2]
    exact ⟨scalar _ _ _ h.1 _,scalar _ _ _ h.2 _⟩

/-- A context dropping the total also drops the live part. -/
theorem grows (c : Context) (x y : Use) :
    eval x c = eval y c ∨ (x.total ≤ (eval x c).total ∧ y.total ≤ (eval y c).total) := by
  induction c with
  | hole => exact .inr ⟨Nat.le_refl _,Nat.le_refl _⟩
  | plus a c ih =>
    rcases ih with h|h
    · left; rw [eval,eval,h]
    · right; simp only [eval,add]; omega
  | hide c ih =>
    rcases ih with h|h
    · left; rw [eval,eval,h]
    · exact .inr h
  | scale a c ih =>
    rcases ih with h|h
    · left; rw [eval,eval,h]
    by_cases e : a.total = 0
    · have l : a.live = 0 := by have := a.valid; omega
      left; simp [eval,mul,e,l]
    · have p : 0 < a.total := by omega
      exact .inr ⟨Nat.le_trans h.1 (Nat.le_mul_of_pos_left _ p),
        Nat.le_trans h.2 (Nat.le_mul_of_pos_left _ p)⟩

/-- Erasure lets a joint observer recover the total cut. -/
theorem totalCut {L R : Nat} {x y : Use} (h : Joint L R x y) :
    cap L x.total = cap L y.total := by
  have t (n) := h (.hide (.plus (visible n) .hole))
  simp only [eval,erase,add,visible,Nat.zero_le,and_true] at t
  have := t (L-x.total)
  have := t (L-y.total)
  simp only [Fin.ext_iff,cap]
  omega

theorem overflow {L R : Nat} {x y : Use} (p : L < x.total) (q : L < y.total) :
    Joint L R x y := by
  intro c
  rcases grows c x y with h|h
  · rw [h]
  · omega

theorem jointExact {L R : Nat} (bound : L ≤ R) (x y : Use) :
    Joint L R x y ↔ cap L x.total = cap L y.total := by
  refine ⟨totalCut,fun e c => ?_⟩
  have f := scalar _ _ _ e (project false c)
  rw [← (channels x c).1,← (channels y c).1] at f
  have := (eval x c).valid
  have := (eval y c).valid
  omega

/-- With zero runtime allowance, one live occurrence is observable
for every total below the cut. Larger totals form just one class. -/
theorem zeroRuntime (L : Nat) (x y : Use) :
    Joint L 0 x y ↔ Separate L 0 x y ∨ (L < x.total ∧ L < y.total) := by
  constructor
  · intro h
    have t := totalCut h
    have p := h .hole
    simp only [eval] at p
    rw [separateExact]
    simp only [both, Prod.mk.injEq,Fin.ext_iff,cap] at t ⊢
    omega
  · rintro (h|⟨p,q⟩)
    · exact fun c => and_congr (h c).1 (h c).2
    · exact overflow p q

/-- Equal finite cuts give exactly the lower triangle. -/
abbrev Triangle (K : Nat) := {p : Fin (K+2) × Fin (K+2) // p.2.val ≤ p.1.val}

def encode (K : Nat) (x : Use) : Triangle K :=
  ⟨both K K x,by simp only [both,cap]; have := x.valid; omega⟩

def sample {K : Nat} (p : Triangle K) : Use := ⟨p.val.1.val,p.val.2.val,p.property⟩

theorem onto {K : Nat} (p : Triangle K) : encode K (sample p) = p := by
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> simp only [encode,both,sample,cap] <;> omega

theorem minimal {B : Type} {K : Nat} (code : Use → B)
    (sound : ∀ x y, code x = code y → Separate K K x y)
    (p q : Triangle K) (e : code (sample p) = code (sample q)) : p = q := by
  have h : encode K (sample p) = encode K (sample q) :=
    Subtype.ext ((separateExact ..).mp (sound _ _ e))
  rwa [onto,onto] at h

/-- Each row has total+1 entries. At K=1 the rows have sizes 1,2,3. -/
theorem six (x : Use) :
    let p := both 1 1 x
    p = (0,0) ∨ p = (1,0) ∨ p = (1,1) ∨ p = (2,0) ∨ p = (2,1) ∨ p = (2,2) := by
  have p : ∀ a b : Fin 3, b.val ≤ a.val →
      (a,b) = (0,0) ∨ (a,b) = (1,0) ∨ (a,b) = (1,1) ∨
      (a,b) = (2,0) ∨ (a,b) = (2,1) ∨ (a,b) = (2,2) := by decide
  exact p _ _ (encode 1 x).property

theorem splitGap :
    Joint 1 1 (visible 1) (erase (visible 1)) ∧
    ¬ Separate 1 1 (visible 1) (erase (visible 1)) := by
  rw [jointExact (Nat.le_refl 1),separateExact]
  decide

/-- Two uses with no visible work and two visible uses. No single
joint test at logical limit one can see the difference. -/
theorem masked (R : Nat) :
    Joint 1 R (visible 2) (erase (visible 2)) ∧
    ¬ Separate 1 R (visible 2) (erase (visible 2)) := by
  refine ⟨overflow (by decide) (by decide),?_⟩
  rw [separateExact]
  simp only [both,Prod.mk.injEq,Fin.ext_iff,cap,visible,erase]
  omega


/-- Any bounded menu of joint tests loses the runtime
coordinate on sufficiently large totals, even with arbitrary contexts. -/
theorem boundedGap (menu : Nat → Nat → Prop) (K : Nat)
    (bound : ∀ l r, menu l r → l ≤ K) :
    ∃ x y, (∀ l r, menu l r → Joint l r x y) ∧ ¬ Separate 1 1 x y := by
  refine ⟨visible (K+1),erase (visible (K+1)),?_,?_⟩
  · intro l r a
    have p := Nat.lt_succ_of_le (bound l r a)
    exact overflow p p
  · rw [separateExact]
    simp only [both,Prod.mk.injEq,Fin.ext_iff,cap,visible,erase]
    omega

/-- Unbounded finite logical thresholds instead distinguish all totals.
A genuinely absent logical check differs from a family of finite ones. -/
theorem unboundedTotal (menu : Nat → Nat → Prop)
    (large : ∀ n, ∃ l r, menu l r ∧ n ≤ l) (x y : Use)
    (h : ∀ l r, menu l r → Joint l r x y) : x.total = y.total := by
  obtain ⟨l,r,a,b⟩ := large (max x.total y.total)
  have t := totalCut (h l r a)
  simp only [Fin.ext_iff,cap] at t
  omega

/-- No menu of finite joint upper bounds realizes the two independent
unit observations. This includes empty and infinite menus. -/
theorem noMenu (menu : Nat → Nat → Prop) :
    ¬ ∀ x y, (∀ l r, menu l r → Joint l r x y) ↔ Separate 1 1 x y := by
  intro h
  by_cases e : ∃ l r, menu l r ∧ 2 ≤ l
  · obtain ⟨l,r,a,b⟩ := e
    have w := (h (visible 2) (visible 3)).mpr ((separateExact ..).mpr rfl)
    have t := totalCut (w l r a)
    simp only [Fin.ext_iff,cap,visible] at t
    omega
  · obtain ⟨x,y,u,v⟩ := boundedGap menu 1 (fun l r a =>
      Nat.le_of_not_lt (fun p => e ⟨l,r,a,p⟩))
    exact v ((h x y).mp u)

end Yuta.ResourceClients.Erasure
