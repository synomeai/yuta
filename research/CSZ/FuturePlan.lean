import research.CSZ.Future
namespace Future
open YutaRun YutaCore YutaUsage OriginGrades Obligation Readiness
abbrev lin := Mode.pass .linear

def simple : {n : Nat} → Plan n → Prop
  | _, .var _ => True
  | _, .missing => False
  | _, .lam b p => (b.live = true → b = lin) ∧ simple p
  | _, .app b p q => simple p ∧ (b.live = true → b = lin ∧ simple q)
  | _, .pack b c p q => (b.live = true → b = lin ∧ simple p) ∧ (c.live = true → c = lin ∧ simple q)
  | _, .split b c p q => b = lin ∧ c = lin ∧ simple p ∧ simple q

theorem once {d : D} {k : Nat} (a : Fits lin d) (b : cap k = d.get 1) : k = 1 := by
  have t := a 1
  change 1 ≤ rank (d.get 1) ∧ rank (d.get 1) ≤ 1 at t
  rw [← b,capRank] at t
  omega

def Counts (p : Plan n) (c : Code) := gate c = true ∧
    (∀ i : Fin n, cap (hits c i.val) = (p.demand i).get 1) ∧ ∀ i ≥ n, hits c i = 0

theorem piece {b : Mode} {p : Plan n} {c : Code}
    (e : (if b.live then emit p else some .absent) = some c)
    (h : b.live = true → b = lin ∧ simple p)
    (ih : ∀ {x}, emit p = some x → simple p → Counts p x) :
    gate c = true ∧ (∀ i : Fin n, cap (hits c i.val) = (b.weight * p.demand i).get 1) ∧
    ∀ i ≥ n, hits c i = 0 := by
  split at e
  · rename_i on
    obtain ⟨rfl,ok⟩ := h on
    simp only [show lin.weight = 1 from rfl,Rig.om]
    exact ih e ok
  · cases e
    refine ⟨rfl,fun i => ?_,fun _ _ => rfl⟩
    cases b with
    | index => rfl
    | pass k => cases k <;> first | rfl | contradiction

theorem appE (b : Mode) (p q : Plan n) (c : Code) :
    emit (.app b p q) = some c ↔ ∃ u, emit p = some u ∧
      ∃ v, (if b.live then emit q else some .absent) = some v ∧ Code.app u v = c := by
  cases h : b.live <;> simp [emit,h,Option.bind_eq_some_iff]

theorem packE (b d : Mode) (p q : Plan n) (c : Code) :
    emit (.pack b d p q) = some c ↔ ∃ u, (if b.live then emit p else some .absent) = some u ∧
      ∃ v, (if d.live then emit q else some .absent) = some v ∧ Code.pair u v = c := by
  cases h : b.live <;> cases k : d.live <;> simp [emit,h,k,Option.bind_eq_some_iff]

theorem derive {n : Nat} {Γ : Ctx n} {t : Term n} {p : Plan n} {on : Bool}
    (h : Uses Γ on t p) {c : Code} (e : emit p = some c) (a : simple p) :
    gate c = true ∧ (∀ i : Fin n, cap (hits c i.val) = (p.demand i).get 1) ∧
    ∀ i ≥ n, hits c i = 0 := by
  induction h generalizing c with
  | skip | univ | pi | sigma => contradiction
  | @var _ _ i =>
    simp [emit] at e
    subst c
    refine ⟨rfl,fun j => ?_,fun k hk => ?_⟩
    · by_cases hi : j = i
      · subst j; simp [hits,Plan.demand,cap]; rfl
      · simp [hits,Plan.demand,hi,show j.val ≠ i.val from fun h => hi (Fin.ext h),cap]; rfl
    · simp [hits,show k ≠ i.val by omega]
  | lam _ fit _ ih =>
    simp [emit,Option.bind_eq_some_iff] at e
    obtain ⟨u,hu,rfl⟩ := e
    obtain ⟨k,r,o⟩ := ih hu a.2
    refine ⟨?_,fun i => r i.succ,fun i b => o (i+1) (by omega)⟩
    simp [gate,k]
    have liveCase := Bool.eq_false_or_eq_true (Mode.live (by exact ‹Mode›))
    rcases liveCase with live|off
    case inr => exact .inl off
    right
    rw [a.1 live] at fit
    exact once fit (r 0)
  | app _ _ _ _ l r =>
    obtain ⟨u,hu,v,hv,rfl⟩ := (appE _ _ _ _).mp e
    obtain ⟨gu,ru,ou⟩ := l hu a.1
    obtain ⟨gv,rv,ov⟩ := piece hv a.2 @r
    refine ⟨by simp [gate,gu,gv],fun i => ?_,fun i hi => ?_⟩
    · simp only [hits,capAdd,ru,rv,Plan.demand]; rfl
    · simp [hits,ou i hi,ov i hi]
  | pack _ _ _ l r =>
    obtain ⟨u,hu,v,hv,rfl⟩ := (packE _ _ _ _ _).mp e
    obtain ⟨gu,ru,ou⟩ := piece hu a.1 @l
    obtain ⟨gv,rv,ov⟩ := piece hv a.2 @r
    refine ⟨by simp [gate,gu,gv],fun i => ?_,fun i hi => ?_⟩
    · simp only [hits,capAdd,ru,rv,Plan.demand]; rfl
    · simp [hits,ou i hi,ov i hi]
  | split _ _ _ _ fa fb l r =>
    rcases a with ⟨rfl,rfl,x,y⟩
    simp [emit,Option.bind_eq_some_iff] at e
    obtain ⟨u,hu,v,hv,rfl⟩ := e
    obtain ⟨gu,ru,ou⟩ := l hu x
    obtain ⟨gv,rv,ov⟩ := r hv y
    have a0 := once fb (rv 0)
    have a1 := once fa (rv 1)
    refine ⟨?_,fun i => ?_,fun i hi => ?_⟩
    · change hits v 1 = 1 at a1
      simp [gate,gu,gv,a1,show hits v 0 = 1 from a0]
    · simp only [hits,capAdd,ru,Plan.demand]
      rw [show cap (hits v (i.val+2)) = _ from rv i.succ.succ]
      rfl
    · simp [hits,ou i hi,ov (i+2) (by omega)]
#print axioms derive

-- Input independent of the program, no cuts or occurrence counts.
inductive Inventory {m : Nat} : Scope → List Value → Cargo m → (Nat → Prop) → Prop where
  | nil : Inventory s [] .zero P
  | bind : Good (s 0) x a → (bag a ≠ [] → P 0) →
      Inventory (tailTy s) g f (fun i => P (i+1)) → Inventory s (x::g) (.pair a f) P

theorem allocate {s g P} {f : Cargo m} (h : Inventory s g f P)
    (d : Need) (use : ∀ i, P i → d i = 1) (out : ∀ i ≥ g.length, d i = 0) :
    Frame s g f d := by
  induction h generalizing d with
  | nil => exact .nil (fun i => out i (Nat.zero_le _))
  | bind ok pay _ ih =>
    exact .bind ok (fun k => use 0 (pay k))
      (ih (tail d) (fun i => use (i+1)) (fun i b => out (i+1) (by simp; omega)))

def charged (Γ : Ctx n) (i : Nat) := ∃ j : Fin n, i = j.val ∧ modes Γ j = lin

theorem checked {Γ : Ctx n} {t A : Term n} {p : Plan n} {s c a g} {f : Cargo m}
    (accept : Accepted Γ t A p) (subset : simple p) (emitOK : emit p = some c)
    (shape : Checks s c a) (len : List.length g = n) (env : Inventory s g f (charged Γ)) :
    ∃ v o, Audit f g c v o ∧ Good a v o ∧ (bag f).Perm (bag o) ∧
      ∃ k, ∀ j ≥ k, eval j g c = .ok v := by
  obtain ⟨guard,count,scope⟩ := derive accept.usage emitOK subset
  have frame := allocate env (hits c) (by
    rintro _ ⟨i,rfl,e⟩
    have b := accept.budget i
    rw [e] at b
    exact once b (count i)) (by rw [len]; exact scope)
  obtain ⟨_,_,audit,ok⟩ := Future.fundamental shape guard frame
  exact ⟨_,_,audit,ok,Obligation.transfer audit,(Obligation.run audit).eventually⟩

#print axioms checked
end Future
