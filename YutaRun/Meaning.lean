import YutaRun.Projection

namespace YutaRun.Meaning
open YutaCore YutaUsage

def live : Value → Bool
  | .absent => false
  | _ => true

-- Finite successful computations, independent of the VM depth limit.
inductive Runs : List Value → Code → Value → Prop where
  | slot : g[i]? = some x → live x = true → Runs g (.slot i) x
  | absent : Runs g .absent .absent
  | lam : Runs g (.lam b c) (.closure b c g)
  | app : Runs g f (.closure b c d) → Runs g a x → live x = b →
      Runs (x::d) c y → Runs g (.app f a) y
  | pair : Runs g a x → Runs g b y → Runs g (.pair a b) (.pair x y)
  | split : Runs g a (.pair x y) → Runs (y::x::g) b z → Runs g (.split a b) z

variable {g d : List Value} {c : Code} {v : Value}

theorem Runs.eventually (h : Runs g c v) : ∃ n, ∀ k ≥ n, eval k g c = .ok v := by
  induction h with
  | absent | lam => exact ⟨1,fun k hk => by cases k with | zero => omega | succ => rfl⟩
  | @slot _ _ x e l =>
    refine ⟨1,fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ => cases x <;> simp_all [pure,Except.pure,eval,live]
  | @app _ _ _ _ _ _ x _ _ _ l _ ih ia ib =>
    obtain ⟨m,f⟩ := ih
    obtain ⟨n,a⟩ := ia
    obtain ⟨o,b⟩ := ib
    refine ⟨m+n+o+1,fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      rw [eval,f k (by omega),a k (by omega),← l]
      specialize b k (by omega)
      revert b
      cases x <;> simp [live,bind,Except.bind]
  | pair _ _ ia ib | split _ _ ia ib =>
    obtain ⟨m,a⟩ := ia
    obtain ⟨n,b⟩ := ib
    refine ⟨m+n+1,fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k => simp [pure,Except.pure,bind,Except.bind,eval,a k (by omega),b k (by omega)]

theorem of_eval {k : Nat} (h : eval k g c = .ok v) : Runs g c v := by
  induction k generalizing g c v with
  | zero => contradiction
  | succ k ih =>
    cases c with
    | absent => cases h; exact .absent
    | lam => cases h; exact .lam
    | slot i =>
      cases e : g[i]? with
      | none => simp [eval,e] at h
      | some x => cases x <;> simp [pure,Except.pure,bind,Except.bind,eval,e] at h <;> subst v <;> exact .slot e rfl
    | pair a b =>
      cases l : eval k g a <;> cases r : eval k g b <;> simp [pure,Except.pure,bind,Except.bind,eval,l,r] at h
      subst v
      exact .pair (ih l) (ih r)
    | split a b =>
      cases l : eval k g a with
      | error => simp [bind,Except.bind,eval,l] at h
      | ok x =>
        cases x <;> simp [bind,Except.bind,eval,l] at h
        exact .split (ih l) (ih h)
    | app f a =>
      cases l : eval k g f with
      | error => simp [bind,Except.bind,eval,l] at h
      | ok fn =>
        cases fn with
        | closure b body env =>
          cases r : eval k g a with
          | error => simp [bind,Except.bind,eval,l,r] at h
          | ok x =>
            cases b <;> cases x <;> simp [bind,Except.bind,eval,l,r] at h <;>
              exact .app (ih l) (ih r) rfl (ih h)
        | _ => simp [bind,Except.bind,eval,l] at h

def read (g : List Value) (i : Nat) := g[i]?.getD .absent

-- A closure observes only the slots read under its binder.
inductive Related : Value → Value → Prop where
  | refl : Related x x
  | pair : Related x x' → Related y y' → Related (.pair x y) (.pair x' y')
  | lam {c : Code} {g d : List Value} : (∀ i, c.reads (i+1) = true → Related (read g i) (read d i)) →
      Related (.closure b c g) (.closure b c d)

theorem Related.symm (h : Related x y) : Related y x := by
  induction h with
  | refl => exact .refl
  | pair _ _ l r => exact .pair l r
  | lam _ ih => exact .lam ih

theorem Related.live_eq (h : Related x y) : live x = live y := by cases h <;> rfl

def Agree (g d : List Value) (c : Code) :=
  ∀ i, c.reads i = true → Related (read g i) (read d i)

theorem extend {x y : Value} (l : Related x y)
    (h : ∀ i, c.reads (i+1) = true → Related (read g i) (read d i)) :
    Agree (x::g) (y::d) c := by
  intro i hi
  cases i with
  | zero => exact l
  | succ i => exact h i hi

theorem read_ok {i : Nat} (l : live (read g i) = true) : Runs g (.slot i) (read g i) := by
  apply Runs.slot _ l
  unfold read at *
  cases e : g[i]? <;> simp [e,live] at *

theorem Runs.transfer (h : Runs g c v) (a : Agree g d c) :
    ∃ w, Runs d c w ∧ Related v w := by
  induction h generalizing d with
  | absent => exact ⟨_,.absent,.refl⟩
  | lam => exact ⟨_,.lam,.lam a⟩
  | @slot g i x e l =>
    have r := a i (by simp [Code.reads])
    rw [show read g i = x by simp [read,e]] at r
    exact ⟨_,read_ok (r.live_eq.symm.trans l),r⟩
  | app _ _ l _ f x body =>
    obtain ⟨_,hf,rf⟩ := f (d := d) fun i hi => a i (by simp [Code.reads,hi])
    obtain ⟨_,hx,rx⟩ := x (d := d) fun i hi => a i (by simp [Code.reads,hi])
    cases rf with
    | refl =>
      obtain ⟨_,hb,r⟩ := body (extend rx (fun _ _ => .refl))
      exact ⟨_,.app hf hx (rx.live_eq.symm.trans l) hb,r⟩
    | lam k =>
      obtain ⟨_,hb,r⟩ := body (extend rx k)
      exact ⟨_,.app hf hx (rx.live_eq.symm.trans l) hb,r⟩
  | pair _ _ x y =>
    obtain ⟨_,hx,rx⟩ := x (d := d) fun i hi => a i (by simp [Code.reads,hi])
    obtain ⟨_,hy,ry⟩ := y (d := d) fun i hi => a i (by simp [Code.reads,hi])
    exact ⟨_,.pair hx hy,.pair rx ry⟩
  | split _ _ x body =>
    obtain ⟨_,hx,rx⟩ := x (d := d) fun i hi => a i (by simp [Code.reads,hi])
    cases rx with
    | refl =>
      obtain ⟨_,hb,r⟩ := body (d := _::_::d) (extend .refl (by
        intro i hi
        cases i with
        | zero => exact .refl
        | succ i => exact a i (by simp [Code.reads,hi])))
      exact ⟨_,.split hx hb,r⟩
    | pair u v =>
      obtain ⟨_,hb,r⟩ := body (d := _::_::d) (extend v (by
        intro i hi
        cases i with
        | zero => exact u
        | succ i => exact a i (by simp [Code.reads,hi])))
      exact ⟨_,.split hx hb,r⟩

theorem bounded {p : Plan n} (h : emit p = some c) {i : Nat}
    (r : c.reads i = true) : i < n := by
  induction p generalizing c i with
  | missing => contradiction
  | var j =>
    cases h
    simp [Code.reads] at r
    exact r ▸ j.isLt
  | lam b p ih =>
    cases e : emit p <;> simp [emit,e] at h
    subst c
    have := ih e (i := i+1) r
    omega
  | app b f x l u =>
    cases a : emit f <;> cases z : b.live <;> cases d : emit x <;>
      simp [emit,a,z,d] at h
    all_goals subst c; simp [Code.reads] at r
    all_goals first | exact l a r | exact r.elim (l a) (u d)
  | pack b d x y l u =>
    cases a : emit x <;> cases e : emit y <;> cases z : b.live <;> cases w : d.live <;>
      simp [emit,a,e,z,w] at h
    all_goals subst c; simp [Code.reads] at r
    all_goals first | exact l a r | exact u e r | exact r.elim (l a) (u e)
  | split b d x y l u =>
    cases a : emit x <;> cases e : emit y <;> simp [emit,a,e] at h
    subst c
    simp [Code.reads] at r
    rcases r with r|r
    · exact l a r
    · have := u e r; omega

theorem Runs.tail {p : Plan n} (h : emit p = some c) (len : g.length = n)
    (x : Runs g c v) (extra : List Value) :
    ∃ w, Runs (g ++ extra) c w ∧ Related v w := by
  apply x.transfer
  intro i hi
  unfold read
  rw [List.getElem?_append_left (len.symm ▸ bounded h hi : i < g.length)]
  exact .refl

-- The observer can call returned functions, split pairs and use its own
-- private environment. It cannot inspect a closure's raw representation.
theorem Related.observe {x y : Value} (h : Related x y) (client : Code)
    (env : List Value) (o : Origin) (b : UInt8) :
    (∃ k, eval k (x::env) client = .ok (.atom o b)) ↔
    (∃ k, eval k (y::env) client = .ok (.atom o b)) := by
  suffices ∀ u w, Related u w → (∃ k, eval k (u::env) client = .ok (.atom o b)) →
      ∃ k, eval k (w::env) client = .ok (.atom o b) from
    ⟨this x y h,this y x h.symm⟩
  rintro u w r ⟨_,ev⟩
  obtain ⟨_,run,rel⟩ := (of_eval ev).transfer (d := w::env) (extend r (fun _ _ => .refl))
  cases rel
  obtain ⟨n,hn⟩ := run.eventually
  exact ⟨n,hn n (by omega)⟩

end YutaRun.Meaning
