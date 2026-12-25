import research.CSZ.UsageJoint

namespace UsageTrace.VM
open YutaCore YutaUsage YutaRun YutaRun.Meaning OriginGrades
variable {n : Nat} {g : List Value} {v : Value} {c : Code}

-- Reads performed in the current frame while constructing a value.
-- Lambda bodies have no current reads; app and split require new frames.
inductive Loads (g : List Value) : Code → Value → List Nat → Prop where
  | slot : g[i]? = some x → Meaning.live x = true → Loads g (.slot i) x [i]
  | absent : Loads g .absent .absent []
  | lam : Loads g (.lam b body) (.closure b body g) []
  | pair : Loads g a x l → Loads g b y r → Loads g (.pair a b) (.pair x y) (l++r)

theorem sound {log} (h : Loads g c v log) : Runs g c v := by
  induction h with
  | slot e l => exact .slot e l
  | absent => exact .absent
  | lam => exact .lam
  | pair _ _ l r => exact .pair l r

inductive Builds : Code → Prop where
  | slot : Builds (.slot i)
  | absent : Builds .absent
  | lam : Builds (.lam b body)
  | pair : Builds a → Builds b → Builds (.pair a b)

theorem complete (h : Builds c) (run : Runs g c v) : ∃ l, Loads g c v l := by
  induction h generalizing v with
  | slot => cases run with | slot a b => exact ⟨_,.slot a b⟩
  | absent => cases run; exact ⟨_,.absent⟩
  | lam => cases run; exact ⟨_,.lam⟩
  | pair _ _ l r =>
    cases run with
    | pair a b =>
      obtain ⟨_,x⟩ := l a
      obtain ⟨_,y⟩ := r b
      exact ⟨_,.pair x y⟩

def Limit (g : List Value) (c : Code) (i : Nat) (q : Q) :=
  ∀ v w, Loads g c v w → rank (cap (w.count i)) ≤ rank q

def field (b : Mode) (p : Plan n) := if b.live then emit p else some Code.absent
theorem fieldLimit (b : Mode) (p : Plan n) (i : Fin n)
    (ih : ∀ {c}, emit p = some c → Limit g c i.val ((p.demand i).get 1))
    (h : field b p = some c) : Limit g c i.val ((b.weight * p.demand i).get 1) := by
  unfold field at h
  split at h
  · rename_i on
    have posi := OriginGrades.live b
    rw [on] at posi
    have l : rank (1 : Q) ≤ rank (b.weight.get 1) := by
      generalize b.weight.get 1 = a at *
      cases a <;> first | decide | contradiction
    intro v w a
    exact Nat.le_trans (ih h v w a) (by
      have t := mulMono _ _ _ _ l (Nat.le_refl (rank ((p.demand i).get 1)))
      rw [Rig.om] at t
      exact t)
  · cases h
    intro v w a
    cases a
    exact Nat.zero_le _

theorem boundedLoads (p : Plan n) (i : Fin n) (h : emit p = some c) :
    Limit g c i.val ((p.demand i).get 1) := by
  induction p generalizing c with
  | missing => contradiction
  | var j =>
    cases h
    intro v w a
    cases a
    by_cases e : i=j
    · subst j; simp [Plan.demand]; exact Nat.le_refl _
    · have t : j.val ≠ i.val := fun b => e (Fin.ext b.symm)
      simp [Plan.demand,e,t]; exact Nat.zero_le _
  | lam b x ih =>
    cases hx : emit x <;> simp [emit,hx] at h
    subst c
    intro v w a; cases a; exact Nat.zero_le _
  | app b x y _ _ =>
    cases hx : emit x <;> cases hy : emit y <;> cases hb : b.live <;>
      simp [emit,hx,hy,hb] at h <;> subst c <;> intro v w a <;> cases a
  | split b d x y _ _ =>
    cases hx : emit x <;> cases hy : emit y <;>
      simp [emit,hx,hy] at h <;> subst c <;> intro v w a <;> cases a
  | pack b d x y l r =>
    simp only [emit] at h
    have hh : (do let u ← field b x; let z ← field d y; some (Code.pair u z)) = some c := by
      cases hb : b.live <;> cases hd : d.live <;> simpa [field,hb,hd] using h
    clear h
    have h := hh
    cases hx : field b x <;> cases hy : field d y <;> simp [hx,hy] at h
    subst c
    intro v w a
    cases a with
    | pair aa bb =>
      rw [List.count_append,capAdd]
      exact addMono _ _ _ _ (fieldLimit b x i (l i) hx _ _ aa)
        (fieldLimit d y i (r i) hy _ _ bb)
end UsageTrace.VM

namespace UsageTrace.VM
open YutaCore YutaUsage YutaRun YutaRun.Meaning OriginGrades

theorem evalBound {n : Nat} {p : Plan n} {c : Code} {g : List Value} {v : Value}
    {fuel : Nat} (a : emit p = some c) (b : Builds c) (e : eval fuel g c = .ok v) :
    ∃ log, Loads g c v log ∧ ∀ i : Fin n,
      min (log.count i.val) 2 ≤ rank ((p.demand i).get 1) := by
  obtain ⟨log,h⟩ := complete b (of_eval e)
  exact ⟨log,h,fun i => by rw [← capRank]; exact boundedLoads p i a _ _ h⟩

-- A checked closure can use a linear capture in its body and still do zero
-- slot loads when it is created. This refutes a per-call lower bound.
abbrev lin := Mode.pass .linear
def closedLater : Term 1 := .lam .once lin (.univ 1)
  (.pack (.sigma lin lin (.univ 1) (.univ 1)) (.var 1) (.var 0))
def delayedType : Term 1 := .pi .once lin (.univ 1)
  (.sigma lin lin (.univ 1) (.univ 1))
def delayed : Plan 1 := .lam lin (.pack lin lin (.var 1) (.var 0))
#guard (YutaCheck.check 16 (.bind .nil lin (.univ 1)) closedLater delayedType).toOption ==
  some delayed
example (g : List Value) :
    (delayed.demand 0).get 1 = 1 ∧
    ∃ c v, emit delayed = some c ∧ Loads g c v [] ∧ eval 1 g c = .ok v :=
  ⟨rfl,_,_,rfl,.lam,rfl⟩

#print axioms evalBound
end UsageTrace.VM
