import research.CSZ.UsageJoint

namespace UsageTrace
open YutaCore YutaUsage B20
variable {n m : Nat}

-- Forgetting order is harmless for all words exactly when transitions commute
-- under adjacent exchange (including failure). Test this criterion for swaps.
theorem swapCriterion {S : Type} (a : Rules n S) :
    (∀ i j b c s, (a i b s).bind (a j c) = (a j c s).bind (a i b)) ↔
    ∀ u v : Word n, ∀ i j b c s,
      execute a (u ++ (i,b)::(j,c)::v) s = execute a (u ++ (j,c)::(i,b)::v) s := by
  constructor
  · intro h u v i j b c s
    rw [appendRun,appendRun]
    cases execute a u s with
    | none => rfl
    | some t =>
      have two (x y : Fin n × Bool) :
          execute a (x::y::v) t = ((a x.1 x.2 t).bind (a y.1 y.2)).bind (execute a v) := by
        rw [consRun]
        cases a x.1 x.2 t with
        | none => rfl
        | some u => exact consRun a y v u
      simp only [Option.bind_some,two]
      exact congrArg (fun z => z.bind (execute a v)) (h i j b c t)
  · intro h i j b c s
    have e := h [] [] i j b c s
    have one (x : Fin n × Bool) : execute a [x] = a x.1 x.2 := by
      funext z
      rw [consRun]
      cases a x.1 x.2 z <;> rfl
    simpa only [List.nil_append,consRun,one] using e

-- Extension certificate: all new paths have a witness in the old semantics.
def Covered (extra : Word n → Prop) (old : Flow n) :=
  ∀ w, extra w → History old w

theorem extension (extra : Word n → Prop) (old : Flow n) (cover : Covered extra old)
    {s : Wiring n m} {r : Images n m} (images : ∀ i, History (r i) (s i))
    {g : Ctx n} {h : Ctx m} (fit : FitsAll g old) (safe : SafeImages g h r) :
    ∀ w, extra w → Budget h (record (plug s w)) :=
  fun _ a => (budgets h _).mp (preserve fit safe) _ (plugHistory (cover _ a) images)

-- Exactness of bounds for any nonempty restricted set of histories.
def inside (p : Word n → Prop) (b : Bounds n) :=
  ∀ w, p w → Below b.lo (record w) ∧ Below (record w) b.hi
theorem tight {p : Word n → Prop} (b : Bounds n) (ok : inside p b)
    (low : ∀ i c, ∃ w, p w ∧ (record w i).get c = (b.lo i).get c)
    (high : ∀ i c, ∃ w, p w ∧ (record w i).get c = (b.hi i).get c)
    (z : Bounds n) :
    inside p z ↔ Below z.lo b.lo ∧ Below b.hi z.hi := by
  constructor
  · intro e
    constructor
    · intro i c
      obtain ⟨w,a,h⟩ := low i c
      rw [← h]; exact (e w a).1 i c
    · intro i c
      obtain ⟨w,a,h⟩ := high i c
      rw [← h]; exact (e w a).2 i c
  · rintro ⟨l,u⟩ w a
    exact ⟨l.trans (ok w a).1,(ok w a).2.trans u⟩

namespace Cases
open ResourceAI.Protocol

def rule : Rules 2 State := fun i b s =>
  if b then step s (if i = 0 then .borrow 0 else .release 0) else some s
def loan : Word 2 := [(0,true),(1,true)]
def stale : Word 2 := [(1,true),(0,true)]
#guard execute rule loan ⟨0,false⟩ == some ⟨1,false⟩
#guard execute rule stale ⟨0,false⟩ == none
#guard execute rule loan ⟨1,false⟩ == none
example : record loan = record stale := by
  funext i
  apply Grade.ext
  exact (by decide : ∀ j : Fin 2, ∀ c : Fin 2, (record loan j).get c =
    (record stale j).get c) i

def effect : Rules 1 State := fun _ b s => execute rule (mask b loan) s
theorem safeMacro : Sim effect rule Eq (fun _ => loan) := by
  intro i b x y z e h
  subst y
  exact ⟨z,h,rfl⟩
theorem unsafeMacro : ¬ Sim effect rule Eq (fun _ => stale) := by
  intro h
  obtain ⟨_,e,_⟩ := h 0 true ⟨0,false⟩ _ ⟨1,false⟩ rfl rfl
  contradiction

-- Equal columns and equal static budgets do not imply protocol safety.
example : matrix (fun _ : Fin 1 => loan) = matrix (fun _ => stale) := by
  funext i j
  apply Grade.ext
  exact (by decide : ∀ u : Fin 2, ∀ c : Fin 2, (record loan u).get c =
    (record stale u).get c) i

-- The two paths each consume precisely one ticket after aliasing.
def altWire : Wiring 2 1 := fun _ => unit 0
example : History (replace aliasZ twice) (unit 0) := .left .use
example : ∀ w, History (replace aliasZ twice) w → actual w 0 = 1 := by
  intro w h
  cases h with
  | left t | right t => cases t; rfl
#guard (act (cols false aliasZ) (bound false twice) 0).get 1 == 0
#guard (act (cols true aliasZ) (bound true twice) 0).get 1 == Q.many

-- A closure captures a resource now but executes no slot load at construction.
def delay : Plan 1 := .lam (.pass .linear)
  (.pack (.pass .linear) (.pass .linear) (.var 1) (.var 0))
open YutaRun
#guard delay.reads 0
#guard (emit delay).isSome
#guard (match emit delay with
  | some c => match eval 1 [.atom .left 9] c with
    | .ok (.closure ..) => true
    | _ => false
  | _ => false)
end Cases
#print axioms UsageTrace.exact
#print axioms UsageTrace.optimal
#print axioms UsageTrace.planHistory
#print axioms UsageTrace.moduleJoint
#print axioms UsageTrace.constructorJoint
end UsageTrace

namespace UsageTrace
open OriginGrades
variable {S : Type}

-- One event, one phase. This characterizes the loss of count above two.
def iterate (t : S → S) : Nat → S → S
  | 0 => id
  | n+1 => fun s => t (iterate t n s)

theorem saturated (t : S → S) :
    (∃ summary : YutaUsage.Q → S → S, ∀ n, iterate t n = summary (cap n)) ↔
      ∀ s, t (t (t s)) = t (t s) := by
  constructor
  · rintro ⟨f,h⟩ s
    exact congrFun ((h 3).trans (h 2).symm) s
  · intro e
    refine ⟨fun q => iterate t (YutaUsage.rank q),?_⟩
    intro n
    match n with
    | 0 | 1 => rfl
    | n+2 =>
      change iterate t (n+2) = iterate t 2
      induction n with
      | zero => rfl
      | succ n ih =>
        funext s
        change t (iterate t (n+2) s) = t (t s)
        rw [ih]; exact e s

example : ¬ ∃ f : YutaUsage.Q → Nat → Nat, ∀ n, iterate Nat.succ n = f (cap n) := by
  rw [saturated]
  intro h
  have e := h 0
  contradiction

-- Adding ghost occurrences to two live occurrences changes no D-coordinate.
def twiceLive : Word 1 := [(0,true),(0,true)]
def extraGhost : Word 1 := [(0,true),(0,true),(0,false)]
def logicalCounter : Rules 1 Nat := fun _ _ n => some (n+1)
example : record twiceLive = record extraGhost ∧
    execute logicalCounter twiceLive 0 ≠ execute logicalCounter extraGhost 0 := by
  constructor
  · funext i; apply YutaUsage.Grade.ext
    exact (by decide : ∀ j : Fin 1, ∀ c : Fin 2,
      (record twiceLive j).get c = (record extraGhost j).get c) i
  · decide
end UsageTrace
