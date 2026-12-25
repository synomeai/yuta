import research.B64Elim.Joint

namespace B64Elim
open UK0 InductiveReview YutaRun.Direct
variable {d : Decl} {A X T : Type}

def unwrap : {b : Bool} → Port d X (Tree d X) b → Tree d X
  | _, .keep t => t
  | _, .down t => t

theorem unwrapSupply (r : Route d) (j : Tag d) (k v : Kid d j → Tree d X) (i : Kid d j) :
    unwrap (supply r j k (fun i _ => v i) i) = if r j i then v i else k i := by
  have aux (b : Bool) (t u : Tree d X) :
      unwrap (choose t b (fun _ => u)) = if b then u else t := by cases b <;> rfl
  exact aux (r j i) (k i) (v i)

-- A typed method carries an arbitrary inductive proof and rebuilds the live tree.
-- The proof descends into every child. The runtime may choose any subset.
abbrev Step (P : Tree d A → Prop) :=
  ∀ j a k, (∀ i, P (k i)) → P (.roll j a k)

def rebuild (r : Route d) (e : A → X) (P : Tree d A → Prop) (step : Step P) :
    System d A X (Tree d X) where
  p := all true
  r := r
  M := fun t => { _v : Tree d X // P t }
  source := fun j a k ih =>
    ⟨.roll j (e ∘ a) (fun i => if r j i then (ih i rfl).val else eraseTree e (k i)),
      step j a k (fun i => (ih i rfl).property)⟩
  erase := e
  project := fun _ v => v.val
  code := fun j a ports => .roll j a (fun i => unwrap (ports i))

theorem rebuildLocal (r : Route d) (e : A → X) (P : Tree d A → Prop) (step : Step P)
    (w : X → T → Nat) : (rebuild r e P step).Local w (stock w) := by
  intro j a k ih
  dsimp only [System.branch, rebuild]
  simp only [unwrapSupply]
  constructor
  · trivial
  · intro id
    unfold stock
    rw [fold]
    apply congrArg (addRow j _)
    funext i
    by_cases h : r j i = true <;> simp only [h, ite_true] <;> rfl

theorem rebuildSafe (r : Route d) (e : A → X) (P : Tree d A → Prop) (step : Step P)
    (w : X → T → Nat) (t : Tree d A) :
    P t ∧ (rebuild r e P step).observed t = (rebuild r e P step).erased t ∧
      ∀ id, stock w ((rebuild r e P step).erased t) id = stock w (eraseTree e t) id := by
  let s := rebuild r e P step
  exact ⟨(eliminate s.p s.M s.source t).property, s.certify w (stock w) (rebuildLocal r e P step w) t⟩

-- One constructor, one resource with a hidden bit. Even this subfragment
-- distinguishes the independent obligations of the general theorem.
namespace Witness
def box : Decl := ⟨⟨true,[[.param]]⟩,rfl⟩
def tag : Tag box := ⟨0,by decide⟩
def pos : Data box tag := ⟨⟨0,by decide⟩,rfl⟩
def only (j : Tag box) : Data box j := by
  have e : j = tag := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
  exact e.symm ▸ pos

def sample (id secret : Bool) : Tree box (Bool × Bool) :=
  .roll tag (fun _ => (id,secret)) (fun i => by
    have h := i.property
    have e : i.val = pos.val := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.val.isLt))
    rw [e] at h
    contradiction)

def weight (x id : Bool) : Nat := if x == id then 1 else 0
def count (v : Bool × Bool) := weight v.1

def model (leak swap : Bool) : System box (Bool × Bool) Bool (Bool × Bool) where
  p := all false
  r := all false
  M := fun _ => Bool × Bool
  source := fun j a _ _ =>
    let x := a (only j)
    (if swap then !x.1 else x.1, leak && x.2)
  erase := Prod.fst
  project := fun _ v => v
  code := fun j a _ => (if swap then !(a (only j)) else a (only j),false)

theorem hiddenLeak : (model true false).Balanced weight count ∧
    ¬ (model true false).Commutes := by
  constructor
  · apply ((model true false).balanceIff weight count).mpr
    rintro ⟨j,a,k⟩ id
    have e : j = tag := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    subst j
    rfl
  · intro h
    have bad := (model true false).independent h
      (t := sample false true) (u := sample false false) rfl
    exact Bool.noConfusion (congrArg Prod.snd bad)

theorem wrongResource : (model false true).Commutes ∧
    ¬ (model false true).Balanced weight count := by
  constructor
  · intro j a k; rfl
  · intro h
    have bad := ((model false true).balanceIff weight count).mp h (sample false false) false
    exact Nat.noConfusion bad

-- Conservation of every identity at the boundary still cannot detect a
-- duplicated internal use followed by discarding the duplicate.
def doubleUse (x : Bool) := if x then x else x
theorem sameResult : ∀ x, doubleUse x = x := by intro x; cases x <;> rfl
theorem rejectedDuplicate : ¬ YutaUsage.Fits (.pass .linear) (1+1) := by decide

end Witness
end B64Elim

namespace B64Elim.Slots
open YutaCore YutaUsage
abbrev lin : Mode := .pass .linear
abbrev ghost : Mode := .pass .erased

-- D : U0, M : D → U0, x : D, ih : M x. This tests the branch
-- interface; supplying a well-founded IH is a separate premise.
def ctx (x ih : Mode) : Ctx 4 :=
  .bind (.bind (.bind (.bind .nil .index (.univ 0)) .index
    (.pi .many .index (.var 0) (.univ 0))) x (.var 1)) ih (.app (.var 1) (.var 0))
def result (x ih : Mode) : Term 4 :=
  .sigma x ih (.var 3) (.app (.var 3) (.var 0))
def pairTerm (x ih : Mode) : Term 4 :=
  .pack (result x ih) (.var 1) (.var 0)
def test (x ih a b : Mode) :=
  YutaCheck.check 64 (ctx x ih) (pairTerm a b) (result a b)

theorem keepWithProof : test lin ghost lin ghost = .ok (.pack lin ghost (.var 1) (.var 0)) := rfl
theorem descend : test .index lin .index lin = .ok (.pack .index lin .missing (.var 0)) := rfl
theorem noOriginal : test .index lin lin lin = .error (.rejected .budget) := rfl
theorem noLeak : test lin ghost lin lin = .error (.rejected .budget) := rfl
theorem noDrop : YutaCheck.check 64 (ctx lin ghost) (.var 1) (.var 3) =
    .error (.rejected .budget) := rfl
theorem keepOnly : YutaCheck.check 64 (ctx lin .index) (.var 1) (.var 3) = .ok (.var 1) := rfl

-- Branch checking alone accepts two independently provided linear
-- inputs. The parent must not fabricate that interface from one child.
theorem overgrant : test lin lin lin lin = .ok (.pack lin lin (.var 1) (.var 0)) ∧
    ¬ Fits lin (lin.weight + lin.weight) := by exact ⟨rfl,by decide⟩

-- One live child, one optional result. An erased IH in this fragment
-- must be proved using the child as an index, with no consuming descent.
inductive ResultMode where
  | absent | evidence | runtime
  deriving DecidableEq

def ResultMode.slot : ResultMode → Mode
  | .absent => .index
  | .evidence => ghost
  | .runtime => lin

def childMode (keep : Bool) : Mode := if keep then lin else .index
def cost (m : ResultMode) : D := if m.slot.live then 1 else 0

theorem exactlyThree (keep : Bool) (m : ResultMode) :
    Fits lin ((childMode keep).weight + cost m) ↔
      (keep = true ∧ m = .absent) ∨ (keep = true ∧ m = .evidence) ∨
      (keep = false ∧ m = .runtime) := by
  cases keep <;> cases m <;> decide

-- Forgetting a consuming proof does not convert it to a free index.
theorem notFree : ¬ Fits lin (lin.weight + ghost.weight) := by decide

end B64Elim.Slots

namespace B64Elim.Slots
open YutaCore YutaUsage
-- D, M, prove : (x : D) → M x, x. Test the actual call that creates
-- the erased evidence. The receiving branch alone cannot check its origin.
def producer (arg : Mode) : Ctx 4 :=
  .bind (.bind (.bind (.bind .nil .index (.univ 0)) .index
    (.pi .many .index (.var 0) (.univ 0))) (.pass .ghostReuse)
    (.pi .many arg (.var 1) (.app (.var 1) (.var 0)))) lin (.var 2)
def attach (arg : Mode) :=
  let ty : Term 4 := .sigma lin ghost (.var 3) (.app (.var 3) (.var 0))
  YutaCheck.check 64 (producer arg) (.pack ty (.var 0) (.app (.var 1) (.var 0))) ty
def attachment : Plan 4 := .pack lin ghost (.var 0) (.app .index (.var 1) .missing)

theorem indexProof : attach .index = .ok attachment := rfl
theorem consumingProof :
    attach lin = .error (.rejected .budget) ∧ attach ghost = .error (.rejected .budget) :=
  ⟨rfl,rfl⟩

theorem proofErased : YutaRun.emit attachment = some (.pair (.slot 0) .absent) := rfl

theorem proofNotExecuted (src : YutaRun.Origin) (x : UInt8) (env : List YutaRun.Value) :
    YutaRun.eval 2 (.atom src x :: env) (.pair (.slot 0) .absent) =
      .ok (.pair (.atom src x) .absent) := rfl

end B64Elim.Slots

-- An unreachable hypothesis separates the compositional test from the
-- exact, reachable condition: every recursive call returns false, yet
-- the type of its result also admits true.
namespace B64Elim.Reach
open UK0 InductiveReview YutaRun.Direct Tests.Direct
def stepValue (j : Tag natD) (args : ∀ _ : Kid natD j, Port natD Unit Bool true) : Bool :=
  if h : j = s then
    let i : Kid natD j := h.symm ▸ (⟨⟨0,by decide⟩,rfl⟩ : Kid natD s)
    match args i with | .down b => b
  else false

def constant : System natD Unit Unit Bool where
  p := all true
  r := all true
  M := fun _ => Bool
  source := fun _ _ _ _ => false
  project := fun _ b => b
  erase := id
  code := fun j _ ports => stepValue j ports

def zeroTree : Tree natD Unit :=
  .roll z (fun _ => ()) (fun i => nomatch i.val)

theorem reachable : constant.Commutes := by
  intro j a k
  have fixed (t : Tree natD Unit) : constant.observed t = false := by cases t; rfl
  simp only [fixed]
  by_cases h : j = s
  · subst j; rfl
  · simp [System.branch,constant,stepValue,h]

theorem tooStrong : ¬ constant.Local (fun _ (_ : Unit) => 0) (fun _ _ => 0) := by
  intro h
  have bad := (h s (fun _ => ()) (fun _ => zeroTree) (fun _ => true)).1
  exact Bool.noConfusion bad
end B64Elim.Reach

namespace B64Elim.Reach
open InductiveReview YutaRun.Direct Tests.Direct

theorem exactButNotLocal :
    (∀ t, constant.observed t = constant.erased t ∧ ∀ id : Unit,
      (0 : Nat) = constant.input (fun _ _ => 0) t id) ∧
    ¬ constant.Local (fun _ (_ : Unit) => 0) (fun _ _ => 0) := by
  refine ⟨fun t => ⟨constant.eraseIff.mp reachable t,?_⟩,tooStrong⟩
  intro id
  induction t with
  | roll j a k ih =>
    have hj : j = z ∨ j = s := by
      have h : j.val < 2 := j.isLt
      change j = ⟨0,_⟩ ∨ j = ⟨1,_⟩
      apply Or.imp Fin.ext Fin.ext
      change j.val = 0 ∨ j.val = 1
      omega
    rcases hj with rfl | rfl
    · rfl
    · exact ih ⟨⟨0,by decide⟩,rfl⟩
end B64Elim.Reach
