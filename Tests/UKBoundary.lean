import research.UK4.IncrementQuery
import research.UKModel.Unification

namespace UKModel.Boundary
open UK2 UK2.Expr UKModel.Lower YutaLang.Model

-- A statement about arbitrary deterministic machines, independent of code generation.
def run {A S : Type} (step : S → A → S) (s : S) (xs : List A) := xs.foldl step s

theorem simulate {A C S : Type} {f : C → A → C} {g : S → A → S} {R : C → S → Prop}
    (step : ∀ c s, R c s → ∀ a, R (f c a) (g s a))
    {c : C} {s : S} (init : R c s) (xs : List A) :
    R (run f c xs) (run g s xs) := by
  induction xs generalizing c s with
  | nil => exact init
  | cons a xs ih => exact ih (step c s init a)

-- Private representations may differ. The trace is the actual public result
-- of each step, and cannot be chosen by a proof-local decoder.
theorem traceAgreement {A C S Y : Type} {f : C → A → C} {g : S → A → S}
    {emit : C → A → Y} {expected : S → A → Y} {R : C → S → Prop}
    (step : ∀ c s, R c s → ∀ a, R (f c a) (g s a) ∧ emit c a = expected s a)
    {c : C} {s : S} (init : R c s) (xs : List A) (a : A) :
    emit (run f c xs) a = expected (run g s xs) a :=
  (step _ _ (simulate (f := f) (g := g)
    (fun u v h b => (step u v h b).1) init xs) a).2

-- A private decoder alone can hide a wrong public result even if bijective.
example : (∀ x : Bool, (!(!x)) = x) ∧ (∃ x : Bool, (!x) ≠ x) := by
  exact ⟨fun x => by cases x <;> rfl, false, by decide⟩

-- A final observation alone need not suffice as induction hypothesis.
example : ∃ (view : Nat → Nat) (next : Nat → Nat) (x y : Nat),
    view x = view y ∧ view (next x) ≠ view (next y) :=
  ⟨(· / 2),Nat.succ,0,1,by decide⟩

-- The receiver resolves the reference semantics. Both providers must
-- implement this deterministic relation at the supplied input.
open UK4.Increment in
theorem anchored {K V X Y : Type} (q : Q K V (X → Y → Prop))
    (receiver left right : Q.World K V)
    (hl : Q.Agrees left (q.run receiver).2) (hr : Q.Agrees right (q.run receiver).2)
    (det : ∀ x a b, (q.run receiver).1 x a → (q.run receiver).1 x b → a = b)
    (x : X) (a b : Y) (ha : (q.run left).1 x a) (hb : (q.run right).1 x b) :
    a = b := by
  rw [Q.same q receiver left hl] at ha
  rw [Q.same q receiver right hr] at hb
  exact det x a b ha hb

def check (w : World) (ty t : Expr) : E Unit := do
  discard <| UK35.solvePart w.d ⟨[],ty⟩ t
  discard <| replay w.d ty t 512

-- A proof file and the verifier exercise the same elaboration entry.
def replayLemma (i : Input) (w : World) (ps : Lemmas) (name : String) : E Part := do
  for cmd in i.evidence do
    if let .call "lemma" [.call n [],args,_,script] := cmd then
      if n == name then return (← generate w ps n args script).part
  throw "missing source lemma"

def arithmetic (i : Input) (w : World) : E Unit := do
  discard <| replayLemma i w [] "injective"
  let right ← replayLemma i w [] "rightZero"
  let ps := [("rightZero",right)]
  let pair ← replayLemma i w ps "decompose"
  let (ctx,out) := openPi pair.expected
  let [⟨_,pre⟩,_,_] := ctx | throw "arithmetic context"
  let p ← asEquation w (lift 1 pre) (.var 0)
  let args := [Expr.var 2,.var 1,.var 0]
  let r ← asEquation w (← specialize right.expected args) (apps right.term args)
  let l ← p.change r
  let bad := closeLam ctx (pack out l.proof r.proof)
  reject "duplicated linear equation" "binder usage" (check w pair.expected bad)

-- A reflected bit can be presented as an ordinary dependent pair.
def reflection (w : World) : E Unit := do
  let bit := fam "$bit" []
  -- The retired family exists only in this comparison experiment.
  let rows : List Row := [⟨[],[intro "$bit" 0 []]⟩,⟨[],[intro "$bit" 1 []]⟩]
  let w := {w with d := ← declareData w.d "$decision" ⟨[bit],rows⟩}
  let eq ← eqKey w bit
  let dec := fun b => fam "$decision" [b]
  let pair := fun b => sigma lin lin bit (fam eq [lift 1 b,.var 0])
  let toPair := lam .many .index bit (lam .many .index (dec (.var 0)) (pair (.var 1)))
  let cases := [0,1].map fun i =>
    let b := intro "$bit" i []
    pack (pair b) b (reflAt eq b)
  let g := [⟨lin,dec (.var 0)⟩,Binder.index bit]
  let forward := closeLam g (elim "$decision" [[],[]] toPair cases (.var 0))
  check w (quantify g (pair (.var 1))) forward
  let g := [⟨lin,pair (.var 0)⟩,Binder.index bit]
  let byBit := elim "$bit" [[],[]] (lam .many .index bit (dec (.var 0)))
    [intro "$decision" 0 [],intro "$decision" 1 []] (.var 1)
  let back := backward eq bit (dec (.var 0)) (.var 0) byBit
  check w (quantify g (dec (.var 1)))
    (closeLam g (.split (.var 0) (dec (.var 2)) back))

  -- A well-formed index need not be a callable linear implementation.
  for name in ["size","less"] do
    let t ← symbol w name
    let a ← typeAt w {} t
    reject name "binder usage" (Request.fill ⟨[],a⟩ w.d t)

def experiment : E Unit := do
  let i ← readInput (include_str "../Examples/P1/FIFO.yuta")
    (include_str "../Examples/B63/Ring.yuta") (include_str "../Examples/P1/Proof.yuta")
  let w ← build i
  for name in ["injective","decompose","joint"] do
    let (g,a) := openPi (← target w name)
    let .none ← Request.solve ⟨g,a⟩ w.d 5 | throw s!"auto now solves {name}"
  context "arithmetic" (arithmetic i w)
  discard <| replayLemma i w [] "joint"
  context "reflection" (reflection w)

#print axioms simulate
#print axioms traceAgreement
#print axioms anchored
#eval show IO Unit from do
  IO.ofExcept experiment
  IO.println "UK2 arithmetic, linear equality and two reflection directions passed"
end UKModel.Boundary
