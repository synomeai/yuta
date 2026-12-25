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

def arithmetic (w : World) : E Unit := do
  let a ← algebra w
  let n := a.num
  let k ← eqKey w n
  let eq := fun x y => fam k [x,y]
  let x := Expr.var 2
  let y := Expr.var 1
  let pre := eq (a.succ (.var 1)) (a.succ (.var 0))
  let g := [⟨lin,pre⟩, Binder.index n, Binder.index n]
  let prev ← symbol w "previous"
  let t := congruent k k n (app prev) (.var 0)
  let inject ← target w "injective"
  same inject (quantify g (eq x y))
  check w inject (closeLam g t)
  let sum := eq (a.add (.var 1) (.var 0)) a.zero
  let ctx := [⟨lin,sum⟩,⟨shared,n⟩,Binder.index n]
  let out := sigma lin lin (eq x a.zero) (lift 1 (eq y a.zero))
  let pair := fun (depth : Nat) => do
    let l := lift depth x
    let r := lift depth y
    let p ← asEquation w (lift (depth+1) sum) (.var 0)
    let (left,right) ← a.zeroParts l r p
    pure (pack (lift depth out) left.proof right.proof)
  let targetTy ← target w "decompose"
  same targetTy (quantify ctx out)
  reject "duplicated linear equation" "binder usage" (check w targetTy (closeLam ctx (← pair 0)))
  -- Reconstruct reusable equality by eliminating its only constructor once.
  let both := fun u v => sigma shared shared (eq u v) (lift 1 (eq u v))
  let motive := lam .many .index n (lam .many .index n
    (lam .many .index (eq (.var 1) (.var 0)) (both (.var 2) (.var 1))))
  let r := reflAt k (.var 0)
  let arm := lam .once .index n (pack (both (.var 0) (.var 0)) r r)
  let dup := elim k [[false]] motive [arm] (.var 0)
  check w targetTy (closeLam ctx (.split dup (lift 1 out) (← pair 2)))

-- A reflected bit can be presented as an ordinary dependent pair.
def reflection (w : World) : E Unit := do
  let bit := fam "$bit" []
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

  -- Use the actual public-style yuta statement as the expected type.
  let old ← snocGuard w
  let ty ← target w "guardResult"
  let (ctx,goal) := openPi ty
  let args := [Expr.var 2,.var 1,.var 0]
  let .sigma _ _ (.fam _ [b]) _ ← specialize old.expected args | throw "guard type"
  let q := apps forward [lift 2 b,.var 1]
  let result := pack (lift 2 goal) q (.var 0)
  check w ty (closeLam ctx (.split (apps old.term args) (lift 1 goal) result))
  -- A well-formed index need not be a callable linear implementation.
  for name in ["size","less"] do
    let t ← symbol w name
    let a ← typeAt w {} t
    reject name "binder usage" (Request.fill ⟨[],a⟩ w.d t)

def experiment : E Unit := do
  let spec := (include_str "../Examples/P1/FIFO.yuta").replace "  data(Ops,"
    "  use(Reasoning,number,Z,S); data(Ops,"
  let libs := ("Reasoning",include_str "../Examples/Boundary/Reasoning.yuta")::standard
  let proof := (include_str "../Examples/P1/Proof.yuta").replace "lemma(putTotal," "
    lemma(injective,args(indexArg(x,number),indexArg(y,number),p(same(S(x),S(y)))),
      same(x,y),auto);
    lemma(decompose,args(indexArg(x,number),reuseArg(y,number),p(same(plus(x,y),Z))),
      tensor(same(x,Z),same(y,Z)),auto);
    lemma(guardResult,args(indexArg(x,Page),xs(Seq),n(number)),
      tensor(existsOf(v,TruthBit,same(less(size(xs),n),v)),
             same(size(cat(xs,singleton(x))),S(size(xs)))),auto);
    lemma(putTotal,"
  let i ← readInput spec (include_str "../Examples/B63/Ring.yuta") proof libs
  let w ← build i
  for name in ["injective","decompose","guardResult"] do
    let (g,a) := openPi (← target w name)
    let .none ← Request.solve ⟨g,a⟩ w.d 5 | throw s!"auto now solves {name}"
  context "arithmetic" (arithmetic w)
  context "reflection" (reflection w)

#print axioms simulate
#print axioms anchored
#eval show IO Unit from do
  IO.ofExcept experiment
  IO.println "UK2 arithmetic, linear equality and two reflection directions passed"
end UKModel.Boundary
