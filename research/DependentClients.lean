import research.ErasureClients

/-! A one-variable dependent fragment. Input x : Vec Bool n, append
adds indices, and ghost checks its argument but returns an empty vector.
The index n and the input are substituted together. No use grades in typing.
Resource checks are a separate experiment on well-typed substitutions. -/
namespace Yuta.ResourceClients.Dependent
open Erasure

inductive Term where
  | x
  | nil
  | bit (b : Bool)
  | cat (a b : Term)
  | ghost (a : Term)

inductive Ix where
  | input
  | lit (k : Nat)
  | plus (i j : Ix)

def size (n : Nat) : Ix → Nat
  | .input => n
  | .lit k => k
  | .plus i j => size n i + size n j

def index : Term → Ix
  | .x => .input
  | .nil | .ghost _ => .lit 0
  | .bit _ => .lit 1
  | .cat a b => .plus (index a) (index b)

def replace (u : Term) : Term → Term
  | .x => u
  | .nil => .nil
  | .bit b => .bit b
  | .cat a b => .cat (replace u a) (replace u b)
  | .ghost a => .ghost (replace u a)

def inst (i : Ix) : Ix → Ix
  | .input => i
  | .lit k => .lit k
  | .plus j k => .plus (inst i j) (inst i k)

/-- Typing up to extensional equality of length indices. -/
def Has (t : Term) (i : Ix) := ∀ n, size n (index t) = size n i

theorem indexed (u t : Term) : index (replace u t) = inst (index u) (index t) := by
  induction t <;> simp_all [index,replace,inst]

theorem sizeInst (n : Nat) (i j : Ix) :
    size n (inst i j) = size (size n i) j := by
  induction j <;> simp_all [inst,size]

theorem typedSubst {u t : Term} {i j : Ix} (p : Has u i) (q : Has t j) :
    Has (replace u t) (inst i j) := by
  intro n
  rw [indexed,sizeInst,sizeInst,p n,q]

def compile : Term → Term
  | .cat a b => .cat (compile a) (compile b)
  | .ghost _ => .nil
  | t => t

def output (xs : List Bool) : Term → List Bool
  | .x => xs
  | .nil => []
  | .bit b => [b]
  | .cat a b => output xs a ++ output xs b
  | .ghost a => (output xs a).take 0

theorem lengthOK (xs : List Bool) (t : Term) :
    (output xs t).length = size xs.length (index t) := by
  induction t <;> simp_all [output,size,index]

def interpret {n : Nat} (xs : Vector Bool n) {t : Term} {i : Ix} (h : Has t i) :
    Vector Bool (size n i) :=
  ⟨(output xs.toList t).toArray,by simp [lengthOK,h n]⟩

theorem compileOK (t : Term) :
    index (compile t) = index t ∧ ∀ xs, output xs (compile t) = output xs t := by
  induction t <;> simp_all [index,compile,output]

theorem commute (u t : Term) :
    compile (replace u t) = replace (compile u) (compile t) := by
  induction t <;> simp_all [compile,replace]

theorem semanticSubst (xs : List Bool) (u t : Term) :
    output xs (replace u t) = output (output xs u) t := by
  induction t <;> simp_all [output,replace]

/-- A token is required for each access to the supplied argument.
Ghost visits the argument here. In compiled code that visit disappears. -/
def spend : Term → Nat → Option Nat
  | .x, n => match n with | 0 => none | k+1 => some k
  | .nil, n | .bit _, n => some n
  | .cat a b, n => (spend a n).bind (spend b)
  | .ghost a, n => spend a n

def cost : Term → Nat
  | .x => 1
  | .nil | .bit _ => 0
  | .cat a b => cost a + cost b
  | .ghost a => cost a

theorem balance (t : Term) (n m : Nat) :
    spend t n = some m ↔ n = cost t + m := by
  induction t generalizing n m with
  | x => cases n <;> simp [spend,cost] <;> omega
  | cat a b ha hb =>
    rw [spend,cost,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨k,p,q⟩
      have := (ha n k).mp p
      have := (hb k m).mp q
      omega
    · intro h
      refine ⟨cost b + m,?_,(hb _ _).mpr rfl⟩
      -- The left induction hypothesis is needed at a different remainder.
      exact (ha _ _).mpr (by omega)
  | _ => simp_all [spend,cost]

def passes (t : Term) := ∃ m, spend t 1 = some m

theorem passesIff (t : Term) : passes t ↔ cost t ≤ 1 := by
  simp only [passes,balance]
  exact ⟨fun ⟨m,h⟩ => by omega,fun h => ⟨1-cost t,by omega⟩⟩

theorem substCost (u t : Term) : cost (replace u t) = cost t * cost u := by
  induction t <;> simp_all [cost,replace,Nat.add_mul]

theorem fewer (t : Term) : cost (compile t) ≤ cost t := by
  induction t <;> simp_all [compile,cost] <;> omega

def use (t : Term) : Use := ⟨cost t,cost (compile t),fewer t⟩

/-- Identical result and type, distinct input access obligations.
The ghost demand is invisible even after arbitrary substitution. -/
theorem invisible :
    let g := Term.ghost (.cat .x .x)
    (∀ u, compile (replace u g) = compile (replace u .nil) ∧
      index (replace u g) = index (replace u .nil) ∧
      ∀ xs, output xs (replace u g) = output xs (replace u .nil)) ∧
    ¬ passes g ∧ passes .nil := by
  simp [compile,replace,index,output,passesIff,cost]

/-- Even a fixed dependent result type and identical values do not
determine live use. Specialize the input to vectors of length zero. -/
theorem sameInput :
    let a := Term.cat .x .x
    let b := Term.ghost a
    output [] a = output [] b ∧ size 0 (index a) = size 0 (index b) ∧
    cost a = cost b ∧ ¬ passes (compile a) ∧ passes (compile b) := by
  simp [output,index,size,passesIff,compile,cost]

def many : Nat → Term
  | 0 => .nil
  | n+1 => .cat .x (many n)

theorem manyCost (n : Nat) : cost (many n) = n ∧ compile (many n) = many n := by
  induction n <;> simp_all [cost,compile,many,Nat.add_comm]

def witness (a : Use) := Term.cat (many a.live) (.ghost (many (a.total - a.live)))

theorem realize (a : Use) : use (witness a) = a := by
  cases a with
  | mk l r h =>
    simp [use,witness,cost,compile,(manyCost _).1,(manyCost _).2]
    omega

/-- Actual program contexts, including substitution in either position. -/
inductive Test where
  | hole
  | append (t : Term) (c : Test)
  | outer (t : Term) (c : Test)
  | inner (u : Term) (c : Test)
  | hide (c : Test)

def fill (arg : Term) : Test → Term
  | .hole => arg
  | .append t c => .cat t (fill arg c)
  | .outer t c => replace (fill arg c) t
  | .inner u c => replace u (fill arg c)
  | .hide c => .ghost (fill arg c)

def abstractTest : Test → Context
  | .hole => .hole
  | .append t c => .plus (use t) (abstractTest c)
  | .outer t c | .inner t c => .scale (use t) (abstractTest c)
  | .hide c => .hide (abstractTest c)

theorem multiply (u t : Term) : use (replace u t) = mul (use t) (use u) := by
  simp [use,mul,commute,substCost]

theorem simulate (arg : Term) (c : Test) :
    use (fill arg c) = eval (use arg) (abstractTest c) := by
  induction c with
  | hole => rfl
  | append t c ih => rw [fill,abstractTest,eval,← ih]; rfl
  | hide c ih => rw [fill,abstractTest,eval,← ih]; rfl
  | outer t c ih => rw [fill,abstractTest,eval,← ih,multiply]
  | inner t c ih =>
    rw [fill,abstractTest,eval,← ih,multiply]
    simp [mul,Nat.mul_comm]

def concrete : Context → Test
  | .hole => .hole
  | .plus a c => .append (witness a) (concrete c)
  | .scale a c => .outer (witness a) (concrete c)
  | .hide c => .hide (concrete c)

theorem complete (c : Context) : abstractTest (concrete c) = c := by
  induction c <;> simp_all [abstractTest,concrete,realize]

/-- A single source safety observer, closed under compilation and
composition. There is no separate live-budget predicate in these laws. -/
structure Preserves (R : Term → Term → Prop) : Prop where
  check : ∀ a b, R a b → (passes a ↔ passes b)
  lower : ∀ a b, R a b → R (compile a) (compile b)
  append : ∀ a b, R a b → ∀ t, R (.cat t a) (.cat t b)

def Same (a b : Term) := both 1 1 (use a) = both 1 1 (use b)

theorem distinguish (a b : Term) (h : passes a ↔ passes b)
    (k : passes (.cat .x a) ↔ passes (.cat .x b)) :
    cap 1 (cost a) = cap 1 (cost b) := by
  simp only [passesIff,cost] at h k
  simp only [Fin.ext_iff,cap]
  omega

/-- Necessity only needs adding one access and allowing the same
observer to run again after compilation. -/
theorem necessary {R : Term → Term → Prop} (h : Preserves R)
    {a b : Term} (e : R a b) : Same a b := by
  have test (s t : Term) (p : R s t) :=
    distinguish s t (h.check s t p) (h.check _ _ (h.append _ _ p .x))
  exact Prod.ext (test _ _ e) (test _ _ (h.lower _ _ e))

theorem twice (t : Term) : compile (compile t) = compile t := by
  induction t <;> simp_all [compile]

theorem stable : Preserves Same where
  check a b e := by
    rw [passesIff,passesIff]
    exact ((separateExact ..).mpr e .hole).1
  lower a b e := by
    simp only [Same,both,use,Prod.mk.injEq,twice] at *
    exact ⟨e.2,e.2⟩
  append a b e t := by
    simp only [Same,both,use,Prod.mk.injEq,compile,cost] at *
    simp only [Fin.ext_iff,cap] at *
    omega

/-- Every compound test is still a program context. -/
def nest (c : Test) : Test → Test
  | .hole => c
  | .append t d => .append t (nest c d)
  | .outer t d => .outer t (nest c d)
  | .inner t d => .inner t (nest c d)
  | .hide d => .hide (nest c d)

theorem nested (a : Term) (c d : Test) : fill a (nest c d) = fill (fill a c) d := by
  induction d <;> simp_all [nest,fill]

/-- The operational tests exactly recover the abstract comparisons. -/
theorem operational (a b : Term) :
    (∀ c, (passes (fill a c) ↔ passes (fill b c)) ∧
      (passes (compile (fill a c)) ↔ passes (compile (fill b c)))) ↔ Same a b := by
  constructor
  · intro h
    apply (separateExact ..).mp
    intro c
    have p := h (concrete c)
    simp only [passesIff] at p
    rw [← complete c,← simulate,← simulate]
    exact p
  · intro h c
    have p := (separateExact ..).mpr h (abstractTest c)
    rw [← simulate,← simulate] at p
    simp only [passesIff]
    exact p

/-- Sufficiency includes substitutions into either argument. -/
theorem congruent {a b : Term} (h : Same a b) (c : Test) :
    Same (fill a c) (fill b c) := by
  apply (operational ..).mp
  intro d
  simpa only [nested] using (operational ..).mpr h (nest c d)

/-- When source and target must pass together, the source hides
all extra target failures. This is strictly weaker than Preserves. -/
def pipeline (t : Term) := passes t ∧ passes (compile t)

theorem pipelineIff (t : Term) : pipeline t ↔ passes t := by
  simp only [pipeline,passesIff]
  exact and_iff_left_of_imp (fun h => Nat.le_trans (fewer t) h)

theorem pipelineExact (a b : Term) :
    (∀ c, pipeline (fill a c) ↔ pipeline (fill b c)) ↔
      cap 1 (cost a) = cap 1 (cost b) := by
  simp only [pipelineIff]
  refine ⟨fun h => distinguish _ _ (h .hole) (h (.append .x .hole)),?_⟩
  intro h c
  have q := scalar _ _ _ h (project false (abstractTest c))
  change run (use a).total _ ≤ 1 ↔ run (use b).total _ ≤ 1 at q
  rw [← (channels _ _).1,← (channels _ _).1,← simulate,← simulate] at q
  rw [passesIff,passesIff]
  exact q

theorem lostAfterCompile :
    let a := Term.cat .x .x
    let b := Term.ghost a
    (∀ c, pipeline (fill a c) ↔ pipeline (fill b c)) ∧
      ¬ passes (compile a) ∧ passes (compile b) :=
  ⟨(pipelineExact ..).mpr rfl,sameInput.2.2.2⟩

/-- Any code satisfying the three abstract laws must distinguish
every triangular representative, even though the source terms were
never annotated with a grade. -/
theorem lowerBound {B : Type} (code : Term → B)
    (p : Preserves (fun a b => code a = code b))
    (i j : Triangle 1)
    (e : code (witness (sample i)) = code (witness (sample j))) : i = j := by
  have h := necessary p e
  simp only [Same,realize] at h
  have q : encode 1 (sample i) = encode 1 (sample j) := Subtype.ext h
  rwa [onto,onto] at q

/-- If only erased executions are checked, no client can recover
the demand of an erased argument, even through substitution. -/
theorem targetOnly :
    let g := Term.ghost (.cat .x .x)
    (∀ c, compile (fill g c) = compile (fill .nil c)) ∧ ¬ Same g .nil := by
  constructor
  · intro c
    induction c <;> simp_all [fill,compile,commute]
  · intro h
    exact invisible.2.1 ((stable.check _ _ h).mpr invisible.2.2)

end Yuta.ResourceClients.Dependent
