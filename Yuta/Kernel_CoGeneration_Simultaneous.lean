import Yuta.Kernel_CoGeneration_Ports

/-! A small indexed graph of inductive-inductive formation and recursive
interpretation. A world carries its decoding. Only generated worlds and
families have formation derivations. The raw machine has neither. -/
namespace CoGeneration.Simultaneous

inductive Code where
  | num
  | vec (n : Nat)
deriving DecidableEq

def El : Code → Type
  | .num => Nat
  | .vec n => Vector Bool n

inductive Value where
  | num (n : Nat)
  | vec (xs : List Bool)
deriving DecidableEq

def pack : (a : Code) → El a → Value
  | .num, n => .num n
  | .vec _, xs => .vec xs.toList

def tag : Value → Code
  | .num _ => .num
  | .vec xs => .vec xs.length

theorem tagged (a : Code) (x : El a) : tag (pack a x) = a := by
  cases a with
  | num => rfl
  | vec n => change Vector Bool n at x; simp [pack,tag]

abbrev Trace := List Nat
abbrev Store := List Value

structure World where
  Env : Type
  read : Env → Store

abbrev Fam (g : World) := g.Env → Code
abbrev Demand (g : World) := g.Env → Trace
abbrev SectionOf {g : World} (a : Fam g) := ∀ d, El (a d)
def nil : World := ⟨Unit,fun _ => []⟩
def ext (g : World) (a : Fam g) : World :=
  ⟨Sigma (fun d => El (a d)),fun z => pack _ z.2 :: g.read z.1⟩
abbrev N (g : World) : Fam g := fun _ => .num
abbrev zero (g : World) : Demand g := fun _ => []

inductive Raw where
  | top
  | wk (x : Raw)
  | lit (n : Nat)
  | add (x y : Raw)
  | fill (x : Raw)
  | len (x : Raw)
  | bind (x y : Raw)
  | request (port : Nat) (count : Raw)
  | seq (x y : Raw)
deriving DecidableEq

/- No conversion, primitive substitution, or context whose entries are
arbitrary Lean families. The semantics of a generated numeral term can
index both the next type and the next request. -/
mutual
  inductive Con : World → Type 1 where
    | empty : Con nil
    | snoc {g a} (t : Ty g a) : Con (ext g a)

  inductive Ty : (g : World) → Fam g → Type 1 where
    | num {g} (c : Con g) : Ty g (N g)
    | vec {g x v r} (n : Tm g x (N g) v r) : Ty g (fun d => .vec (v d))

  inductive Tm : (g : World) → Raw → (a : Fam g) → SectionOf a → Demand g → Type 1 where
    | top {g a} (t : Ty g a) : Tm (ext g a) .top (fun z => a z.1) (fun z => z.2) (zero _)
    | wk {g a x b v r} (t : Ty g a) (u : Tm g x b v r) :
        Tm (ext g a) (.wk x) (fun z => b z.1) (fun z => v z.1) (fun z => r z.1)
    | lit {g} (c : Con g) (n : Nat) : Tm g (.lit n) (N g) (fun _ => n) (zero g)
    | add {g x y v w r s} (t : Tm g x (N g) v r) (u : Tm g y (N g) w s) :
        Tm g (.add x y) (N g) (fun d => Nat.add (v d) (w d)) (fun d => r d ++ s d)
    | fill {g x v r} (t : Tm g x (N g) v r) :
        Tm g (.fill x) (fun d => .vec (v d)) (fun d => Vector.replicate (v d) true) r
    | len {g x n v r} (t : Tm g x (fun d => .vec (n d)) v r) :
        Tm g (.len x) (N g) n r
    | bind {g x y a b v w r s} (t : Tm g x a v r) (u : Tm (ext g a) y b w s) :
        Tm g (.bind x y) (fun d => b ⟨d,v d⟩) (fun d => w ⟨d,v d⟩)
          (fun d => r d ++ s ⟨d,v d⟩)
    | spend {g x y a v r s} (p : Plan g x r) (t : Tm g y a v s) :
        Tm g (.seq x y) a v (fun d => r d ++ s d)

  inductive Plan : (g : World) → Raw → Demand g → Type 1 where
    | ask {g x v r} (j : Nat) (n : Tm g x (N g) v r) :
        Plan g (.request j x) (fun d => r d ++ List.replicate (v d) j)
    | both {g x y r s} (p : Plan g x r) (q : Plan g y s) :
        Plan g (.seq x y) (fun d => r d ++ s d)
end

def Tm.ctx {g x a v r} : Tm g x a v r → Con g
  | .top t | .wk t _ => .snoc t
  | .lit c _ => c
  | .add t _ | .fill t | .len t | .bind t _ | .spend _ t => Tm.ctx t

def Ty.ctx {g a} : Ty g a → Con g
  | .num c => c
  | .vec t => t.ctx

/- Interpret the generated context of a derivation without first
materializing it. Layout and universe decoding share this traversal. -/
section
variable {P : World → Type 1} (empty : P nil)
  (snoc : ∀ {g a}, P g → Ty g a → P (ext g a))

mutual
  def Con.foldCtx {g} : Con g → P g
    | .empty => empty
    | .snoc t => snoc (Ty.foldCtx t) t
  def Ty.foldCtx {g a} : Ty g a → P g
    | .num c => Con.foldCtx c
    | .vec t => Tm.foldCtx t
  def Tm.foldCtx {g x a v r} : Tm g x a v r → P g
    | .top t | .wk t _ => snoc (Ty.foldCtx t) t
    | .lit c _ => Con.foldCtx c
    | .add t _ | .fill t | .len t | .bind t _ | .spend _ t => Tm.foldCtx t
end
end

def Plan.ctx {g x r} : Plan g x r → Con g
  | .ask _ n => n.ctx
  | .both p _ => p.ctx

/-- Type weakening and instantiation are derived, not formation rules. -/
def Ty.wk {g : World} {a : Fam g} {b : Fam g} (t : Ty g a) : Ty g b → Ty (ext g a) (fun z => b z.1)
  | .num _ => .num (.snoc t)
  | .vec n => .vec (.wk t n)

def Ty.inst {g : World} {a : Fam g} {x v r} {b : Fam (ext g a)} (t : Tm g x a v r) :
    Ty (ext g a) b → Ty g (fun d => b ⟨d,v d⟩)
  | .num _ => .num t.ctx
  | .vec n => .vec (.bind t n)

def Tm.typeOf {g x a v r} : Tm g x a v r → Ty g a
  | .top t => t.wk t
  | .wk t u => t.wk u.typeOf
  | .lit c _ => .num c
  | .add t _ => .num t.ctx
  | .fill t => .vec t
  | .len t => .num t.ctx
  | .bind t u => .inst t u.typeOf
  | .spend _ t => t.typeOf

def run : Raw → Store → Option (Value × Trace)
  | .top, d => d.head?.map fun v => (v,[])
  | .wk t, d => run t d.tail
  | .lit n, _ => some (.num n,[])
  | .add t u, d => do
    let (.num m,r) ← run t d | none
    let (.num n,s) ← run u d | none
    return (.num (m+n),r ++ s)
  | .fill t, d => do
    let (.num m,r) ← run t d | none
    return (.vec (List.replicate m true),r)
  | .len t, d => do
    let (.vec l,r) ← run t d | none
    return (.num l.length,r)
  | .bind t u, d => do
    let (z,r) ← run t d
    let (w,s) ← run u (z::d)
    return (w,r ++ s)
  | .request j t, d => do
    let (.num m,r) ← run t d | none
    return (.num 0,r ++ List.replicate m j)
  | .seq t u, d => do
    let (_,r) ← run t d
    let (w,s) ← run u d
    return (w,r ++ s)

mutual
  theorem Tm.sound {g x a v r} (t : Tm g x a v r) (d : g.Env) :
      run x (g.read d) = some (pack (a d) (v d),r d) := by
    cases t with
    | top => rfl
    | wk _ u => exact u.sound d.1
    | lit => rfl
    | add t u => simp [run,t.sound d,u.sound d,pack]; rfl
    | fill t => simp [run,t.sound d,pack]; exact Vector.toList_replicate.symm
    | @len g x n v r t =>
      simp [run,t.sound d,pack]
      have l (m : Nat) (z : Vector Bool m) : z.toList.length = m := by simp
      exact congrArg Value.num (l (n d) (v d))
    | @bind g x y a b v w r s t u =>
      have k := u.sound ⟨d,v d⟩
      simp only [ext] at k
      simp [run,t.sound d,k]
    | spend p t => simp [run,p.sound d,t.sound d]
  theorem Plan.sound {g x r} (p : Plan g x r) (d : g.Env) :
      run x (g.read d) = some (.num 0,r d) := by
    cases p with
    | ask j t => simp [run,t.sound d,pack]
    | both p q => simp [run,p.sound d,q.sound d]
end

variable {g : World} {x y : Raw} {a b : Fam g} {v : SectionOf a} {w : SectionOf b}
  {r s : Demand g}

/-- The untyped run recovers the type code and the entire ordered trace
on every generated environment. This is semantic uniqueness, not UIP. -/
theorem unique (t : Tm g x a v r) (u : Tm g x b w s) :
    a = b ∧ r = s ∧ ∀ d, pack (a d) (v d) = pack (b d) (w d) := by
  have h (d) := Prod.mk.inj (Option.some.inj ((t.sound d).symm.trans (u.sound d)))
  refine ⟨funext fun d => ?_,funext fun d => (h d).2,fun d => (h d).1⟩
  exact (tagged _ _).symm.trans ((congrArg tag (h d).1).trans (tagged _ _))

theorem planUnique (p : Plan g x r) (q : Plan g x s) : r = s :=
  funext fun d => (Prod.mk.inj (Option.some.inj ((p.sound d).symm.trans (q.sound d)))).2

abbrev Stock := Nat → Nat
def fitsB (l : Trace) (h : Stock) := l.all (fun j => decide (Wiring.load l j ≤ h j))

def execute (x : Raw) (d : Store) (h : Stock) : Option (Value × Stock) :=
  (run x d).bind fun z =>
    if fitsB z.2 h then
      some (z.1,fun j => h j - Wiring.load z.2 j)
    else none

theorem allIff (l : Trace) (h : Stock) :
    fitsB l h = true ↔ Wiring.fits l h := by
  simp only [fitsB,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro e j
    by_cases k : j ∈ l
    · exact e j k
    · rw [Wiring.counts,List.count_eq_zero_of_not_mem k]; exact Nat.zero_le _
  · exact fun k j _ => k j

def rest (h : Stock) (l : Trace) : Stock := fun j => h j - Wiring.load l j

theorem fundamental (t : Tm g x a v r) (d : g.Env) (h : Stock)
    (Q : Value → Stock → Prop) :
    let z := pack (a d) (v d)
    (∃ k, execute x (g.read d) h = some (z,k) ∧ tag z = a d ∧ Q z k ∧
      ∀ f : Stock, execute x (g.read d) (fun i => h i + f i) =
        some (z,fun i => k i + f i)) ↔
      Wiring.fits (r d) h ∧ Q z (rest h (r d)) := by
  dsimp only
  simp only [execute,t.sound d,Option.bind_some,tagged,true_and]
  constructor
  · rintro ⟨k,e,q,_⟩
    split at e
    · cases e; exact ⟨(allIff ..).mp (by assumption),q⟩
    · contradiction
  · rintro ⟨ok,q⟩
    refine ⟨_,ite_eq_left ((allIff ..).mpr ok),q,fun f => ?_⟩
    rw [ite_eq_left ((allIff ..).mpr (show Wiring.fits (r d) (fun i => h i + f i) from
      fun i => Nat.le_trans (ok i) (Nat.le_add_right _ _)))]
    congr 2
    funext i
    have := ok i
    omega

/-- Splitting the bill only needs an observed run with a trace boundary. -/
theorem paidSplit {d : Store} {z : Value} {p q : Trace}
    (ok : run x d = some (z,p ++ q)) (h : Stock) :
    (execute x d h).isSome = true ↔
      ∃ l k, Wiring.fits p l ∧ Wiring.fits q k ∧ ∀ i, l i + k i = h i := by
  rw [← Wiring.exactSplit]
  simp only [execute,ok,Option.bind_some,← allIff]
  split <;> simp_all

/-- The body runs at the actual output of the producer. -/
theorem splitBind {d : Store} {z w : Value} {p q : Trace}
    (producer : run x d = some (z,p)) (body : run y (z::d) = some (w,q)) (h : Stock) :
    (execute (.bind x y) d h).isSome = true ↔
      ∃ l k, Wiring.fits p l ∧ Wiring.fits q k ∧ ∀ i, l i + k i = h i := by
  apply paidSplit (z := w)
  simp [run,producer,body]

/-- Discarding a value can still run its producer. Requesting zero units
after that evaluation turns the effect into a plan with the same trace. -/
def Tm.toPlan (t : Tm g x a v r) :
    Plan g (.request 0 (.bind x (.lit 0))) r := by
  have p := Plan.ask 0 (Tm.bind t (Tm.lit (.snoc t.typeOf) 0))
  simpa only [zero,List.replicate_zero,List.append_nil] using p

def Plan.asTerm (p : Plan g x r) : Tm g (.seq x (.lit 0)) (N g) (fun _ => Nat.zero) r := by
  simpa only [zero,List.append_nil] using Tm.spend p (.lit p.ctx 0)

theorem sameDemands (g : World) (r : Demand g) :
    (∃ x a v, Nonempty (Tm g x a v r)) ↔ ∃ y, Nonempty (Plan g y r) := by
  constructor
  · rintro ⟨_,_,_,⟨t⟩⟩; exact ⟨_,⟨t.toPlan⟩⟩
  · rintro ⟨_,⟨p⟩⟩; exact ⟨_,_,_,⟨p.asTerm⟩⟩

/-- A successful raw run cannot be used as a decision procedure for
formation: seq expects an actual request plan as its first argument. -/
theorem rawGap :
    run (.seq (.lit 0) (.lit 1)) [] = some (.num 1,[]) ∧
    ¬ ∃ g a v r, Nonempty (Tm g (.seq (.lit 0) (.lit 1)) a v r) := by
  refine ⟨rfl,?_⟩
  rintro ⟨_,_,_,_,⟨t⟩⟩
  cases t with
  | spend p _ => cases p

end CoGeneration.Simultaneous
