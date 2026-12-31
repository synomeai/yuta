import research.ResourceOrigin.ResourceAlgebra
import research.StructuralOrigin.Principal
import research.StructuralOrigin.Arity

/-!
# Copy and drop under conservation

Three levels must be distinguished: equality of observed stock, permission
to implement a value-level map, and admissible arities in the type system.
The countermodels are mathematical policies, not new Yuta syntax.
-/
namespace Yuta.CopyDrop
open Yuta.ResourceAlgebra

namespace Stock
open Yuta.Structural Yuta.Typing Yuta.Term Yuta.Admission Yuta.Metatheory
variable {S : Type} (A : Space S)

/-- Idempotence of the stock observation, with no claim of executability. -/
def Dup (x : S) := A.join x x = x
def Reflects := ∀ x y, Dup A (A.join x y) → Dup A x ∧ Dup A y

theorem unitDup : Dup A A.empty := A.unit _
theorem together {x y : S} (h : Dup A x) (k : Dup A y) : Dup A (A.join x y) := by
  unfold Dup at *
  rw [A.assoc,← A.assoc y x,A.comm y x,A.assoc x y y,k,← A.assoc,h]

def mass {I : Type} (w : I → S) : List I → S
  | [] => A.empty
  | i::l => A.join (w i) (mass w l)

theorem flatten (h : Reflects A) {I : Type} (w : I → S) (l : List I) :
    Dup A (mass A w l) ↔ ∀ i ∈ l, Dup A (w i) := by
  induction l with
  | nil => exact iff_of_true (unitDup A) (by simp)
  | cons i l ih =>
    rw [mass,List.forall_mem_cons,← ih]
    exact ⟨h _ _,fun g => together A g.1 g.2⟩

theorem iff_flat :
    Reflects A ↔ ∀ l : List S, Dup A (mass A id l) ↔ ∀ x ∈ l, Dup A x := by
  refine ⟨fun h l => flatten A h id l,?_⟩
  intro h x y e
  have p := (h [x,y]).mp (by simpa [mass,A.comm y A.empty,A.unit] using e)
  exact ⟨p _ (by simp),p _ (by simp)⟩

def cost (rigid : S) (m : Mask) (i : Atom) :=
  if released m i then A.empty else rigid

theorem raw (h : Reflects A) {r : S} (nr : ¬Dup A r) (d : Sig) (m : Mask) (t : Expr) :
    Admission.copies d m t = true ↔ Dup A (mass A (cost A r m) (edges d t)) := by
  rw [← exactEdges,flatten A h]
  unfold Clear
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  cases e : released m i <;> simp [cost,e,nr,unitDup]

theorem allMasks (h : Reflects A) {r : S} (nr : ¬ Dup A r) (d : Sig) (t : Expr) :
    ∃ v, Star t v ∧ ∀ m, Copyable d m t ↔
      Dup A (mass A (cost A r m) (edges d v)) := by
  obtain ⟨v,p,e⟩ := principal d t
  exact ⟨v,p,fun m => by rw [← exactCopy,e,← raw A h nr,exactEdges]⟩

def parity : Space Bool := ⟨false,Bool.xor,by decide,by decide,by decide⟩
theorem fails : ¬ Reflects parity := by
  intro h
  exact (by unfold Dup; decide : ¬ Dup parity true)
    (h true true (by unfold Dup; decide)).1

def times (r : S) : Nat → S
  | 0 => A.empty
  | n+1 => A.join r (times r n)

theorem addTimes (r : S) (n m : Nat) :
    times A r (n+m) = A.join (times A r n) (times A r m) := by
  induction n with
  | zero => simp [times,A.unit]
  | succ n ih => rw [Nat.succ_add,times,ih,times,A.assoc]

theorem collision {r : S} {n k : Nat} (pos : 0 < k)
    (e : times A r (n+k) = times A r n) :
    ∃ m, 0 < m ∧ Dup A (times A r m) := by
  have shift (i : Nat) (hi : n ≤ i) : times A r (i+k) = times A r i := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_right_comm,addTimes A r (n+k),e,← addTimes]
  have many (i : Nat) (hi : n ≤ i) (j : Nat) :
      times A r (i+j*k) = times A r i := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,← Nat.add_assoc,shift _ (by omega),ih]
  have big : n+1 ≤ (n+1)*k := by
    simpa using Nat.mul_le_mul_left (n+1) pos
  refine ⟨(n+1)*k,by omega,?_⟩
  unfold Dup
  rw [← addTimes]
  exact many _ (by omega) (n+1)

theorem infinite {r : S} (never : ∀ m, 0 < m → ¬ Dup A (times A r m)) :
    Function.Injective (times A r) := by
  have diff (a b : Nat) (lt : a < b) (e : times A r a = times A r b) : False := by
    obtain ⟨m,p,h⟩ := collision A (n:=a) (k:=b-a) (r:=r) (by omega)
      (by rw [Nat.add_sub_of_le (by omega : a ≤ b),e])
    exact never m p h
  intro a b e
  rcases Nat.lt_trichotomy a b with l|q|l
  · exact (diff _ _ l e).elim
  · exact q
  · exact (diff _ _ l e.symm).elim

theorem unbounded (h : Reflects A) {r : S} (nr : ¬ Dup A r) :
    Function.Injective (times A r) := by
  apply infinite A
  rintro (_|m) p q
  · omega
  · exact nr (h r (times A r m) q).1

def bundle : Nat → Expr
  | 0 => .univ 1
  | n+1 => .sigma .linear .linear (.pi .once .linear (.univ 1) (.univ 1)) (bundle n)

theorem typed (d : Sig) (g : Ctx) (n : Nat) : Types d g (bundle n) (.univ 2) := by
  induction n generalizing g with
  | zero => exact .univ
  | succ n ih =>
    exact .sigma (l:=2) (r:=2) (.pi (l:=2) (r:=2) .univ .univ) (ih _)

theorem rigid (d : Sig) (n : Nat) : edges d (bundle n) = List.replicate n none := by
  have h (j : Nat) : (List.replicate j (none : Atom)).flatMap (leave .linear) =
      List.replicate j none := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ,List.flatMap_cons,ih]; rfl
  have active : Carries .linear = true :=
    (carries _).trans ((Origin.coeff _).2.symm.trans rfl)
  induction n with
  | zero => rw [bundle,edges]; rfl
  | succ n ih =>
    rw [bundle,edges,edges,active,ih]
    all_goals simp [h,List.replicate_succ]

/-- A finite additive summary cannot decide copies by testing idempotence
of the summary itself. Even closed, well-typed nested pairs suffice. -/
theorem typedLowerBound (d : Sig) (m : Mask) (r : S)
    (exactTest : ∀ t, Types d [] t (.univ 2) →
      (Admission.copies d m t = true ↔ Dup A (mass A (cost A r m) (edges d t)))) :
    Function.Injective (times A r) := by
  have count (n : Nat) : mass A (cost A r m) (List.replicate n none) = times A r n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,mass,ih]; rfl
  apply infinite A
  rintro (_|n) p h
  · omega
  · have e := exactTest _ (typed d [] (n+1))
    rw [← exactEdges,rigid,count] at e
    have bad := e.mpr h none (by simp)
    cases bad

/-- This obstruction does not apply to a separate Boolean observation. -/
def blocked (w : Mask) (l : List Atom) := l.any fun a => !(released w a)

theorem bit (d : Sig) (m : Mask) (t : Expr) :
    Admission.copies d m t = true ↔ blocked m (edges d t) = false := by
  rw [← exactEdges]
  simp [Clear,blocked,List.any_eq_false]

theorem bitJoin (m : Mask) (x y : List Atom) :
    blocked m (x ++ y) = (blocked m x || blocked m y) := by
  simp [blocked]

/-- Under *all* maps conserving observed mass, copying requires an
idempotent and dropping requires the unit. -/
def Exact (x y : S) :=
  ∃ f : ResourceAlgebra.Step S, ResourceAlgebra.Preserves id f ∧ f x y

theorem exact_iff (x y : S) : Exact x y ↔ x = y := by
  exact ⟨fun ⟨_,h,p⟩ => h _ _ p,fun e => ⟨Eq,fun _ _ h => h,e⟩⟩

theorem criterion :
    (∀ x, Exact x (A.join x x) ↔ Exact x A.empty) ↔
    (∀ x, Dup A x → x = A.empty) := by
  simp only [exact_iff]
  constructor
  · exact fun h x e => (h x).mp e.symm
  · exact fun h x => ⟨fun e => h x e.symm,by rintro rfl; exact (A.unit _).symm⟩

theorem cancellation (can : ∀ x, Function.Injective (A.join x)) :
    ∀ x, Exact x (A.join x x) ↔ Exact x A.empty := by
  apply (criterion A).mpr
  intro x h
  apply can x
  exact h.trans ((A.comm x _).trans (A.unit x)).symm

theorem tokenCriterion (B : Tokens S) (x : S) :
    Exact x (B.join x x) ↔ Exact x B.empty := by
  rw [exact_iff,exact_iff]
  obtain ⟨n,rfl⟩ := B.onto x
  change _ ↔ B.stock n = B.stock 0
  rw [← B.add,B.unique.eq_iff,B.unique.eq_iff]
  omega

/-- Conservative permissions need not coincide in a space with
nontrivial idempotents. Presence is an example. -/
theorem presenceGap :
    Exact true (presence.join true true) ∧ ¬ Exact true presence.empty := by
  rw [exact_iff,exact_iff]; decide

end Stock

/-! Actual typed maps, with exact equality as the value observation.
The equations below are equations of functions evaluated at a point.
No assumption that every function is available to the program is needed. -/

structure Allowed where
  ok : {X Y : Type} → (X → Y) → Prop
  ident : ∀ X : Type, ok (id (α := X))
  seq : ∀ {X Y Z : Type} {f : X → Y} {g : Y → Z}, ok f → ok g → ok (g ∘ f)
  par : ∀ {X Y U V : Type} {f : X → Y} {g : U → V}, ok f → ok g → ok (Prod.map f g)
  unit : ∀ X : Type, ok (fun x : X => (x, ()))

variable {X : Type} (P : Allowed)

def Copy (X : Type) := P.ok (fun x : X => (x,x))
def Drop (X : Type) := P.ok (fun _ : X => ())

theorem copy_iff : Copy P X ↔
    ∃ f : X → X × X, P.ok f ∧ (∀ x, (f x).1 = x) ∧ ∀ x, (f x).2 = x := by
  constructor
  · exact fun h => ⟨_,h,fun _ => rfl,fun _ => rfl⟩
  · rintro ⟨f,h,a,b⟩
    have e : f = fun x => (x,x) := funext fun x => Prod.ext (a x) (b x)
    rw [e] at h; exact h

def Out (X : Type) : Nat → Type
  | 0 => Unit
  | n+1 => X × Out X n

def fan : (n : Nat) → X → Out X n
  | 0, _ => ()
  | n+1, x => (x,fan n x)

theorem positive (c : Copy P X) (n : Nat) :
    P.ok (fan (X:=X) (n+1)) := by
  induction n with
  | zero => exact P.unit X
  | succ n ih => exact P.seq c (P.par (P.ident X) ih)

theorem all (c : Copy P X) (d : Drop P X) (n : Nat) :
    P.ok (fan (X:=X) n) := by
  cases n with
  | zero => exact d
  | succ n => exact positive P c n

/-- On Bool, injectivity excludes discard and surjectivity excludes the
diagonal. Each condition survives composition and products. -/
def model (c d : Bool) : Allowed where
  ok f := (c = false → Function.Surjective f) ∧ (d = false → Function.Injective f)
  ident _ := ⟨fun _ => Function.surjective_id,fun _ => Function.injective_id⟩
  seq h k := ⟨fun e => (k.1 e).comp (h.1 e),fun e => (k.2 e).comp (h.2 e)⟩
  par h k := by
    constructor
    · rintro e ⟨x,y⟩
      obtain ⟨a,rfl⟩ := h.1 e x
      obtain ⟨b,rfl⟩ := k.1 e y
      exact ⟨(a,b),rfl⟩
    · rintro e ⟨x,y⟩ ⟨z,w⟩ p
      exact Prod.ext (h.2 e (congrArg Prod.fst p)) (k.2 e (congrArg Prod.snd p))
  unit _ := ⟨fun _ x => ⟨x.1,rfl⟩,fun _ _ _ p => congrArg Prod.fst p⟩

theorem four (c d : Bool) :
    (Copy (model c d) Bool ↔ c = true) ∧
    (Drop (model c d) Bool ↔ d = true) := by
  constructor
  · constructor
    · intro h
      cases c with
      | true => rfl
      | false =>
        obtain ⟨x,e⟩ := h.1 rfl (true,false)
        cases e
    · rintro rfl
      exact ⟨fun h => (by cases h),fun _ _ _ e => congrArg Prod.fst e⟩
  · constructor
    · intro h
      cases d with
      | true => rfl
      | false => exact h.2 rfl (a₁:=false) (a₂:=true) rfl
    · rintro rfl
      exact ⟨fun _ _ => ⟨false,rfl⟩,fun h => by cases h⟩

theorem drop_iff : Drop P X ↔ ∃ f : X → Unit, P.ok f := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨f,h⟩
    have e : f = fun _ => () := funext fun _ => rfl
    rw [e] at h
    exact h

/-- Equations in the ambient function category. -/
theorem laws (x : X) :
    let δ := fun a : X => (a,a)
    let ε := fun _ : X => ()
    Prod.swap (δ x) = δ x ∧
    (fun p : (X × X) × X => (p.1.1,p.1.2,p.2)) (Prod.map δ id (δ x)) = Prod.map id δ (δ x) ∧
    (Prod.map ε id (δ x)).2 = x ∧ (Prod.map id ε (δ x)).1 = x := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-! Policies on input and output counts, without any value semantics. -/
structure Wiring where
  ok : Nat → Nat → Prop
  ident : ∀ n, ok n n
  seq : ∀ {m n k}, ok m n → ok n k → ok m k
  par : ∀ {i j k l}, ok i j → ok k l → ok (i+k) (j+l)

def parity : Wiring where
  ok m n := m % 2 = n % 2
  ident _ := rfl
  seq a b := a.trans b
  par a b := by omega

def linear : Wiring where
  ok := Eq
  ident _ := rfl
  seq a b := a.trans b
  par a b := by cases a; cases b; rfl

theorem hidden :
    (linear.ok 1 0 ↔ parity.ok 1 0) ∧ (linear.ok 1 2 ↔ parity.ok 1 2) ∧
    ¬ linear.ok 1 3 ∧ parity.ok 1 3 := by
  simp [linear,parity]

/-- Least family closed under serial and parallel composition. -/
inductive Generated (c d : Prop) : Nat → Nat → Prop
  | ident (n) : Generated c d n n
  | copy : c → Generated c d 1 2
  | drop : d → Generated c d 1 0
  | seq {i j k} : Generated c d i j → Generated c d j k → Generated c d i k
  | par {i j k l} : Generated c d i j → Generated c d k l → Generated c d (i+k) (j+l)

theorem exactGenerated (c d : Prop) (n : Nat) :
    Generated c d 1 n ↔ (n = 0 ∧ d) ∨ n = 1 ∨ (2 ≤ n ∧ c) := by
  have bounds {i j} (p : Generated c d i j) :
      (¬ c → j ≤ i) ∧ (¬ d → i ≤ j) := by
    induction p with
    | ident => simp
    | copy h => simp [h]
    | drop h => simp [h]
    | seq _ _ a b => exact ⟨fun h => Nat.le_trans (b.1 h) (a.1 h),fun h => Nat.le_trans (a.2 h) (b.2 h)⟩
    | par _ _ a b => exact ⟨fun h => Nat.add_le_add (a.1 h) (b.1 h),fun h => Nat.add_le_add (a.2 h) (b.2 h)⟩
  constructor
  · intro p
    have h := bounds p
    by_cases x : c <;> by_cases y : d <;> simp [x,y] at * <;> omega
  · rintro (⟨rfl,h⟩|rfl|⟨h,k⟩)
    · exact .drop h
    · exact .ident 1
    · have pos (i : Nat) : Generated c d 1 (i+1) := by
        induction i with
        | zero => exact .ident 1
        | succ i ih => exact .seq (.copy k) (.par ih (.ident 1))
      exact (show n-1+1=n by omega) ▸ pos (n-1)

open Yuta.Structural Yuta.Admission
theorem current (d m t) :
    (Supports d m t 0 ↔ Copyable d m t) ∧
    (Supports d m t 2 ↔ Copyable d m t) ∧
    (∀ n, Supports d m t n ↔ n = 1 ∨ (Supports d m t 0 ∧ Supports d m t 2)) := by
  simp [supports_iff]

theorem presentation (d m t n) :
    Supports d m t n ↔ Generated (Supports d m t 2) (Supports d m t 0) 1 n := by
  rw [exactGenerated]
  simp only [supports_iff]
  by_cases h : Copyable d m t <;> simp [h] <;> omega

/-! A common nonconstant conserved quantity for all four policies.
The first coordinate is owned stock, the second counts handles. No
policy can manufacture a handle when the initial count is zero. -/
def policy (c d : Prop) : Wiring where
  ok := Generated c d
  ident := .ident
  seq := .seq
  par := .par

theorem noCreation {c d : Prop} {i j : Nat} (h : Generated c d i j) :
    i = 0 → j = 0 := by
  induction h with
  | ident => simp
  | copy | drop => simp
  | seq _ _ x y => exact fun z => y (x z)
  | par _ _ x y => omega

def handles (W : Wiring) : ResourceAlgebra.Step (Nat × Nat) :=
  fun x y => x.1 = y.1 ∧ W.ok x.2 y.2

theorem handleClosure (W : Wiring) :
    ResourceAlgebra.Preserves Prod.fst (handles W) ∧
    (∀ x y, time (handles W) (handles W) x y → handles W x y) ∧
    (∀ x y, space (owners natural) (handles W) (handles W) x y → handles W x y) := by
  refine ⟨fun _ _ h => h.1,?_,?_⟩
  · rintro _ _ ⟨_,h,k⟩
    exact ⟨h.1.trans k.1,W.seq h.2 k.2⟩
  · rintro _ _ ⟨a,b,e,f,rfl,rfl,h,k⟩
    refine ⟨?_,W.par h.2 k.2⟩
    change a.1 + b.1 = e.1 + f.1
    rw [h.1,k.1]

theorem sameStock (c d : Prop) (k : Nat) :
    let R := handles (policy c d)
    ResourceAlgebra.Preserves Prod.fst R ∧
    (∀ i j, R (i,0) (i,j) → j = 0) ∧
    (R (k,1) (k,2) ↔ c) ∧ (R (k,1) (k,0) ↔ d) := by
  refine ⟨(handleClosure _).1,fun _ _ h => noCreation h.2 rfl,?_,?_⟩ <;>
    simp [handles,policy,exactGenerated]

/-- Every wiring policy gives a substitution-closed family. Therefore
the existing general arity classification applies without guessing a policy. -/
theorem closed (W : Wiring) : Yuta.Arity.Closed (W.ok 1) :=
  ⟨W.ident _,fun n _ h p => W.seq h (W.par (W.ident n) p)⟩

theorem binaryCriterion (W : Wiring) :
    ((∀ n, W.ok 1 n) ∨ (∀ n, W.ok 1 n ↔ n = 1)) ↔
    ((W.ok 1 0 → W.ok 1 2) ∧ (∀ m, 1 < m → W.ok 1 m → W.ok 1 0)) :=
  Yuta.Arity.criterion (closed W)

/-- For a system generated only by copying and dropping the two
hypotheses collapse to equivalence of the two permissions. -/
theorem generatedCriterion (c d : Prop) :
    ((∀ n, Generated c d 1 n) ∨ (∀ n, Generated c d 1 n ↔ n = 1)) ↔ (c ↔ d) := by
  change ((∀ n, (policy c d).ok 1 n) ∨ (∀ n, (policy c d).ok 1 n ↔ n = 1)) ↔ _
  rw [binaryCriterion]
  simp [policy,exactGenerated]
  constructor
  · exact fun h => ⟨fun k => h.2 2 (by decide) (Or.inr (Or.inr ⟨by decide,k⟩)),h.1⟩
  · rintro h
    refine ⟨h.mpr,?_⟩
    intro n l k
    exact h.mp ((k.resolve_left (by rintro ⟨e,_⟩; omega)).resolve_left (by omega)).2

/-! In the kernel's structural test each private position costs one
token. Released positions cost zero. Crucially, every transition
satisfying the two tests is admitted, not just some subset. -/

def charge (meter : Bool) (n : Nat) := if meter then n else 0

theorem meterLaw (b : Bool) (i j : Nat) :
    balance b i j ↔ charge b i = charge b j ∧ (i = 0 → j = 0) := by
  cases b <;> simp [balance,charge] <;> grind

def Maximal (meter : Bool) (R : Nat → Nat → Prop) :=
  ResourceAlgebra.Preserves (charge meter) R ∧ (∀ j, R 0 j → j = 0) ∧
  ∀ Q : Nat → Nat → Prop, ResourceAlgebra.Preserves (charge meter) Q →
    (∀ j, Q 0 j → j = 0) → ∀ i j, Q i j → R i j

theorem greatest (b : Bool) (R : Nat → Nat → Prop) :
    Maximal b R ↔ R = balance b := by
  have safe : ResourceAlgebra.Preserves (charge b) (balance b) :=
    fun _ _ h => ((meterLaw ..).mp h).1
  have zero : ∀ j, balance b 0 j → j = 0 :=
    fun _ h => ((meterLaw ..).mp h).2 rfl
  have sub (Q : Nat → Nat → Prop) (h : ResourceAlgebra.Preserves (charge b) Q)
      (z : ∀ j, Q 0 j → j = 0) (i j) (q : Q i j) : balance b i j :=
    (meterLaw ..).mpr ⟨h _ _ q,by rintro rfl; exact z _ q⟩
  constructor
  · rintro ⟨h,z,k⟩
    funext i j
    exact propext ⟨sub R h z i j,k _ safe zero i j⟩
  · rintro rfl; exact ⟨safe,zero,sub⟩

theorem localChoice (b : Bool) (n : Nat) :
    balance b 1 n ↔ n = 1 ∨ b = false := by
  cases b <;> simp [balance]

/-- Even with the *same* public charge function, both asymmetric
policies conserve the charge and neither creates a handle from zero. -/
theorem subpolicies (c d : Prop) :
    ResourceAlgebra.Preserves (charge false) (Generated c d) ∧
    (∀ n, Generated c d 0 n → n = 0) ∧
    (∀ i j, Generated c d i j → balance false i j) ∧
    (Generated c d 1 2 ↔ c) ∧ (Generated c d 1 0 ↔ d) := by
  refine ⟨fun _ _ _ => rfl,fun _ h => noCreation h rfl,?_,?_,?_⟩
  · exact fun _ _ h => (meterLaw ..).mpr ⟨rfl,noCreation h⟩
  · simp [exactGenerated]
  · simp [exactGenerated]

open Yuta.Term Yuta.Metatheory Yuta.Typing

/-- Removing a shared *positive* unit from both sides of a copy test
is exactly the missing implication in a forward observation theory. -/
theorem localRetraction (F : Yuta.Rigidity.Forward) :
    (F.R 1 2 ↔ F.R 1 0) ↔ (F.R 1 2 → F.R (1-1) (2-1)) := by
  constructor
  · exact fun h x => F.eqv.symm (h.mp x)
  · exact fun h => ⟨fun x => F.eqv.symm (h x),fun x => F.free x 2⟩

/-- Compression is exact because the aggregate counts only unreleased
positions. Account validity says that n clients have the same total as one. -/
def bill (m : Mask) (l : List Atom) := Stock.mass natural (Stock.cost natural 1 m) l

theorem free_iff (m : Mask) (l : List Atom) :
    bill m l = 0 ↔ Clear m l := by
  induction l with
  | nil => simp [bill,Stock.mass,natural,Clear]
  | cons i l ih =>
    change (if released m i then 0 else 1) + bill m l = 0 ↔ _
    cases e : released m i <;> simp [Clear,e,ih]

theorem aggregate (m : Mask) (l : List Atom) (n : Nat) :
    Accounts m l n ↔ bill m l = n * bill m l := by
  rw [accounts,← free_iff]
  constructor
  · rintro (rfl|h) <;> simp_all
  · intro h
    by_cases z : bill m l = 0
    · exact .inr z
    · left
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero z)
      simpa only [Nat.one_mul] using h.symm

/-- One and the same reduct realizes the whole demand spectrum,
for all choices of free-variable marks and every multiplicity. -/
theorem commonWitness (d : Sig) (t : Expr) :
    ∃ v, Star t v ∧ ∀ m n, Supports d m t n ↔
      bill m (edges d v) = n * bill m (edges d v) := by
  obtain ⟨v,p,h⟩ := principal d t
  refine ⟨v,p,fun m n => ?_⟩
  rw [← aggregate,accounts,supports_iff,← exactCopy,h]

theorem both (d : Sig) (m : Mask) (t : Expr) :
    (Supports d m t 0 ↔ Supports d m t 2) ∧
    (Copyable d m t ↔ ∃ v, Star t v ∧ bill m (edges d v) = 0) := by
  refine ⟨(structural d m t).1,?_⟩
  simp only [free_iff,exactEdges,Copyable]

/-- Restricting a type to a smaller structural API preserves
substitution of output counts. This makes no claim about term typing
in a modified kernel. -/
def limited (d : Sig) (m : Mask) (t : Expr) (W : Wiring) (n : Nat) :=
  Supports d m t n ∧ W.ok 1 n

theorem limitedClosed (d : Sig) (m : Mask) (t : Expr) (W : Wiring) :
    Yuta.Arity.Closed (limited d m t W) := by
  have orig : Yuta.Arity.Closed (Supports d m t) := by
    have e : Supports d m t = (policy (Supports d m t 2) (Supports d m t 0)).ok 1 :=
      funext fun n => propext (presentation d m t n)
    rw [e]; exact closed _
  exact ⟨⟨orig.1,(closed W).1⟩,fun i j a b =>
    ⟨orig.2 i j a.1 b.1,(closed W).2 i j a.2 b.2⟩⟩

theorem sameType (d : Sig) (m : Mask) (c e : Prop) :
    let permitted := limited d m (.univ 0) (policy c e)
    (permitted 2 ↔ c) ∧ (permitted 0 ↔ e) := by
  have a : Copyable d m (.univ 0) := ⟨_,.refl,by simp [Admission.copies]⟩
  simp [limited,supports_iff,a,policy,exactGenerated]

/-- Structural requests on a type differ from the counts accepted by
a particular binder. The mixed mode still requires one runtime use. -/
theorem binderBoundary (d : Sig) (g : Ctx) :
    Asks d g ⟨.mixed,.univ 0⟩ ∧ Supports d (marks g) (.univ 0) 0 ∧
    Supports d (marks g) (.univ 0) 2 ∧
    YutaUsage.Fits .mixed 1 ∧ ¬ YutaUsage.Fits .mixed 0 ∧
    ¬ YutaUsage.Fits .mixed (1+1) := by
  have a : Copyable d (marks g) (.univ 0) := ⟨_,.refl,by simp [Admission.copies]⟩
  exact ⟨fun _ => a,(supports_iff ..).mpr (.inr a),(supports_iff ..).mpr (.inr a),
    by decide,by decide,by decide⟩

end Yuta.CopyDrop
