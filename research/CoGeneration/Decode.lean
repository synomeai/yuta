import research.CoGeneration.Simultaneous

/-! An indexed graph encoding of a small inductive-recursive universe.
The semantic index is in Type, the total universe is in Type 1. No
self-decoding code, quotient, or general IR schema is postulated. -/
namespace CoGeneration.Simultaneous

inductive Describes : Type → Type 1 where
  | one : Describes Unit
  | num : Describes Nat
  | vec (n : Nat) : Describes (Vector Bool n)
  | sigma {X : Type} {B : X → Type} (u : Describes X) (v : ∀ x : X, Describes (B x)) :
      Describes (Sigma B)
  | pi {X : Type} {B : X → Type} (u : Describes X) (v : ∀ x : X, Describes (B x)) :
      Describes (∀ x, B x)

abbrev U := (X : Type) × Describes X
def decode (u : U) := u.1
def one : U := ⟨_,.one⟩
def num : U := ⟨_,.num⟩
def vec (n : Nat) : U := ⟨_,.vec n⟩

def sigma (u : U) (b : decode u → U) : U :=
  ⟨_,.sigma (B := fun x => decode (b x)) u.2 (fun x => (b x).2)⟩
def pi (u : U) (b : decode u → U) : U :=
  ⟨_,.pi (B := fun x => decode (b x)) u.2 (fun x => (b x).2)⟩

theorem sigmaEq (u : U) (b : decode u → U) :
    decode (sigma u b) = Sigma (fun x => decode (b x)) := rfl
theorem piEq (u : U) (b : decode u → U) :
    decode (pi u b) = (∀ x, decode (b x)) := rfl

/-- Dependent elimination on the packed codes, including a separate
induction hypothesis for every element of the decoded first child. -/
noncomputable def eliminate (P : U → Type 1) (o : P one) (n : P num) (v : ∀ i, P (vec i))
    (s : ∀ a b, P a → (∀ x, P (b x)) → P (sigma a b))
    (p : ∀ a b, P a → (∀ x, P (b x)) → P (pi a b)) (u : U) : P u :=
  Describes.rec (motive := fun X t => P ⟨X,t⟩) o n v
    (fun t f ih k => s ⟨_,t⟩ (fun x => ⟨_,f x⟩) ih k)
    (fun t f ih k => p ⟨_,t⟩ (fun x => ⟨_,f x⟩) ih k) u.2

def code (a : Code) : Describes (El a) := match a with
  | .num => .num
  | .vec n => .vec n

mutual
  def describe {g : World} : Con g → Describes g.Env
    | .empty => .one
    | .snoc (a := a) t => .sigma (B := fun d => El (a d)) (baseTy t) (fun d => code (a d))
  def baseTy {g a} : Ty g a → Describes g.Env
    | .num c => describe c
    | .vec t => baseTm t
  def baseTm {g x a v r} : Tm g x a v r → Describes g.Env
    | .top (a := a) t => .sigma (B := fun d => El (a d)) (baseTy t) (fun d => code (a d))
    | .wk (a := a) t _ => .sigma (B := fun d => El (a d)) (baseTy t) (fun d => code (a d))
    | .lit c _ => describe c
    | .add t _ => baseTm t
    | .fill t => baseTm t
    | .len t => baseTm t
    | .bind t _ => baseTm t
    | .spend _ t => baseTm t
end

def closedType {g x a v r} (t : Tm g x a v r) : U :=
  ⟨_,Describes.pi (B := fun d => El (a d)) (baseTm t) (fun d => code (a d))⟩

theorem represents {g x a v r} (t : Tm g x a v r) :
    decode (closedType t) = SectionOf a := rfl

/-- A world is inhabited. The generated hypotheses rule out an
accidentally empty domain in tests of semantic uniqueness. -/
def witness {X : Type} : Describes X → X
  | .one => ()
  | .num => 0
  | .vec n => Vector.replicate n false
  | .sigma t b => ⟨witness t,witness (b (witness t))⟩
  | .pi _ b => fun x => witness (b x)

def concrete {g : World} (c : Con g) : g.Env := witness (describe c)


/- The decoded type of the first child controls the entire family
of recursive calls. The two rules compute definitionally. -/
section
variable (P : U → Type 1) (o : P one) (n : P num) (v : ∀ i, P (vec i))
  (s : ∀ a b, P a → (∀ x, P (b x)) → P (sigma a b))
  (p : ∀ a b, P a → (∀ x, P (b x)) → P (pi a b))
local notation "recU" => eliminate P o n v s p

theorem sigmaBeta (a : U) (b : decode a → U) :
    recU (sigma a b) = s a b (recU a) (fun x => recU (b x)) := rfl

theorem piBeta (a : U) (b : decode a → U) :
    recU (pi a b) = p a b (recU a) (fun x => recU (b x)) := rfl

theorem uniqueElim (e : ∀ u, P u)
    (ho : e one = o) (hn : e num = n) (hv : ∀ i, e (vec i) = v i)
    (hs : ∀ a b, e (sigma a b) = s a b (e a) (fun x => e (b x)))
    (hp : ∀ a b, e (pi a b) = p a b (e a) (fun x => e (b x))) :
    e = recU := by
  funext u
  obtain ⟨X,t⟩ := u
  induction t with
  | one => exact ho
  | num => exact hn
  | vec i => exact hv i
  | sigma t f i k =>
    exact (hs ⟨_,t⟩ (fun x => ⟨_,f x⟩)).trans (congr (congrArg (s _ _) i) (funext k))
  | pi t f i k =>
    exact (hp ⟨_,t⟩ (fun x => ⟨_,f x⟩)).trans (congr (congrArg (p _ _) i) (funext k))
end
end CoGeneration.Simultaneous
