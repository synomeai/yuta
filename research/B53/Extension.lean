import research.IndexedRows
import research.K76Interaction

namespace B53.Extension
-- Indexed containers. A position is a type; there is no request to enumerate it.
structure Desc (I : Type) where
  shape : I → Type
  pos : {i : I} → shape i → Type
  next : {i : I} → (s : shape i) → pos s → I

inductive W (D : Desc I) : I → Type where
  | roll {i} (s : D.shape i) (k : (p : D.pos s) → W D (D.next s p)) : W D i

def eliminate {I : Type} (D : Desc I) (P : ∀ i, W D i → Sort u)
    (step : ∀ i s k, (∀ p, P (D.next s p) (k p)) → P i (.roll s k))
    {i} (t : W D i) : P i t :=
  match t with
  | .roll s k => step _ s k fun p => eliminate D P step (k p)

open Research.K76
variable {I : Type} {J : Interface I} {V : I → Type}
def interaction (J : Interface I) (V : I → Type) : Desc I where
  shape i := V i ⊕ J.Cmd i
  pos := fun s => match s with
    | .inl _ => Empty
    | .inr c => J.Reply c
  next := fun s => match s with
    | .inl _ => fun x => nomatch x
    | .inr c => J.next c

def encode {i} : Comp J V i → W (interaction J V) i
  | .ret v => .roll (.inl v) (fun x => nomatch x)
  | .ask c k => .roll (.inr c) (fun r => encode (k r))

def decode {i} (x : W (interaction J V) i) : Comp J V i :=
  eliminate (interaction J V) (fun i _ => Comp J V i)
    (fun _ s => match s with
      | .inl v => fun _ _ => .ret v
      | .inr c => fun _ ih => .ask c ih) x

theorem back {i} (x : Comp J V i) : decode (encode x) = x := by
  induction x with
  | ret v => rfl
  | ask c k ih =>
    change Comp.ask c (fun r => decode (encode (k r))) = _
    rw [show (fun r => decode (encode (k r))) = k from funext ih]

theorem forth {i} (x : W (interaction J V) i) : encode (decode x) = x := by
  induction x with
  | roll s k ih =>
    cases s with
    | inl v =>
      change W.roll (D := interaction J V) (.inl v) (fun x => nomatch x) = _
      congr 1
      funext r
      cases r
    | inr c =>
      change W.roll (D := interaction J V) (.inr c) (fun r => encode (decode (k r))) = _
      rw [show (fun r => encode (decode (k r))) = k from funext ih]

-- The next index can grow. Every natural number is a possible response.
def port : Interface Nat where
  Cmd _ := Unit
  Reply _ := Nat
  next {i} _ r := i + r + 1

def request : Comp port (fun i => Fin (i+1)) 0 :=
  .ask () (fun (r : Nat) => .ret ⟨r,by change r < 0+r+1+1; omega⟩)

theorem noFiniteTable (rs : List Nat) : ∃ r : Nat, r ∉ rs := by
  refine ⟨rs.sum+1,fun h => ?_⟩
  have bound (xs : List Nat) (n : Nat) (e : n ∈ xs) : n ≤ xs.sum := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp e with h|h
      · omega
      · have := ih h; omega
  have := bound _ _ h
  omega

-- Ordinary Direct trees have the same generic eliminator shape, with one index.
open InductiveReview
def plain (d : YutaRun.Direct.Decl) (A : Type) : Desc Unit where
  shape _ := Σ j : YutaRun.Direct.Tag d, Data d j → A
  pos s := Kid d s.1
  next _ _ := ()

variable {d : YutaRun.Direct.Decl} {A : Type}
def toW : Tree d A → W (plain d A) ()
  | .roll j a k => .roll ⟨j,a⟩ (fun p => toW (k p))
def fromW (t : W (plain d A) ()) : Tree d A :=
  eliminate (plain d A) (fun _ _ => Tree d A) (fun _ s _ ih => .roll s.1 s.2 ih) t

theorem restore (t : Tree d A) : fromW (toW t) = t := by
  induction t with
  | roll j a k ih =>
    change Tree.roll j a (fun p => fromW (toW (k p))) = _
    rw [show (fun p => fromW (toW (k p))) = k from funext ih]

theorem indexPreserved (alg : Algebra d A I) (i : I) (t : IndexedRows.Fiber alg i) :
    fold alg (fromW (toW t.val)) = i := by rw [restore,t.property]
end B53.Extension
