import YutaLang.Symbolic

namespace Tests.Symbolic
open YutaLang YutaLang.Symbolic

/-! A mathematical model of disjoint, linear patterns. Each hole is an
independent field. A constructor spine can be represented by a tree of
pairs ending in a tag. The executable parser and name handling are separate. -/
inductive Tree where
  | tag (x : String)
  | pair (a b : Tree)

inductive Pattern where
  | empty
  | hole
  | tag (x : String)
  | pair (a b : Pattern)

def Matches : Pattern → Tree → Prop
  | .hole,_ => True
  | .tag x,.tag y => x = y
  | .pair p q,.pair a b => Matches p a ∧ Matches q b
  | _,_ => False

def intersect : Pattern → Pattern → Pattern
  | .hole,q => q
  | p,.hole => p
  | .tag a,.tag b => if a = b then .tag a else .empty
  | .pair a b,.pair c d => .pair (intersect a c) (intersect b d)
  | _,_ => .empty

theorem exactIntersection (p q : Pattern) (t : Tree) :
    Matches (intersect p q) t ↔ Matches p t ∧ Matches q t := by
  induction p generalizing q t with
  | tag a =>
    cases q with
    | tag b =>
      by_cases h : a = b
      · subst b; cases t <;> simp [intersect,Matches]
      · cases t <;> simp [intersect,Matches,h] <;> grind
    | _ => cases t <;> simp [intersect,Matches]
  | pair a b ia ib =>
    cases q <;> cases t <;> simp [intersect,Matches,ia,ib] <;> grind
  | _ => cases q <;> cases t <;> simp [intersect,Matches]

-- A linear constructor equation lets the intermediate tree determine
-- both endpoints. Retain the SAME witness for the two projections.
theorem composeExact {A B : Type} (p q : Pattern) (left : Tree → A)
    (right : Tree → B) (x : A) (z : B) :
    (∃ y, (Matches p y ∧ x = left y) ∧ (Matches q y ∧ z = right y)) ↔
    (∃ y, Matches (intersect p q) y ∧ x = left y ∧ z = right y) := by
  simp only [exactIntersection]
  constructor
  · rintro ⟨y,⟨hp,hx⟩,hq,hz⟩
    exact ⟨y,⟨hp,hq⟩,hx,hz⟩
  · rintro ⟨y,⟨hp,hq⟩,hx,hz⟩
    exact ⟨y,⟨hp,hx⟩,hq,hz⟩

-- B3.0 semantics for an arbitrary payload length.
inductive Byte where | v1 | v2 | data
inductive Reason where | missing | unknown | truncated
abbrev Bytes := List Byte
abbrev Result := Except (Reason × Bytes) Bytes

def upgrade : Bytes → Result
  | [] => .error (.missing,[])
  | [.v1] => .error (.truncated,[.v1])
  | .v1::x::xs => .ok (.v2::x::xs)
  | xs => .error (.unknown,xs)

def recover : Result → Bytes
  | .ok xs => xs
  | .error (_,xs) => xs

def summary : Bytes → Bytes
  | .v1::x::xs => .v2::x::xs
  | xs => xs

theorem allLengths (xs : Bytes) : recover (upgrade xs) = summary xs := by
  cases xs with
  | nil => rfl
  | cons h t => cases h <;> cases t <;> rfl

theorem hiddenReason (xs : Bytes) :
    recover (.error (.truncated,xs)) = recover (.error (.missing,xs)) := rfl

theorem visibleHeader (xs : Bytes) :
    recover (.error (.unknown,.v1::xs)) ≠ summary (.data::xs) := by
  simp [recover,summary]

def spec := include_str "../Examples/B30/Format.yuta"
def impl := include_str "../Examples/B30/direct/Impl.yuta"
def proof := include_str "../Examples/B30/direct/Proof.yuta"
def out := include_str "../Examples/B32/Summary.yuta"
#guard (compose spec impl proof ["upgrade","recover"]).toOption == some out
#guard !(compose spec impl proof ["upgrade","recover"] 19).isOk
#guard !(compose spec impl proof ["upgrade","recover"] 20 4).isOk
#guard !(compose spec impl proof ["upgrade","upgrade"]).isOk

end Tests.Symbolic
