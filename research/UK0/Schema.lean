import research.UK0.Elimination
import YutaLang.Rows

namespace UK0
open YutaCore YutaUsage

-- α labels a type in a common ambient scope. Later fields depending on
-- earlier ones require lifting; this first layer does not implement that.
inductive Field (α : Type) where
  | stored (mode : Mode) (ty : α)
  | child
  deriving DecidableEq

inductive Slot (α : Type) where
  | source (mode : Mode) (ty : α)
  | result (ty : α)
  deriving DecidableEq

variable {α β : Type}

def Field.change (f : α → β) : Field α → Field β
  | .child => .child
  | .stored b t => .stored b (f t)

def Slot.change (f : α → β) : Slot α → Slot β
  | .source b t => .source b (f t)
  | .result t => .result (f t)

-- Downstream methods see one result in place of the original child;
-- the original remains a zero-demand binder for dependent motives.
def emitField (self out : α) (down : Bool) : Field α → List (Slot α)
  | .stored b a => [.source b a]
  | .child => if down then [.source .index self,.result out]
              else [.source (.pass .linear) self]

-- Reject malformed masks instead of silently defaulting unknown bits.
def derive (self out : α) : List (Field α) → List Bool → Option (List (Slot α))
  | [],[] => some []
  | f::fs,b::bs => do
    if b && (f matches .stored ..) then none
    else return emitField self out b f ++ (← derive self out fs bs)
  | _,_ => none

def delivered : Slot α → Bool
  | .source b _ => b.live
  | .result _ => true

def sourceCount : Slot α → Nat
  | .source .. => 1
  | .result .. => 0

theorem natural (f : α → β) (s o : α) (fs : List (Field α)) (bs : List Bool) :
    derive (f s) (f o) (fs.map (Field.change f)) bs =
      (derive s o fs bs).map (List.map (Slot.change f)) := by
  induction fs generalizing bs with
  | nil => cases bs <;> rfl
  | cons a fs ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      cases a <;> cases b <;>
        simp [Field.change,derive,ih,emitField] <;>
        cases derive s o fs bs <;> rfl

-- Even a non-injective map commutes with generation. It need not reflect
-- type equality. Specialize to actual scoped substitution, not just names.
theorem subRow {m n : Nat} (σ : Sub n m) (s o : Term n)
    (fs : List (Field (Term n))) (bs : List Bool) :
    derive (sub σ s) (sub σ o) (fs.map (Field.change (sub σ))) bs =
      (derive s o fs bs).map (List.map (Slot.change (sub σ))) :=
  natural _ _ _ _ _

theorem accounting (s o : α) (fs : List (Field α)) (bs : List Bool)
    (xs : List (Slot α)) (ok : derive s o fs bs = some xs) :
    (xs.map sourceCount).sum = fs.length ∧ xs.length = fs.length + bs.count true := by
  induction fs generalizing bs xs with
  | nil => cases bs <;> simp [derive] at ok; subst xs; simp
  | cons a fs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases h : derive s o fs bs with
      | none => cases a <;> cases b <;> simp [derive,h] at ok
      | some ys =>
        have ⟨l,r⟩ := ih bs ys h
        cases a <;> cases b <;> simp [derive,h,emitField] at ok <;>
          subst xs <;> simp [sourceCount,l,r] <;> omega

-- A sealed key is local to a single checked environment, including
-- instantiation. The numeric token is a parameter, not a freshness proof.
structure Ref where
  environment : Nat
  key : YutaLang.Rows.Key
  deriving DecidableEq

def Ref.row (s : Ref) (j : YutaRun.Direct.Tag s.key.root.decl) :
    Except String (List (Field Ref)) := do
  let types ← s.key.fields j
  let fields := YutaRun.Direct.row s.key.root.decl j
  unless fields.length == types.length do throw "layout"
  (fields.zip types).mapM fun (field,t) => do
    match field with
    | .child =>
      unless t = s.key do throw "nonuniform recursion"
      return .child
    | .param => return .stored (.pass .linear) ⟨s.environment,t⟩

theorem refSeparation (a b : Ref) (h : a.environment ≠ b.environment ∨ a.key ≠ b.key) :
    a ≠ b := by
  intro e; subst b; simp at h
end UK0

namespace UK0
variable {α : Type}
def liveField : Field α → Bool
  | .stored b _ => b.live
  | .child => true

-- Projection to a positional presence bit forgets the chosen traversal.
def presence : List (Slot α) → List Bool
  | [] => []
  | .source _ _ :: .result _ :: xs => true :: presence xs
  | x :: xs => delivered x :: presence xs

-- Record one bit per original position. The extra result follows an
-- index. Using a tagged slot avoids mistaking an ordinary index for it.
def mask : List (Slot α) → List Bool
  | [] => []
  | .source _ _ :: .result _ :: xs => true :: mask xs
  | _ :: xs => false :: mask xs

def Proper : List (Slot α) → Prop
  | [] | .source .. :: _ => True
  | _ => False

theorem recover (s o : α) (fs : List (Field α)) (bs : List Bool)
    (xs : List (Slot α)) (ok : derive s o fs bs = some xs) :
    Proper xs ∧ mask xs = bs ∧ presence xs = fs.map liveField := by
  induction fs generalizing bs xs with
  | nil => cases bs <;> simp [derive] at ok; subst xs; exact ⟨trivial,rfl,rfl⟩
  | cons f fs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases h : derive s o fs bs with
      | none => cases f <;> cases b <;> simp [derive,h] at ok
      | some ys =>
        obtain ⟨p,m,v⟩ := ih bs ys h
        cases ys with
        | nil =>
          cases f <;> cases b <;> simp [derive,h,emitField] at ok <;>
            subst xs <;> simp [Proper,mask,presence,liveField,delivered,← m,← v,YutaUsage.Mode.live]
        | cons t ts =>
          cases t with
          | result => contradiction
          | source =>
            cases f <;> cases b <;> simp [derive,h,emitField] at ok <;>
              subst xs <;> constructor <;> first | trivial | exact ⟨congrArg (List.cons _) m,congrArg (List.cons _) v⟩
end UK0

namespace UK0
variable {α : Type}

def originalType : Slot α → Option α
  | .source _ a => some a
  | .result _ => none

def fieldType (s : α) : Field α → α
  | .stored _ a => a
  | .child => s

-- Stronger than the total count: erasing the inserted results recovers
-- the original ordered types, even for heterogeneous rows.
theorem originalOrder (s o : α) (fs : List (Field α)) (bs : List Bool)
    (xs : List (Slot α)) (ok : derive s o fs bs = some xs) :
    xs.filterMap originalType = fs.map (fieldType s) := by
  induction fs generalizing bs xs with
  | nil => cases bs <;> simp [derive] at ok; subst xs; rfl
  | cons a fs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases h : derive s o fs bs with
      | none => cases a <;> cases b <;> simp [derive,h] at ok
      | some ys =>
        cases a <;> cases b <;> simp [derive,h,emitField] at ok <;>
          subst xs <;> simp [List.filterMap_cons,originalType,fieldType,ih bs ys h]
end UK0
