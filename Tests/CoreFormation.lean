import YutaCore.Formation

namespace YutaCore.Tests
open YutaUsage
def lin : Mode := .pass .linear

-- A lambda is scoped, and has a function type, but is not itself a type.
def notType : Term 0 := .lam .once lin (.univ 0) (.var 0)
def badCtx : Ctx 1 := .bind .nil lin notType

example : Typed badCtx (.var 0) (wk notType) := .var 0

theorem malformed : ¬ IsType .nil notType := by
  intro h
  obtain ⟨_,_,ty,p⟩ := h.formed
  cases ty with
  | lam =>
    obtain ⟨_,_,eq,_,_⟩ := piHead p
    contradiction

example : ¬ HasType badCtx (.var 0) (wk notType) := by
  intro h
  cases h.context with
  | bind _ a => exact malformed a

-- An ill-typed argument disappears during beta. Conversion alone would
-- accidentally accept this annotation on U0.
def hidden : Term 0 :=
  .app (.lam .once .index (.univ 0) (.univ 1)) notType

theorem hiddenReduces : Path hidden (.univ 1) := .beta

example : AtType .nil (.univ 0) hidden :=
  ⟨_,.univ,hiddenReduces.join.flip⟩

theorem invalidExpected : ¬ HasType .nil (.univ 0) hidden := by
  intro h
  obtain ⟨_,_,ty,_⟩ := h.expected.formed
  cases ty with
  | app f head x e =>
    cases f with
    | lam =>
      obtain ⟨_,_,eq,d,_⟩ := piHead head
      cases eq
      exact malformed ⟨0,_,x,e.trans d.join.flip⟩

-- A well-typed argument in the same position permits conversion.
def aliasTy : Term 0 :=
  .app (.lam .once .index (.univ 1) (.var 0)) (.univ 0)

theorem aliasForm : IsType .nil aliasTy :=
  ⟨1,_,.app (.lam .univ .refl (.var 0)) .refl .univ Path.refl.join,Path.refl.join⟩

def leftCtx : Ctx 1 := .bind .nil lin aliasTy
def rightCtx : Ctx 1 := .bind .nil lin (.univ 0)

theorem aliases : ContextEq leftCtx rightCtx :=
  (ContextEq.refl .nil).bind lin aliasForm ⟨1,_,.univ,Path.refl.join⟩ Path.beta.join

example : HasType rightCtx (.var 0) (wk aliasTy) :=
  aliases.transport (HasType.variable aliases.left 0)

example : ¬ ContextEq rightCtx (.bind .nil .index (.univ 0)) := by
  intro h
  have eq : lin = .index := h.modesEq 0
  contradiction

example : ¬ Join (Term.pi (n := 0) .once lin (.univ 0) (.var 0))
    (.pi .many lin (.univ 0) (.var 0)) := by
  intro h
  cases h.piParts.1

example : ¬ Join (Term.sigma (n := 0) .index lin (.univ 0) (.var 0))
    (.sigma .index (.pass .erased) (.univ 0) (.var 0)) := by
  intro h
  cases h.sigmaParts.2.1

-- Dependent pair (U1, U0) : Σ(A : U2). A. Repackage using both slots.
def sigTy : Term n := .sigma .index lin (.univ 2) (.var 0)
def packed : Term 0 := .pack sigTy (.univ 1) (.univ 0)
def repack : Term 0 := .split packed sigTy (.pack sigTy (.var 1) (.var 0))

theorem sigTyped (Γ : Ctx n) : Typed Γ sigTy (.univ 3) :=
  .sigma (i := 3) (j := 2) .univ .refl (.var 0) .refl

theorem packedTyped : Typed .nil packed sigTy :=
  .pack (sigTyped _) .refl .refl .univ Path.refl.join .univ Path.refl.join

theorem repackTyped : HasType .nil repack sigTy := by
  have h : Typed .nil repack (inst sigTy packed) :=
    .split packedTyped .refl (sigTyped _) .refl
      (.pack (sigTyped _) .refl .refl (.var 1) Path.refl.join (.var 0) Path.refl.join)
      Path.refl.join
  exact h.inContext .nil

example : HasType .nil packed sigTy := repackTyped.preserve .openPair

-- Changing a binder annotation by reduction also changes the type seen
-- by the bound variable. The original type remains a valid expected type.
example : HasType .nil notType (.pi .once lin aliasTy (wk aliasTy)) := by
  obtain ⟨_,_,a,i⟩ := aliasForm.formed
  have h : Typed .nil (.lam .once lin aliasTy (.var 0))
      (.pi .once lin aliasTy (wk aliasTy)) := .lam a i (.var 0)
  exact (h.inContext .nil).preserve (.lam .beta .refl)

-- Substitute the pair components into an open context with dependent slots.
def pairCtx : Ctx 2 := .bind (.bind .nil .index (.univ 2)) lin (.var 0)

theorem fillPair : TypedSub pairCtx .nil (both (.univ 1) (.univ 0)) :=
  ⟨.bind (.bind .nil ⟨3,_,.univ,Path.refl.join⟩) ⟨2,_,.var 0,Path.refl.join⟩,
   .nil, pairMap (B := .var 0) ⟨_,.univ,Path.refl.join⟩ ⟨_,.univ,Path.refl.join⟩⟩

example : HasType .nil (.univ 0) (.univ 1) :=
  (HasType.variable fillPair.source 0).substitute fillPair

end YutaCore.Tests
