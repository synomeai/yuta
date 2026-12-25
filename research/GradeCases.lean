import research.GradeContracts
import YutaRun.Machine

namespace GradeContracts
open YutaCore YutaUsage YutaRun

-- Keep the public AST to compare derivations. All binder-side resource
-- decisions below use grades; type synthesis and conversion are unchanged.
inductive ByGrade : {n : Nat} → Ctx n → Bool → Term n → Plan n → Prop where
  | skip : ByGrade Γ false t .missing
  | univ : ByGrade Γ true (.univ i) .missing
  | pi : ByGrade Γ true (.pi k b a t) .missing
  | sigma : ByGrade Γ true (.sigma b c a t) .missing
  | var : ByGrade Γ true (.var i) (.var i)
  | lam : ByGrade (.bind Γ b A) true t p → Accept b.weight (p.demand 0) →
      (k = .many → ∀ i, Old (ceiling Γ i) (p.demand i.succ)) →
      ByGrade Γ true (.lam k b A t) (.lam b p)
  | app : Typed Γ f F → Path F (.pi k b A B) →
      ByGrade Γ true f p → ByGrade Γ (consumes b.weight) x q →
      ByGrade Γ true (.app f x) (.app b p q)
  | pack : Path S (.sigma b c A B) →
      ByGrade Γ (consumes b.weight) x p → ByGrade Γ (consumes c.weight) y q →
      ByGrade Γ true (.pack S x y) (.pack b c p q)
  | split : Typed Γ r R → Path R (.sigma b c A B) →
      ByGrade Γ true r p → ByGrade (.bind (.bind Γ b A) c B) true t q →
      Accept b.weight (q.demand 1) → Accept c.weight (q.demand 0) →
      ByGrade Γ true (.split r M t) (.split b c p q)

variable {g : Ctx n} {t a : Term n} {p : Plan n} {active : Bool}
@[simp] theorem consumes_eq (b : Mode) : consumes b.weight = b.consumes := (flags b).2.1
@[simp] theorem on_eq (b : Mode) : on b.weight = b.live := (flags b).1

theorem uses : ByGrade g active t p ↔ Uses g active t p := by
  constructor
  · intro h
    induction h with
    | skip => exact .skip
    | univ => exact .univ
    | pi => exact .pi
    | sigma => exact .sigma
    | var => exact .var
    | lam _ f c u => exact .lam u ((fits _ _).mp f) c
    | app ty e _ _ u v => exact .app ty e u (by simpa using v)
    | pack e _ _ u v => exact .pack e (by simpa using u) (by simpa using v)
    | split ty e _ _ l r u v => exact .split ty e u v ((fits _ _).mp l) ((fits _ _).mp r)
  · intro h
    induction h with
    | skip => exact .skip
    | univ => exact .univ
    | pi => exact .pi
    | sigma => exact .sigma
    | var => exact .var
    | lam _ f c u => exact .lam u ((fits _ _).mpr f) c
    | app ty e _ _ u v => exact .app ty e u (by simpa using v)
    | pack e _ _ u v => exact .pack e (by simpa using u) (by simpa using v)
    | split ty e _ _ l r u v => exact .split ty e u v ((fits _ _).mpr l) ((fits _ _).mpr r)

theorem sameAcceptance : Accepted g t a p ↔ HasType g t a ∧ ValidCtx g ∧ Valid t ∧ Valid a ∧
    ByGrade g true t p ∧ budget (ceiling g) p.demand := by rw [uses,acceptance]

def project : {n : Nat} → Plan n → Option Code
  | _, .missing => none
  | _, .var i => some (.slot i.val)
  | _, .lam b p => return .lam (on b.weight) (← project p)
  | _, .app b f x => do
    let fn ← project f
    if on b.weight then return .app fn (← project x)
    return .app fn .absent
  | _, .pack b c a d => do
    let l ← if on b.weight then project a else some .absent
    let r ← if on c.weight then project d else some .absent
    return .pair l r
  | _, .split _ _ p t => return .split (← project p) (← project t)

theorem sameCode (p : Plan n) : project p = emit p := by
  induction p <;> simp [project,emit, *]

theorem actual {fuel} (ok : YutaCheck.check fuel g t a = .ok p) :
    ByGrade g true t p ∧ budget (ceiling g) p.demand ∧ project p = emit p :=
  let h := (sameAcceptance.mp (YutaCheck.sound ok)).2.2.2.2
  ⟨h.1,h.2,sameCode p⟩

-- E3: identical demand need not preserve order.
def l := Mode.pass .linear
def e := Mode.pass .erased
def u := Mode.pass .reuse
def base := Ctx.bind .nil .index (.univ 0)
def two := Ctx.bind (.bind base l (.var 0)) l (.var 1)
def out : Term 3 := .sigma l l (.var 2) (.var 3)
def ordered (i j : Fin 3) : Plan 3 := .pack l l (.var i) (.var j)
theorem orderInput (i j : Fin 3) (h : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) :
    YutaCheck.check 32 two (.pack out (.var i) (.var j)) out = .ok (ordered i j) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
example : (ordered 0 1).demand = (ordered 1 0).demand ∧
    project (ordered 0 1) ≠ project (ordered 1 0) := by
  constructor
  · funext i; exact Rig.ac _ _
  · intro h; contradiction

-- One runtime use plus one erased use of a reusable function.
def fn : Term 1 := .pi .many l (.var 0) (.var 1)
def shared := Ctx.bind base u fn
def output (b : Mode) : Term 2 := .sigma l b (wk fn) (wk (wk fn))
def make (b : Mode) : Term 2 := .pack (output b) (.var 0) (.var 0)
def usesTwice (b : Mode) : Plan 2 := .pack l b (.var 0) (.var 0)
example : YutaCheck.check 32 shared (make e) (output e) = .ok (usesTwice e) := rfl
example : YutaCheck.check 32 shared (make l) (output l) = .ok (usesTwice l) := rfl
example : Accept mix ((usesTwice e).demand 0) ∧ ¬ Accept mix ((usesTwice l).demand 0) :=
  by decide
example : project (usesTwice e) = some (.pair (.slot 0) .absent) ∧
    project (usesTwice l) = some (.pair (.slot 0) (.slot 0)) := ⟨rfl,rfl⟩

-- Fold branch: the child occurs as an index but only the result is read.
def family := Ctx.bind base .index (.pi .many .index (.var 0) (.univ 0))
def branch := Ctx.bind (.bind family .index (.var 1)) l (.app (.var 1) (.var 0))
theorem foldBranch : ByGrade branch true (.var 0) (.var 0) ∧
    budget (ceiling branch) (Plan.var 0).demand ∧ project (.var (0 : Fin 4)) = some (.slot 0) :=
  actual (t := .var 0) (a := .app (.var 2) (.var 1)) (fuel := 32) rfl

end GradeContracts
