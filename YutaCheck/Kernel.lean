import YutaCore.Requirement
import YutaCheck.Check

/-! Public checks for scoped terms and substitutions. No provider selection,
    proof search, registry, or link errors enter this API. -/
namespace YutaKernel
open YutaCore YutaUsage ModuleBoundary

abbrev Result := YutaCheck.Result
abbrev Issue := YutaCheck.Issue

def checkContext (fuel : Nat) (g : Ctx n) :
    Result (PLift (WellFormed g ∧ ValidCtx g)) := YutaCheck.context fuel g

/-- Construct a substitution endpoint from a successful context check.
    Its arity remains definitionally equal to the caller's n. -/
def scope (g : Ctx n) (h : PLift (WellFormed g ∧ ValidCtx g)) : Interface :=
  ⟨n,g,h.down.1,h.down.2⟩

def checkRequirement (fuel : Nat) (q : Requirement n) :
    Result (PLift q.Formed) := do
  let h ← checkContext fuel q.ctx
  let a ← YutaCheck.formation fuel q.ctx q.expected
  let v ← YutaCheck.validate fuel q.expected
  return ⟨h.down.1,h.down.2,a.down,v.down⟩

/-- Type synthesis is a query only. It does not validate the usage budget. -/
def infer (fuel : Nat) (g : Ctx n) (t : Term n) :
    Result {a // Typed g t a} := YutaCheck.infer fuel g t

def check (fuel : Nat) (q : Requirement n) (t : Term n) :
    Result (q.Solution t) :=
  YutaCheck.certify fuel q.ctx t q.expected

theorem check_eq (fuel : Nat) (q : Requirement n) (t : Term n) :
    (check fuel q t).map Subtype.val = YutaCheck.check fuel q.ctx t q.expected := by
  unfold check YutaCheck.check
  cases YutaCheck.certify fuel q.ctx t q.expected <;> rfl

/-- Joinability only. The caller must establish formation separately. -/
def convert (fuel : Nat) (a b : Term n) : Result (PLift (Join a b)) :=
  YutaCheck.convert fuel a b

private def collect {F : Fin n → Type} (f : (i : Fin n) → Result (F i)) :
    Result ((i : Fin n) → F i) :=
  match n with
  | 0 => .ok fun i => Fin.elim0 i
  | _+1 => do
    let x ← f 0
    let xs ← collect (fun i => f i.succ)
    return Fin.cases x xs

private structure Column (I O : Interface) (s : Sub O.n I.n) (i : Fin O.n) where
  typed : AtType I.ctx (s i) (sub s (lookup O.ctx i))
  valid : Valid (s i)
  plan : Plan I.n
  supplied : (ceiling O i).get 0 ≠ 0 → Uses I.ctx true (s i) plan

-- Per-column inference checks the specialized signature. The outer
-- declaration's usage weight is applied only in the joint matrix below.
private def column (fuel : Nat) (I O : Interface) (s : Sub O.n I.n)
    (i : Fin O.n) : YutaCheck.Result (Column I O s i) := do
  let ⟨ty,h⟩ ← infer fuel I.ctx (s i)
  let j ← convert fuel ty (sub s (lookup O.ctx i))
  let v ← YutaCheck.validate fuel (s i)
  if zero : (ceiling O i).get 0 = 0 then
    return ⟨⟨ty,h,j.down⟩,v.down,.missing,fun nz => False.elim (nz zero)⟩
  let ⟨p,u⟩ ← YutaCheck.scan fuel I.ctx (s i)
  return ⟨⟨ty,h,j.down⟩,v.down,p,fun _ => u⟩

private instance (x y : Demand n) : Decidable (Below x y) := by
  unfold Below
  infer_instance

/-- Check all output slots jointly. Success identifies the exact submitted
    substitution, including indices with no runtime demand. -/
def checkSubstitution (fuel : Nat) (I O : Interface) (s : Sub O.n I.n) :
    Result {f : Component I O // f.term = s} := do
  let cols ← collect (column fuel I O s)
  let r := fun i => (cols i).plan
  let m := Plan.columns r
  if lo : Below (Mode.low ∘ modes I.ctx) (act m (Mode.low ∘ modes O.ctx)) then
    if hi : Below (act m (ceiling O)) (ceiling I) then
      return ⟨⟨s,r,⟨O.formed,I.formed,fun i => (cols i).typed⟩,
        fun i => (cols i).valid, endpoints.mpr ⟨lo,hi⟩, fun i => (cols i).supplied⟩,rfl⟩
  throw (.rejected .budget)

end YutaKernel
