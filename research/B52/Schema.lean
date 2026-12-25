import research.GeneratedRows
import research.ElimPrinciples

/- B5.2. Reuse Direct's declaration grammar, branch checker and VM.
   Unlike a uniform Kind, one schedule can both inspect and recurse. -/
namespace B52
open YutaCore YutaUsage YutaRun Direct Direct.Elim
variable {d : Decl} {ds : List Decl}

inductive Op where
  | payload | keep | down
  deriving Repr, DecidableEq

def Op.field : Op → Field
  | .payload => .param
  | _ => .child

def Op.gap : Op → Nat
  | .down => 2
  | _ => 1

-- Positions refer to the original fields (including payloads).
abbrev Policy (d : Decl) := Tag d → Nat → Bool

def schedule (p : Nat → Bool) : List Field → List Op
  | [] => []
  | b::bs => (match b with
    | .param => .payload
    | .child => if p 0 then .down else .keep) :: schedule (p ∘ Nat.succ) bs

def plan (p : Policy d) (j : Tag d) := schedule (p j) (row d j)

@[simp] theorem shape (p : Nat → Bool) (bs : List Field) :
    (schedule p bs).map Op.field = bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [schedule, ih] <;> first | rfl | split <;> rfl

@[simp] theorem original (p : Policy d) (j : Tag d) :
    (plan p j).map Op.field = row d j := shape _ _

theorem decreasing (p : Policy d) (j : Tag d) (xs : List Value)
    (h : (Op.down,x) ∈ (plan p j).zip xs) :
    sizeOf x < sizeOf (node d j xs) := by
  apply decreases (d := d)
  refine ⟨j,xs,rfl,?_⟩
  have aux (os : List Op) (ys : List Value) (m : (Op.down,x) ∈ os.zip ys) :
      (Field.child,x) ∈ (os.map Op.field).zip ys := by
    induction os generalizing ys with
    | nil => simp at m
    | cons o os ih =>
      cases ys with
      | nil => simp at m
      | cons y ys =>
        rcases List.mem_cons.mp m with e | t
        · cases e; exact .head _
        · exact .tail _ (ih _ t)
  simpa using aux _ _ h

def bindOp (g : Local) : Op → Local
  | .payload => extend .inspect g .param
  | .keep => extend .inspect g .child
  | .down => extend .fold g .child

abbrev ctx (t : Task d ds) (p : Policy d) (j : Tag d) :=
  (plan p j).foldl bindOp (initial t j)

def uniform (k : Kind) : Policy d := fun _ _ => match k with
  | .inspect => false
  | .fold => true

-- The legacy Task supplies only the parameter, motive and family context.
-- Its Kind is ignored. The plan is the sole choice of traversal.
theorem legacy (t : Task d ds) (j : Tag d) :
    ctx t (uniform t.kind) j = localCtx t j := by
  suffices ∀ (bs : List Field) (g : Local),
      (schedule (uniform (d := d) t.kind j) bs).foldl bindOp g =
      bs.foldl (extend t.kind) g from this _ _
  intro bs
  induction bs with
  | nil => intro; rfl
  | cons b bs ih =>
    intro g
    cases t with
    | mk k a M =>
      cases b <;> cases k <;> exact ih _

-- Generate the entire dependent method type. The parent mentions raw
-- indices; each recursive result is in scope for the body only.
def method (g : Local) : List Op → Term g.n
  | [] => g.result
  | .payload::os => .pi .once Binary.lin g.param (method (bindOp g .payload) os)
  | .keep::os => .pi .once Binary.lin g.selfTy (method (bindOp g .keep) os)
  | .down::os => .pi .once .index g.selfTy
      (.pi .once Binary.lin g.motive (method (bindOp g .down) os))

def close (g : Local) (os : List Op) (t : Term (os.foldl bindOp g).n) : Term g.n :=
  match os with
  | [] => t
  | .payload::bs => .lam .once Binary.lin g.param (close (bindOp g .payload) bs t)
  | .keep::bs => .lam .once Binary.lin g.selfTy (close (bindOp g .keep) bs t)
  | .down::bs => .lam .once .index g.selfTy
      (.lam .once Binary.lin g.motive (close (bindOp g .down) bs t))

def fill (g : Local) (f : Term g.n) :
    (os : List Op) → Term (os.foldl bindOp g).n
  | [] => f
  | .payload::bs => fill (bindOp g .payload) (.app (wk f) (.var (0 : Fin (g.n+1)))) bs
  | .keep::bs => fill (bindOp g .keep) (.app (wk f) (.var (0 : Fin (g.n+1)))) bs
  | .down::bs => fill (bindOp g .down) (.app (wk (wk f)) (.var (0 : Fin (g.n+2)))) bs

def widthOf : List Op → Nat
  | [] => 0
  | o::os => widthOf os + o.gap

theorem widthLaw (os : List Op) (g : Local) :
    (os.foldl bindOp g).n = g.n + widthOf os := by
  induction os generalizing g with
  | nil => rfl
  | cons o os ih =>
    rw [List.foldl_cons,ih,widthOf]
    cases o <;> simp [bindOp,extend,Local.field,Op.gap] <;> omega

def slots : List Op → List Code
  | [] => []
  | _::os => .slot (widthOf os) :: slots os

def expected (p : Policy d) (j : Tag d) :=
  let os := plan p j
  (slots os).foldl Code.app (.app (.slot (widthOf os + j.val)) .absent)

abbrev Source (t : Task d ds) (p : Policy d) := (j : Tag d) → Term (ctx t p j).n
abbrev Checked (t : Task d ds) (p : Policy d) := (j : Tag d) → Branch (ctx t p j)

def rebuild (t : Task d ds) (p : Policy d) : Source t p :=
  fun j => fill (initial t j) (initial t j).parent (plan p j)

def prepare (fuel : Nat) (t : Task d ds) (p : Policy d) (src : Source t p) :
    E (Checked t p) := do
  let g := Ctx.bind (scope (d::ds)) .index t.selfTy
  let _ ← (YutaCheck.context fuel g).mapError reprStr
  let _ ← (YutaCheck.formation fuel g t.motive).mapError reprStr
  let _ ← (YutaCheck.validate fuel t.motive).mapError reprStr
  collect (B := fun j => Branch (ctx t p j)) fun j => do
    let start := initial t j
    let os := plan p j
    let _ ← (YutaCheck.certify fuel start.ctx (close start os (src j)) (method start os)).mapError reprStr
    branch fuel (ctx t p j) (src j)
end B52
