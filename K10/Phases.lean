import K10.UseTree
import K10.Self

/- K10.6 experiment only. Test recognition of index positions on transparent
   terms. A successful index check never produces a runnable plan. -/
namespace Yuta.K10.Phases
open K7 K1 Mixed UseTree

inductive Policy where
  | baseline | callerOnly | guarded | fixed
  deriving DecidableEq

def view : View := fun t => reduce 64 t

-- This heuristic is intentionally tested against specialization below.
def family {n : Nat} : Term n → Bool
  | .univ _ => true
  | .pi _ _ _ b => family b
  | _ => false

def role (p : Policy) (b : Mode) (a : Term n) : Edge :=
  if b == .ghostReuse && (p == .fixed || (p != .baseline && family (view a))) then .index else .pass b

-- Collect *all* syntactic references under a zero-charge edge.
def refs {n : Nat} : Term n → UseTree.Tree n
  | .univ _ => .nil
  | .var i => .var i
  | .pi _ _ a b | .lam _ _ a b | .sigma _ _ a b => .add (refs a) (.bind (refs b))
  | .app f x => .add (refs f) (refs x)
  | .pack s a b => .add (refs s) (.add (refs a) (refs b))
  | .split t r b => .add (refs t) (.add (.bind (refs r)) (.bind (.bind (refs b))))

theorem refsRen (ρ : Ren n m) (t : Term n) :
    refs (ren ρ t) = UseTree.rename ρ (refs t) := by
  induction t generalizing m <;> simp_all [refs,ren,UseTree.rename]

theorem refsUnder (s : Sub n m) :
    (fun i => refs (under s i)) = liftSub (fun j => refs (s j)) := by
  funext i
  cases i using Fin.cases <;> simp [under,liftSub,wk,refsRen,refs]

theorem refsSub (s : Sub n m) (t : Term n) :
    refs (sub s t) = UseTree.subst (fun i => refs (s i)) (refs t) := by
  induction t generalizing m <;> simp_all [sub,refs,UseTree.subst,refsUnder]

theorem mentionsSub (s : Sub n m) (t : Term n) :
    mentions (refs (sub s t)) =
      act (columns (fun _ => (1 : Q)) (fun i => refs (s i))) (mentions (refs t)) := by
  rw [refsSub]
  exact matrix _ _ _

def indexTree (t : Term n) := UseTree.Tree.scale .index (refs t)

def analyze (p : Policy) {n : Nat} (g : Ctx n) :
    Term n → Option (UseTree.Tree n × Plan n)
  | t@(.univ _) | t@(.pi ..) | t@(.sigma ..) => some (indexTree t,.missing)
  | .var i => some (.var i,.var i)
  | .lam k b a t => do
    let (z,q) ← analyze p (.bind g b a) t
    let d := demand z
    guard (within b (d 0))
    if (p == .guarded || p == .fixed) && role p b a == .index then
      guard ((d 0).get 0 = 0)
    guard (k = .many → Dup (modes g) (fun i => d i.succ))
    return (.add (indexTree a) (.bind z),.lam (live b) q)
  | .app f x => do
    let .pi _ b a _ ← view <$> inferWith view g f | none
    let (u,q) ← analyze p g f
    match role p b a with
    | .index => return (.add u (indexTree x),q)
    | .pass _ =>
      let (v,r) ← analyze p g x
      return (.add u (.scale (.pass b) v),if live b then .app q r else q)
  | .pack s x y => do
    let .sigma b c _ _ := view s | none
    let (u,q) ← analyze p g x
    let (v,r) ← analyze p g y
    return (.add (indexTree s) (.add (.scale (.pass b) u) (.scale (.pass c) v)),
      .pack (live b) (live c) q r)
  | .split x m t => do
    let .sigma b c a f ← view <$> inferWith view g x | none
    let (u,q) ← analyze p g x
    let (v,r) ← analyze p (.bind (.bind g b a) c f) t
    guard (within c (demand v 0) && within b (demand v 1))
    return (.add u (.add (.bind (indexTree m)) (.bind (.bind v))),.split (live b) (live c) q r)

def inspect (p : Policy) (t : Term 0) : Option (Plan 0) := do
  guard (contracts view t)
  let _ ← inferWith view .nil t
  let (_,plan) ← analyze p .nil t
  return plan

structure Input where
  ty : Term 0
  body : Term 0

def readDecl (ds : Self.Defs) (d : Self.Decl) : Except String Input := do
  let a ← Self.lower ds [] 0 d.ty
  let t ← Self.lower ds [] 0 d.body
  let some (.univ _) := view <$> inferWith view .nil a | throw "not type"
  unless contracts view a && contracts view t do throw "contract"
  let some actual := inferWith view .nil t | throw "ill typed"
  unless view actual = view a do throw "signature"
  return ⟨a,t⟩

def readOne (ds : Self.Defs) (s : String) : Option Input := do
  let [d] ← (Self.source.run s).toOption | none
  (readDecl ds d).toOption

-- Only accepts a previously typechecked Input from readDecl in these tests.
-- Index-only bindings do not get an entry point in the runtime.
def checkSource (p : Policy) (ds : Self.Defs) (s : String) (asIndex := false) : Bool :=
  match readOne ds s with
  | none => false
  | some d => if asIndex then family (view d.ty) else (inspect p d.body).isSome
end Yuta.K10.Phases
