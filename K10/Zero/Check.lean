import K10.Zero.Theory
import K10.Self

/- No inference of roles from normalized domains. The same contracts are
   inspected in the caller, the binder and the fields of a dependent pair. -/
namespace Yuta.K10.Z
open UseTree K1

def norm : View := fun t => reduce 64 t

def permits (b : Mode) (a : Term n) : Bool :=
  match b with
  | .index => true
  | .pass m => !K7.many m || shareable (norm a)

def contracts {n : Nat} : Term n → Bool
  | .var _ | .univ _ => true
  | .pi _ b a t | .lam _ b a t => permits b a && contracts a && contracts t
  | .app f x => contracts f && contracts x
  | .sigma b c a t => permits b a && permits c t && contracts a && contracts t
  | .pack s x y => contracts s && contracts x && contracts y
  | .split x r t => contracts x && contracts r && contracts t

def live : Mode → Bool
  | .index => false
  | .pass b => K7.live b

def accepts : Mode → D → Bool
  | .index, d => decide (d.get 0 = 0)
  | .pass b, d => K7.within b d

theorem accepts_iff (b : Mode) (d : D) : accepts b d = true ↔ fits b d := by
  cases b with
  | pass => rfl
  | index =>
    simp only [accepts,fits,decide_eq_true_eq]
    constructor
    · intro h
      apply Grade.ext
      intro i
      have bound := d.ordered 0 i (by omega)
      rw [h] at bound
      change d.get i = (0 : Q)
      generalize d.get i = a at *
      cases a <;> first | rfl | contradiction
    · intro h; rw [h]; rfl

-- Stored at erased positions: type formation has already checked the whole
-- source. The consumption tree only records contributions to the budget.
abbrev Result (n : Nat) := UseTree.Tree n × K7.Plan n
def argument (b : Mode) (x : Unit → Option (Result n)) : Option (Result n) :=
  if b == .index then some (.nil,.missing) else x ()

def scan {n : Nat} (g : Ctx n) : Term n → Option (Result n)
  | .univ _ | .pi .. | .sigma .. => some (.nil,.missing)
  | .var i => some (.var i,.var i)
  | .lam k b a t => do
    let (x,q) ← scan (.bind g b a) t
    guard (accepts b (demand x 0))
    guard (k = .many → ∀ i, (weight (modes g i)).get 0 = .many ∨ (demand x i.succ).get 0 = 0)
    return (.bind x,.lam (live b) q)
  | .app f x => do
    let .pi _ b _ _ ← norm <$> inferWith norm g f | none
    let (u,q) ← scan g f
    let (v,r) ← argument b (fun _ => scan g x)
    return (.add u (.scale b v),if live b then .app q r else q)
  | .pack s x y => do
    let .sigma b c _ _ := norm s | none
    let (u,q) ← argument b (fun _ => scan g x)
    let (v,r) ← argument c (fun _ => scan g y)
    return (.add (.scale b u) (.scale c v),.pack (live b) (live c) q r)
  | .split x _ t => do
    let .sigma b c a f ← norm <$> inferWith norm g x | none
    let (u,q) ← scan g x
    let (v,r) ← scan (.bind (.bind g b a) c f) t
    guard (accepts c (demand v 0) && accepts b (demand v 1))
    return (.add u (.bind (.bind v)),.split (live b) (live c) q r)

def check (t : Term 0) : Option (Term 0 × K7.Plan 0) := do
  guard (contracts t)
  let a ← inferWith norm .nil t
  let (_,q) ← scan .nil t
  return (a,q)

theorem checked {t a : Term 0} {q : K7.Plan 0} (h : check t = some (a,q)) :
    Conv.Typed .nil t a ∧ contracts t = true ∧ ∃ u, scan .nil t = some (u,q) := by
  unfold check at h
  cases h1 : inferWith norm .nil t <;> cases h2 : scan .nil t <;>
    simp [guard,h1,h2] at h
  split at h <;> try contradiction
  rename_i ok
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨Conv.sound (view := norm) (fun a => Conv.reduces 64 a) h1,ok,_,rfl⟩

-- Checking a family alone grants no runtime plan. Its body is expanded
-- and rechecked at every use site, including ordinary proof positions.
def family {n : Nat} : Term n → Bool
  | .univ _ => true
  | .pi _ _ _ t => family t
  | _ => false

def executable (t : Term 0) : Option K7.Code := do
  let (_,plan) ← check t
  K7.emit (K7.layout .nil) plan

open Std.Internal.Parsec Std.Internal.Parsec.String
def parse := Self.sourceWith ((kw "index" *> pure Edge.index) <|> (Edge.pass <$> Self.mode))

abbrev Defs := List (String × Term 0)

def lower (ds : Defs) (xs : List String) (n : Nat) : Self.RawF Mode → Except String (Term n)
  | .ref "U0" => pure (.univ 0)
  | .ref "U1" => pure (.univ 1)
  | .ref "U2" => pure (.univ 2)
  | .ref x => do
    let i := xs.idxOf x
    if h : i < n then return .var ⟨i,h⟩
    let some t := ds.lookup x | throw s!"unknown {x}"
    return ren Fin.elim0 t
  | .bind lam c u x a b => do
    let A ← lower ds xs n a
    let B ← lower ds (x::xs) (n+1) b
    return if lam then .lam c u A B else .pi c u A B
  | .sig u v x a b => do
    return .sigma u v (← lower ds xs n a) (← lower ds (x::xs) (n+1) b)
  | .app f a => do return .app (← lower ds xs n f) (← lower ds xs n a)
  | .pack s a b => do return .pack (← lower ds xs n s) (← lower ds xs n a) (← lower ds xs n b)
  | .split p r x y b => do
    return .split (← lower ds xs n p) (ren Fin.succ (← lower ds xs n r))
      (← lower ds (y::x::xs) (n+2) b)

inductive Phase where
  | formation | value
  deriving DecidableEq

def add (phase : Phase) (ds : Defs) (d : Self.DeclF Mode) : Except String Defs := do
  if (ds.lookup d.label).isSome then throw "duplicate"
  let a ← lower ds [] 0 d.ty
  let t ← lower ds [] 0 d.body
  let some (.univ _) := norm <$> inferWith norm .nil a | throw "expected type"
  unless contracts a && contracts t do throw "contract"
  let some actual := inferWith norm .nil t | throw "typing"
  unless norm actual = norm a do throw "signature"
  match phase with
  | .formation => unless family (norm a) do throw "not family"
  | .value => unless (scan .nil t).isSome do throw "usage"
  return (d.label,t)::ds

def load (s : String) (ds : Defs := []) (phase := Phase.value) : Except String Defs := do
  let decls ← parse.run s
  decls.foldlM (fun acc d => (add phase acc d).mapError (fun e => s!"{d.label}: {e}")) ds

end Yuta.K10.Z
