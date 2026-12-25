import research.B53.Check
import YutaRun.Machine

namespace B54
open YutaRun (Code)
open YutaRun.Direct (Tag row)
open B53 (IR Key Routes Pos)

-- Raising only free positions is essential inside nested methods.
def raise (n : Nat) (cut : Nat) : Code → Code
  | .slot i => .slot (if i < cut then i else i+n)
  | .lam b t => .lam b (raise n (cut+1) t)
  | .app f x => .app (raise n cut f) (raise n cut x)
  | .pair a b => .pair (raise n cut a) (raise n cut b)
  | .split a b => .split (raise n cut a) (raise n (cut+2) b)
  | .absent => .absent

def lambdas : Nat → Code → Code
  | 0,t => t
  | n+1,t => .lam true (lambdas n t)

-- A constructor stores a closed selector and a strict right-nested product.
-- A live terminator permits nullary constructors without fabricating a field.
def selector (n : Nat) (j : Fin n) := lambdas n (.slot (n-1-j.val))
def endFields : Code := .pair .absent .absent
def fields (xs : List Code) := xs.foldr Code.pair endFields

def openFields : Nat → Code → Code
  | 0,t => t
  | n+1,t => .split (.slot 0) (openFields n t)

-- In the selected method, before unpacking: payload, payload, tag, subject, self.
-- Each split pushes a residual payload and the next field, newest first.
def method (os : List B52.Op) (body : Code) : Code :=
  let n := os.length
  let self := Code.slot (4+2*n)
  let descend := Code.app self self
  let out := os.zipIdx.foldl (fun f (o,i) =>
    let x := Code.slot (1+2*(n-1-i))
    if o == .down then Code.app (.app f .absent) (.app descend x)
    else .app f x) (raise (5+2*n) 0 body)
  .lam true (openFields n out)

-- Only the selected method is forced. Self application is confined to the
-- untyped target; recursive calls are generated solely for .down fields.
def loop (methods : List Code) (x : Code) : Code :=
  let pick := methods.foldl Code.app (.slot 1)
  let step := Code.lam true (.lam true (.split (.slot 0) (.app pick (.slot 0))))
  .app (.app (.lam true (.app (.slot 0) (.slot 0))) step) x

def lower : IR → Option Code
  | .missing => none
  | .off => some .absent
  | .var i => some (.slot i)
  | .lam b t => return .lam b (← lower t)
  | .app f a => return .app (← lower f) (← lower a)
  | .pair x y => return .pair (← lower x) (← lower y)
  | .split x t => return .split (← lower x) (← lower t)
  | .node k j xs => do
    let vs ← (List.finRange (row k.decl j).length).mapM fun i => lower (xs i)
    return .pair (selector _ j) (fields vs)
  | .fold k p arms x => do
    let bs ← (List.finRange k.decl.shape.rows.length).mapM fun j => do
      return method (B53.ops k p j) (← lower (arms j))
    return loop bs (← lower x)

-- Only the result of active inference on a closed term is an entry.
def compile (ds : List YutaRun.Direct.Decl) (t : B53.Term 0) : B53.E Code := do
  let a ← B53.infer ds true ⟨Fin.elim0,Fin.elim0⟩ t
  let some c := lower a.ir | throw "no runtime representation"
  return c

theorem suspension (b : Bool) (t : IR) (c : Code) (h : lower t = some c)
    (g : List YutaRun.Value) (n : Nat) :
    lower (.lam b t) = some (.lam b c) ∧
    YutaRun.eval (n+1) g (.lam b c) = .ok (.closure b c g) := by
  constructor
  · simp [lower,h]
  · rfl

theorem off (b : YutaUsage.Mode) (x : B53.Info n) (h : b.live = false) :
    lower (B53.emit b x) = some .absent := by simp [B53.emit,h,lower]

theorem needed (b : YutaUsage.Mode) (x : B53.Info n) (h : b.live = true)
    (miss : lower x.ir = none) : lower (B53.emit b x) = none := by
  simp [B53.emit,h,miss]
end B54
