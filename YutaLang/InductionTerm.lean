import YutaLang.Parser
import YutaRun.Shape
import research.UK25.Projection

/- Conditional proof of induction. The eliminator and the local laws are
   explicit arguments. No equality or eliminator is assumed by the kernel. -/
namespace YutaLang.InductionTerm
open YutaUsage
open UK2 (Binder Budgeted Ctx Request Solution checkBatch resources)

private def ix (x : String) (a : Expr) : Param := ⟨.once,.index,x,a⟩
private def lin (x : String) (a : Expr) : Param := ⟨.once,.pass .linear,x,a⟩
private def applyAll (f : Expr) (args : List Param) :=
  args.foldl (fun t p => .app t (.ref p.name)) f

private def goal (d : Expr) : Expr :=
  .app (.app (.ref "E") (.app (.ref "L") d)) (.app (.ref "R") d)

structure Arm where
  ctor : Param
  premise : Param
  localLaw : Param
  proof : Expr

private def arm (i : Nat) (fields : List YutaRun.Direct.Field) : Arm := Id.run do
  let args := fields.zipIdx.map fun (f,j) =>
    ix s!"x{j}" (.ref (if f == .child then "D" else "X"))
  let ctor := ix s!"c{i}" (bindParams false args (.ref "D"))
  let out := applyAll (.ref ctor.name) args
  let binders := fun (m : Expr → Expr) =>
    let ih := fields.zipIdx.filterMap fun (f,j) =>
      if f == .child then some (lin s!"ih{j}" (m (.ref s!"x{j}"))) else none
    match args ++ ih with
    | [] => []
    | a::rest => {a with calls := .many}::rest
  let mk := fun (name : String) (m : Expr → Expr) =>
    let ty := bindParams false (binders m) (m out)
    if args.isEmpty then lin name ty else Param.mk .once (.pass .reuse) name ty
  let law := mk s!"law{i}" goal
  let ps := binders goal
  return ⟨ctor,mk s!"case{i}" (.app (.ref "M") ·),law,
    bindParams true ps (applyAll (.ref law.name) ps)⟩

structure Scheme where
  parameters : List Param
  branches : List Param
  result : Expr
  body : Expr

def scheme (rows : List (List YutaRun.Direct.Field)) : Scheme := Id.run do
  let arms := rows.zipIdx.map fun (row,i) => arm i row
  let d := ix "d" (.ref "D")
  let obs := bindParams false [d] (.ref "W")
  let rel := bindParams false [ix "a" (.ref "W"),ix "b" (.ref "W")] (.univ 0)
  let motive := ix "M" (bindParams false [d] (.univ 0))
  let eliminator := lin "elim" (bindParams false (motive::arms.map (·.premise) ++ [d])
    (.app (.ref "M") (.ref "d")))
  let params := [ix "D" (.univ 0),ix "X" (.univ 0),ix "W" (.univ 0),
    ix "L" obs,ix "R" obs,ix "E" rel] ++ arms.map (·.ctor) ++ [eliminator]
  let m := bindParams true [d] (goal (.ref "d"))
  let body := arms.foldl (fun t a => Expr.app t a.proof) (Expr.app (.ref "elim") m)
  return ⟨params,arms.map (·.localLaw),bindParams false [d] (goal (.ref "d")),body⟩

-- Names become indices, newest first. Nothing else changes.
def lower (xs : List String) : Expr → E UK2.Expr
  | .univ i => return .univ i
  | .ref x => do
    let i := xs.idxOf x
    unless i < xs.length do throw s!"unknown name {x}"
    return .var i
  | .bind lam k b x a t => do
    let a ← lower xs a
    let t ← lower (x::xs) t
    return if lam then .lam k b a t else .pi k b a t
  | .sig b c x a t => return .sigma b c (← lower xs a) (← lower (x::xs) t)
  | .app f x => return .app (← lower xs f) (← lower xs x)
  | .pack s x y => return .pack (← lower xs s) (← lower xs x) (← lower xs y)
  | .split p w m x y t => do
    return .split (← lower xs p) (← lower (w::xs) m) (← lower (y::x::xs) t)

structure Certificate where
  type : UK2.Expr
  term : UK2.Expr
  checked : (Request.mk [] type).check {} term = .ok ()

def certify (s : Scheme) : E Certificate := do
  let ps := s.parameters ++ s.branches
  let a ← lower [] (bindParams false ps s.result)
  let t ← lower [] (bindParams true ps s.body)
  match h : (Request.mk [] a).check {} t with
  | .ok () => return ⟨a,t,h⟩
  | .error e => throw s!"induction term: {e}"

-- Package a checked closed proof beside one arbitrary linear value.
-- The context is A : U0, x : A, newest first.
abbrev liveMode := Mode.pass .linear
abbrev erasedMode := Mode.pass .erased
def frame : Ctx := [⟨liveMode,.var 0⟩,⟨.index,.univ 0⟩]
def attachedType (a : UK2.Expr) : UK2.Expr := .sigma liveMode erasedMode (.var 1) (UK2.lift 3 a)
def attached (c : Certificate) : UK2.Expr :=
  .pack (attachedType c.type) (.var 0) (UK2.lift 2 c.term)

structure Erased (c : Certificate) where
  uses : Budgeted (resources {} frame)
  checked : checkBatch {} frame [⟨attachedType c.type,attached c⟩] = .ok uses
  once : ∀ c : Fin 2, (uses.val 0).get c = 1
  silent : (uses.val 1).get 1 = 0

def erase (c : Certificate) : E (Erased c) :=
  match h : checkBatch {} frame [⟨attachedType c.type,attached c⟩] with
  | .error e => throw s!"induction erasure: {e}"
  | .ok u =>
    if p : (∀ c : Fin 2, (u.val 0).get c = 1) ∧ (u.val 1).get 1 = 0 then return ⟨u,h,p.1,p.2⟩
    else throw "proof changed runtime projection"

-- Each missing branch is a scoped requirement under the generic signature.
-- Do not assume the local law itself or the eliminator in that scope.
structure Hole where
  names : List String
  request : Request
  formed : request.form {} = .ok ()

def Hole.fill (h : Hole) (t : UK2.Expr) : E (Solution {} h.request) := h.request.fill {} t

def branchHole (s : Scheme) (i : Nat) : E Hole := do
  let some b := s.branches[i]? | throw "unknown induction branch"
  let mut ctx : Ctx := []
  let mut names := []
  for p in s.parameters.dropLast do
    ctx := ⟨p.mode,← lower names p.ty⟩::ctx
    names := p.name::names
  let q : Request := ⟨ctx,← lower names b.ty⟩
  match h : q.form {} with
  | .ok () => return ⟨names,q,h⟩
  | .error e => throw e

end YutaLang.InductionTerm
