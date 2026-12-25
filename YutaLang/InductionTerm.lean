import YutaLang.Lower
import YutaCheck.Kernel
import YutaRun.Direct

/- Conditional proof of induction. The eliminator and the local laws are
   explicit arguments. No equality or eliminator is assumed by the kernel. -/
namespace YutaLang.InductionTerm
open YutaCore YutaUsage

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

structure Certificate where
  type : Term 0
  term : Term 0
  checked : (Requirement.mk .nil type).Solution term

def certify (s : Scheme) : E Certificate := do
  let ps := s.parameters ++ s.branches
  let a ← lower [] [] 0 (bindParams false ps s.result)
  let t ← lower [] [] 0 (bindParams true ps s.body)
  let p ← (YutaKernel.check 512 ⟨.nil,a⟩ t).mapError fun e => s!"induction term: {repr e}"
  return ⟨a,t,p⟩

open YutaRun (emit Code)

-- Package a checked closed proof beside one arbitrary linear value.
-- The first two slots are A : U0, x : A.
abbrev liveMode := Mode.pass .linear
abbrev erasedMode := Mode.pass .erased
def frame : Ctx 2 := .bind (.bind .nil .index (.univ 0)) liveMode (.var 0)
def attachedType (a : Term 0) : Term 2 :=
  .sigma liveMode erasedMode (.var 1) (ren Fin.elim0 a)
def attached (c : Certificate) : Term 2 :=
  .pack (attachedType c.type) (.var 0) (ren Fin.elim0 c.term)

def runtime : Code := .pair (.slot 0) .absent

structure Erased (c : Certificate) where
  checked : (Requirement.mk frame (attachedType c.type)).Solution (attached c)
  projection : emit checked.val = some runtime

def erase (c : Certificate) : E (Erased c) := do
  let p ← (YutaKernel.check 512 ⟨frame,attachedType c.type⟩ (attached c)).mapError
    fun e => s!"induction erasure: {repr e}"
  if h : emit p.val = some runtime then return ⟨p,h⟩
  else throw "proof changed runtime projection"


-- Each missing branch is a scoped requirement under the generic signature.
-- Do not assume the local law itself or the eliminator in that scope.
structure Hole where
  n : Nat
  names : List String
  request : Requirement n
  formed : request.Formed

def Hole.fill (h : Hole) (t : Term h.n) : E (h.request.Solution t) :=
  (YutaKernel.check 512 h.request t).mapError reprStr

def branchHole (s : Scheme) (i : Nat) : E Hole := do
  let some b := s.branches[i]? | throw "unknown induction branch"
  let mut scope : (n : Nat) × Ctx n × List String := ⟨0,.nil,[]⟩
  for p in s.parameters.dropLast do
    let ⟨n,ctx,names⟩ := scope
    let a ← lower [] names n p.ty
    scope := ⟨n+1,.bind ctx p.mode a,p.name::names⟩
  let ⟨n,ctx,names⟩ := scope
  let q : Requirement n := ⟨ctx,← lower [] names n b.ty⟩
  let h ← (YutaKernel.checkRequirement 512 q).mapError reprStr
  return ⟨n,names,q,h.down⟩

end YutaLang.InductionTerm
