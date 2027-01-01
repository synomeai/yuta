import Yuta.Kernel_NormalForm
import Yuta.Kernel_Expansion
import Yuta.Kernel_ComputeSoundness
import Yuta.Kernel_ReductionRequest

namespace Yuta.Term
open Expr

-- Only run after a closed request or a whole batch has passed its budget.
-- There are no slots left after expansion, so the usage bound is vacuous.
structure Replay (d : Env) (a t : Expr) extends Yuta.Metatheory.NormalForm (expanded d t) where
  original : Request.check ⟨[],expanded d a⟩ {d with globals := []} (expanded d t) = .ok ()
  checked : Request.check ⟨[],expanded d a⟩ {d with globals := []} term = .ok ()

def replay (d : Env) (a t : Expr) (fuel : Nat) : E (Replay d a t) := do
  let goal := Request.mk [] (expanded d a)
  let env := {d with globals := []}
  match src : goal.check env (expanded d t) with
  | .error msg => throw msg
  | .ok _ =>
    match run : computeAt fuel (expanded d t) with
    | .error msg => throw msg
    | .ok u =>
      if hn : normal u then
        match hu : goal.check env u with
        | .error msg => throw msg
        | .ok _ => return ⟨⟨u,Yuta.Metatheory.Compute.star run,hn⟩,src,hu⟩
      else throw "residual redex"

-- Spend the original frame once, before expanding any executable.
def checkProgram (d : Env) (executable proofs : List Part) (fuel : Nat) : E Unit := do
  discard <| checkBatch d [] (executable ++ proofs)
  for part in executable do
    discard <| replay d part.expected part.term fuel

structure Result (d : Env) (q : Request) (t : Expr) extends Replay d q.expected t where
  closed : q.ctx = []
  input : q.check d t = .ok ()

def Result.target {d : Env} {q : Request} {t : Expr} (_ : Result d q t) := expanded d q.expected

theorem Replay.unique {d a t} (x y : Replay d a t) : x.term = y.term :=
  x.toNormalForm.unique y.toNormalForm

theorem Result.unique {d : Env} {q : Request} {t : Expr} (x y : Result d q t) :
    x.term = y.term :=
  x.toReplay.unique y.toReplay

def evaluate (d : Env) (q : Request) (t : Expr) (fuel : Nat) : E (Result d q t) := do
  if ctx : q.ctx = [] then
    match h : q.check d t with
    | .error e => throw e
    | .ok _ => return ⟨← replay d q.expected t fuel,ctx,h⟩
  else throw "expected closed request"

#print axioms Result.unique

-- Require explicit constructor evidence at a data boundary. A stuck
-- eliminator cannot stand in for an inhabitant of an empty family.
structure Canonical (d : Env) (id : String) (ix : List Expr) (t : Expr) where
  result : Result d ⟨[],.fam id ix⟩ t
  decl : Family
  found : family d id = .ok decl
  tag : Fin decl.rows.length
  args : List Expr
  form : result.term = .intro id tag.val args

def dataValue (d : Env) (name : String) (ix : List Expr) (t : Expr) (fuel : Nat) :
    E (Canonical d name ix t) := do
  let r ← evaluate d ⟨[],.fam name ix⟩ t fuel
  match h : family d name with
  | .error e => throw e
  | .ok f =>
    match e : r.term with
    | .intro k j args =>
      if eq : k = name then
        if hj : j < f.rows.length then
          return ⟨r,f,h,⟨j,hj⟩,args,by simpa [eq] using e⟩
      throw "invalid data constructor"
    | _ => throw "not a constructor"

theorem emptyBoundary {d : Env} {name : String} {ix : List Expr} {t : Expr} {f : Family}
    (found : family d name = .ok f) (empty : f.rows = []) :
    ¬ Nonempty (Canonical d name ix t) := by
  rintro ⟨v⟩
  have eq := v.found
  rw [found] at eq
  have sameDecl : f = v.decl := Except.ok.inj eq
  have zero : v.decl.rows.length = 0 := by rw [← sameDecl,empty]; rfl
  have bad := v.tag.isLt
  omega

#print axioms emptyBoundary
end Yuta.Term

namespace Yuta.Term

end Yuta.Term
