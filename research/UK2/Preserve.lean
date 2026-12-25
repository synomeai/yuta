import research.UK2.Request
import research.UK2.Bridge

namespace UK2
open Expr

-- Congruence and change of equality witnesses are ordinary elimination.
def congruent (src dst : String) (a : Expr) (f : Expr → Expr) (proof : Expr) : Expr :=
  let m := lam .many .index a (lam .many .index a
    (lam .many .index (.fam src [.var 1,.var 0]) (.fam dst [f (.var 2),f (.var 1)])))
  elim src [[false]] m [lam .once .index a (reflAt dst (f (.var 0)))] proof

-- Generate a proof of full structural identity for a closed endomorphism
-- over a family with constants and unary recursive constructors.
def identityProof (d : Env) (id eqName : String) (fn : Expr) : E Expr := do
  let f ← family d id
  let a := fam id []
  unless f.indices.isEmpty do throw "expected unindexed family"
  let eqEnv ← equality d eqName a
  let m := lam .many .index a (.fam eqName [.app (lift 1 fn) (.var 0),.var 0])
  let branches ← f.rows.zipIdx.mapM fun (r,j) => do
    match r.fields with
    | [] => pure (reflAt eqName (.intro id j []))
    | [.child (.pass .linear) []] =>
      pure (congruent eqName eqName a (fun t => .intro id j [t]) (.var 0))
    | _ => throw "expected nullary or unary recursive constructor"
  let body ← derive eqEnv [⟨lin,a⟩] id .recurse m (.var 0) branches
  let cert := lam .once lin a body
  let goal : Request := ⟨[],.pi .once lin a (.app m (.var 0))⟩
  discard <| goal.fill eqEnv cert
  return cert

def verifyIdentity (src : String) : E Expr := do
  let file ← YutaLang.Rows.parseRows src
  let cs := (← YutaLang.Rows.elaborate 256 file).constructions
  let [c] := cs | throw "expected one closed function"
  unless c.dom == c.cod do throw "expected endomorphism"
  let t ← Bridge.register 64 {} c.dom
  let (e,n) ← Bridge.body t.env cs c c.body [.var 0] [] []
  let a := Bridge.ty c.dom
  let fn := lam .many lin a e
  discard <| Bridge.compare cs c fn n
  discard <| Request.fill ⟨[],pi .many lin a a⟩ t.env fn
  identityProof t.env c.dom.label "Identity" fn
end UK2
