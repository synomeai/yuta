import research.UKModel.Steps
namespace UKModel.Lower
open UK2 UK2.Expr YutaLang.Model
open YutaLang.Rows (Node)

abbrev Lemmas := List (String × Part)

def requirePart (ps : Lemmas) (name : String) : E Part := do
  let some p := ps.lookup name | throw s!"unproved premise {name}"
  return p

private def direct (w : World) (ps : Lemmas) (name : String) (args script : Node) :
    E (Receipt w name) := do
  let (_,scope) ← telescope w args
  let ty ← target w name
  let (all,_) := openPi ty
  let g := all.drop (all.length - scope.g.length)
  let mut claim := ty
  for _ in g do
    let .pi _ _ _ b := claim | throw "parameters"
    claim := b
  let s := {scope with g}
  let useRule := applyLemma w s ps
  let rewriteWith := fun (scope : Scope) (rs : List Node) (goal : Expr) (finish : Expr → E Expr) => do
    let eqs ← rs.mapM fun n => do
      let rev := n matches .call "rev" [_]
      let p ← applyLemma w scope ps (match n with | .call "rev" [x] => x | _ => n)
      let eq ← asEquation w p.expected p.term
      return if rev then eq.reverse else eq
    rewriteProof eqs goal finish
  if let .call "derive" [.call "using" ns,code] := script then
    let names ← ns.mapM identOf
    unless names.eraseDups == names do throw "duplicate method"
    let methods ← names.mapM fun key => do
      let p ← requirePart ps key
      let .pi _ b a r := p.expected | throw "expected function"
      let .lam _ _ _ u := p.term | throw "expected abstraction"
      return (Binder.mk shared (pi .many b a r),lam .many b a u)
    let ctx := (methods.map Prod.fst).reverse
    let vars := names.zip ((List.range ctx.length).reverse.map fun j => Expr.var (j+g.length))
    let body ← Tactic.term ⟨w,g ++ ctx,s.vars ++ vars,[],ps,claim⟩ code
    return ← receipt w name (apps (closeLam (g ++ ctx) body) (methods.map Prod.snd))
  let body ← match script with
    | .call "derive" [code] => Tactic.term ⟨w,g,s.vars,[],ps,claim⟩ code
    | .call "induct" (n::arms) => do
      let some (.var i) := s.vars.lookup (← identOf n) | throw "unknown induction variable"
      let some ⟨_,.fam k []⟩ := g[i]? | throw "induction domain"
      if arms.isEmpty then equationFold w k (.var i) claim
      else
        let rows ← branches w k arms
        equationFold w k (.var i) claim fun j ob post => do
          let some (names,.call "rw" rs) := rows[j]? | throw "expected branch rewrites"
          unless names.length == ob.originals.length && !names.any (fun x => (s.vars.lookup x).isSome) do
            throw "invalid branch parameters"
          let next := s.extend ob.ctx (names.zip ob.originals.reverse)
          rewriteWith next rs post (resolveFields w ob.ctx)
    | .call "exact" [r] => do pure (← useRule r).term
    | .call "rw" rs => rewriteWith s rs claim (byConversion w)
    | .call "combine" [a,b] => do
      let .sigma m n x y := claim | throw "expected tensor"
      unless m == lin && n == lin do throw "expected linear fields"
      let u := (← useRule a).term
      let v := (← useRule b).term
      discard <| UK35.discharge w.d g [⟨x,u⟩,⟨subst [u] y,v⟩]
      pure (pack claim u v)
    | .call "auto" hints => do
      let xs ← hints.mapM fun h => do return (← useRule h).term
      let some p ← Request.solve ⟨g,claim⟩ w.d 5 xs | throw "unresolved obligation"
      pure p.val
    | _ => throw "unsupported proof step"
  receipt w name (closeLam g body)

def generate (w : World) (ps : Lemmas) (name : String) (args script : Node) : E (Receipt w name) := do
  match script with
  | .call "foldEquation" [] => unary w name
  | .call "simplify" (p::xs) =>
    for x in xs do discard <| symbol w (← identOf x)
    simplify w name (← requirePart ps (← identOf p))
  | .call "indexedInduction" [] => indexedInduction w name
  | .call "preserve" _ => preservation w name args script ps
  | .call "inductionEq" [] => inductionEq w name
  | .call "project" [] => projectInvariant w name
  | .call "witness" [] => witness w name
  | .call "reflexive" [] =>
    let ([b],claim) := openPi (← target w name) | throw "unary equality"
    let .fam k [] := b.ty | throw "data"
    let t ← atArgument w k (.var 0) claim (← byConversion w claim)
    receipt w name (closeLam [b] t)
  | _ => direct w ps name args script

def verifyIn (i : Input) (w : World) : E (Covered i w) := do
  let mut checked : List (Σ n : String, Receipt w n) := []
  let mut ps : Lemmas := []
  for cmd in i.evidence do
    let (name,args,script) ← match cmd with
      | .call "lemma" [n,a,_,t] => pure (← identOf n,a,t)
      | .call "prove" [n,t] => do
        let name ← identOf n
        let some (a,_) := i.laws.lookup name | throw "unknown law"
        pure (name,a,t)
      | _ => continue
    let p ← context name (generate w ps name args script)
    ps := (name,⟨p.ty,p.normalized.term⟩)::ps
    checked := ⟨name,p⟩::checked
  let get := fun (name : String) => do
    for ⟨n,r⟩ in checked do
      if h : n = name then return (h ▸ r : Receipt w name)
    throw s!"open goal {name}"
  collect w get (publicNames i)

def verifyAll (i : Input) : E (Σ w : World, (_ : build i = .ok w) ×' Covered i w) := do
  match h : build i with
  | .error e => throw e
  | .ok w => return ⟨w,h,← verifyIn i w⟩

end UKModel.Lower
