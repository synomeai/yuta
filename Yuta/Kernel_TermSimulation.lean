import Yuta.Kernel_NormalizationReplay
import Yuta.Kernel_B64D_Representation
import Yuta.Kernel_PolicyRefinement
namespace Yuta.Term
open Expr

-- Closed symbolic views, not executable permissions on the original state.
structure System where
  state : Expr
  start : Expr
  step : Expr
  observe : Expr

structure Contract where
  input : Expr
  output : Expr
  impl : System
  spec : System
  relation : Expr

-- Symbolic comparison is useful even for two ghost models. Only the
-- implementation entry point may claim the runtime usage checks.
private def Contract.build (c : Contract) (runtime : Bool) (d : Env) (eqName : String) : E (Env × List Request) := do
  let a := c.impl
  let b := c.spec
  let arr := Expr.pi .many .index
  let has := fun x ty => do same (← infer d 512 false [] x).ty ty
  for t in [c.input,c.output,a.state,b.state] do has t (.univ 0)
  d.audit
  if runtime then
    -- A trace repeatedly observes the same state. It must be shareable
    -- under this calling convention. Inputs may be consumed or shared.
    discard <| Request.measure ⟨[],a.state⟩ d a.start true
    let .pi .many stateMode _ (.pi inner argMode _ _) ← computeAt 96 (← infer d 512 true [] a.step).ty
      | throw "expected executable step"
    unless stateMode.live && argMode.live do throw "erased step argument"
    discard <| Request.measure ⟨[],.pi .many stateMode a.state (.pi inner argMode c.input a.state)⟩ d a.step true
    discard <| Request.measure ⟨[],.pi .many (.reuse) a.state c.output⟩ d a.observe true
  for sys in (if runtime then [b] else [a,b]) do
    has sys.start sys.state
    has sys.step (arr sys.state (arr c.input sys.state))
    has sys.observe (arr sys.state c.output)
  has c.relation (arr a.state (arr b.state (.univ 0)))
  -- Refuse an arbitrary pre-existing predicate masquerading as equality.
  let env ← equality d eqName c.output
  let rel := fun x y => apps c.relation [x,y]
  let initial := rel a.start b.start
  let stepA := apps a.step [.var 3,.var 1]
  let stepB := apps b.step [.var 2,.var 1]
  let keep := pi .once .index a.state (pi .once .index b.state (pi .once .index c.input
    (pi .once lin (rel (.var 2) (.var 1)) (rel stepA stepB))))
  let see := pi .once .index a.state (pi .once .index b.state
    (pi .once lin (rel (.var 1) (.var 0))
      (.fam eqName [.app a.observe (.var 2),.app b.observe (.var 1)])))
  let qs : List Request := [⟨[],initial⟩,⟨[],keep⟩,⟨[],see⟩]
  for q in qs do q.form env
  return (env,qs)

private def Contract.discharge (c : Contract) (runtime : Bool) (d : Env) (name : String) (terms : List Expr) : E Unit := do
  let (env,goals) ← c.build runtime d name
  unless terms.length == goals.length do throw "missing simulation obligation"
  let proofs := (goals.zip terms).map fun (q,t) => Part.mk q.expected t
  let mut executable := []
  if runtime then
    for t in [c.impl.start,c.impl.step,c.impl.observe] do
      executable := Part.mk (← infer env 512 true [] t).ty t :: executable
  checkProgram env executable proofs 256

def Contract.compare (c : Contract) := c.discharge false
def Contract.verify (c : Contract) := c.discharge true

-- At the semantic level the same three premises propagate *any* relation
-- along finite traces, even when the two states have different types.
open B64D
theorem traceOf {S M I O : Type} (p : Machine S I O) (q : Machine M I O)
    (R : S → M → Prop) (initial : R p.start q.start)
    (keep : ∀ s m, R s m → ∀ i, R (p.step s i) (q.step m i))
    (see : ∀ s m, R s m → p.view s = q.view m) (xs : List I) :
    R (p.run p.start xs) (q.run q.start xs) ∧ p.trace p.start xs = q.trace q.start xs :=
  (show Laws p q R from ⟨initial,fun h => keep _ _ h,fun h => see _ _ h⟩).history initial xs

-- A genuinely nondeterministic specification needs inclusion, not equality.
inductive Path {S I : Type} (step : S → I → S → Prop) : S → List I → S → Prop where
  | done (s) : Path step s [] s
  | next {s i t xs u} : step s i t → Path step t xs u → Path step s (i::xs) u

/-- A path has no observable reply. Its endpoint is exactly what a
terminal predicate on the corresponding history can inspect. -/
theorem Path.history {S I : Type} {p : S → I → S → Prop} {s : S} {xs : List I} {post : S → Prop} :
    PolicyRefinement.Hist (fun a i (_ : Unit) => p a i) s (xs.map (·, ())) post ↔
      ∃ t, Path p s xs t ∧ post t := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun h => ⟨_,.done _,h⟩,fun ⟨_,.done _,h⟩ => h⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨m,step,rest⟩
      obtain ⟨t,path,h⟩ := (ih (s := m)).mp rest
      exact ⟨t,.next step path,h⟩
    · rintro ⟨t,run,h⟩
      cases run with | next step path =>
        exact ⟨_,step,ih.mpr ⟨t,path,h⟩⟩

theorem forward {S M I : Type} {p : S → I → S → Prop} {q : M → I → M → Prop}
    (R : S → M → Prop) (keep : ∀ s m, R s m → ∀ i t, p s i t → ∃ u, q m i u ∧ R t u)
    {s t m xs} (h : R s m) (run : Path p s xs t) : ∃ u, Path q m xs u ∧ R t u := by
  have sim : PolicyRefinement.Sim (fun a i (_ : Unit) => p a i)
      (fun b i (_ : Unit) => q b i) Eq Eq R := by
    rintro a b r i _ rfl o u e
    obtain ⟨v,d,k⟩ := keep a b r i u e
    exact ⟨o,v,d,rfl,k⟩
  exact Path.history.mp (sim.matching h
    ((Path.history (post := (t = ·))).mpr ⟨t,run,rfl⟩) (fun r e => e.symm ▸ r))
end Yuta.Term
