import research.TermReuseTests
import research.NormalizationReplay

namespace Yuta.Term.Boundary
open Yuta.Term.Tests Expr

def resources : E Unit := do
  let d ← table
  let t := global "token"
  let one : Request := ⟨[],N⟩
  let pair := sigma lin lin N N
  let both : Request := ⟨[],pair⟩
  for source in [Source.moduleInput,.external,.definition z] do
    let g ← d.extend ⟨"token",⟨lin,N⟩,source⟩
    one.checkOpen g t
    reject (one.checkOpen g z) "binder usage"
    reject (both.checkOpen g (pack pair t t)) "binder usage"
    let nested : Request := ⟨[],pi .once lin N pair⟩
    nested.checkOpen g (lam .once lin N (pack pair (.var 0) t))
    reject (nested.checkOpen g (lam .many lin N (pack pair (.var 0) t))) "capture"
    reject (g.extend ⟨"copy",⟨lin,N⟩,.definition t⟩) "global capture"
    if source matches .definition _ then
      discard <| one.fill g t
      reject (both.fill g (pack pair t t)) "binder usage"
    else
      reject (one.fill g t) "unresolved input"
  let h ← d.extend ⟨"token",⟨.pass .erased,N⟩,.definition z⟩
  reject (one.check h t) "binder usage"
  let sig := sigma (.pass .erased) lin N N
  Request.check ⟨[],sig⟩ h (pack sig t z)

def dependencies : E Unit := do
  let d ← table
  let ty := pi .many lin N N
  let fn := fun x => Entry.mk "f" ⟨.pass .reuse,ty⟩ (.definition (lam .many lin N x))
  let a ← d.extend (fn (.var 0))
  let b ← d.extend (fn (s (.var 0)))
  let q : Request := ⟨[],N⟩
  let term := app (global "f") z
  let r : Receipt := ⟨a,q,← q.fill a term⟩
  discard <| r.replay a q
  reject (r.replay b q) "stale dependency"
  reject (r.replay a ⟨[],atN z⟩) "stale dependency"
  discard <| q.fill b term
  reject (a.extend (fn z)) "duplicate global"
  reject (Env.audit {d with data := ["N"]}) "invalid data registry"
  let forwardRef : Entry := ⟨"g",⟨.pass .reuse,ty⟩,.definition (.global "f")⟩
  reject (Env.audit {d with globals := [fn (.var 0),forwardRef]}) "unknown global"
  let good ← a.extend forwardRef
  good.audit
  reject (Env.audit {d with globals := [fn z]}) "binder usage"
  reject (Env.audit {d with globals := [fn (app (.global "f") (.var 0))]}) "unknown global"

def acceptance : E Unit := do
  let d ← equality (← table) "R" N
  let a := pi .once lin N N
  let bad := lam .once lin N z
  let sys : System := ⟨a,bad,lam .many .index a (lam .many .index N (.var 1)),lam .many .index a z⟩
  let spec := {sys with start := lam .once lin N (.var 0)}
  let r := fam "R" [z,z]
  let rel := fun ty => lam .many .index ty (lam .many .index ty r)
  let c : Contract := ⟨N,N,sys,spec,rel a⟩
  let proofs := fun ty input =>
    let bind := lam .once .index ty
    let keep := bind (bind (lam .once .index input (lam .once lin r (.var 0))))
    let see := bind (bind (lam .once lin r (congruent "R" "Obs" N (fun _ => z) (.var 0))))
    [reflAt "R" z,keep,see]
  c.compare d "Obs" (proofs a N)
  reject (c.verify d "Obs" (proofs a N)) "binder usage"
  let d ← declareData d "Unit" ⟨[],[⟨[],[]⟩]⟩
  let u := fam "Unit" []
  let unit := intro "Unit" 0 []
  let model : System := ⟨u,unit,lam .many .index u (lam .many .index u (.var 1)),lam .many .index u z⟩
  let actual : System := ⟨u,unit,lam .many lin u (lam .once (.pass .reuse) u (.var 1)),
    lam .many (.pass .reuse) u z⟩
  let ok : Contract := ⟨u,N,actual,model,rel u⟩
  ok.verify d "Obs" (proofs u u)
  -- The start owns the only global slot. Step and observe need none.
  let withStart ← d.extend ⟨"initial",⟨lin,u⟩,.definition unit⟩
  let linked := {ok with impl := {actual with start := .global "initial"}}
  linked.verify withStart "Obs" (proofs u u)
  reject (ok.verify withStart "Obs" (proofs u u)) "binder usage"
  reject (ok.verify d "Obs" []) "missing simulation"
  reject (Contract.verify {ok with impl := model} d "Obs" (proofs u u)) "capture"
  let noInput := {actual with step := lam .many lin u (lam .once .index u (.var 1))}
  reject (Contract.verify {ok with impl := noInput} d "Obs" (proofs u u)) "erased step"
  let broken := {actual with step := lam .many lin u (lam .once lin u (.var 1))}
  reject (Contract.verify {ok with impl := broken} d "Obs" (proofs u u)) "binder usage"
  let erased := {actual with observe := model.observe}
  reject (Contract.verify {ok with impl := erased} d "Obs" (proofs u u)) "type mismatch"

#eval resources
#eval dependencies
#eval acceptance
#guard [resources,dependencies,acceptance].all Except.isOk
end Yuta.Term.Boundary

namespace Yuta.Term.Boundary
-- The same entry remains at the same position relative to the end of
-- the local context under any number of binders.
theorem globalSlot (d : Env) (g : Ctx) (x : String) (entry : Entry) (slot fuel : Nat)
    (found : d.globals.zipIdx.find? (fun (e,_) => e.name == x) = some (entry,slot)) :
    ∃ p, infer d (fuel+1) true g (.global x) = .ok p ∧ p.use (g.length + slot) = 1 ∧
      ∀ i, i < g.length → p.use i = 0 := by
  simp [infer,found]
  refine ⟨_,rfl,by simp,?_⟩
  intro i h
  simp [show i ≠ g.length + slot by omega]

theorem linearTwice : ¬ YutaUsage.Fits lin (1+1) := by decide
#print axioms globalSlot
#print axioms linearTwice
end Yuta.Term.Boundary
