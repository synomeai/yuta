import research.MeaningAcceptanceProgress
namespace Yuta.Computation.Original
open Surface Reread UK3 Contracts
open UK2 hiding Val cost
open Meaning (Val evalAt applyAt)
open OneContext.Moves (Ev El Shut)
open C3 (force stuck)

def forceRoot : Root := ⟨"M","force","M.force","M.force"⟩

/-- Closing the world alone does not make Suits a total relation. -/
def ClosedClaim (prepare : Builder) :=
  ∀ input (c : CheckedWorld prepare input), OneContext.Whole c.world.env.kernel.module.items →
    ∃ a, c.world.written input = .ok a ∧ AllEntries c.world a

def closedCounter? (prepare : Builder) (input : List Module) :
    Option (Shown (¬ ClosedClaim prepare)) := do
  let .ok checked := Surface.certify prepare input | none
  let c := release checked
  let w := c.world
  let d := w.env.kernel
  let .some e := w.fns.lookup "M.identity" | none
  let .done g := e.state | none
  let ⟨whole⟩ ← sure (d.module.items.all (·.body.isSome) = true)
  let ⟨ok⟩ ← sure (d.accepts (.global g.key) g.ty = true)
  let t := placed d (.global g.key)
  let ⟨cl⟩ ← same? (UK3.run OneContext.Moves.closing t) t
  match written : w.written input, eq : signature w forceRoot with
  | .ok a, some (.pi _ _ (.pi k m X B) _) =>
    let ⟨member⟩ ← sure (∃ r ∈ entries w a, r.home = "M" ∧ r.name = "force" ∧
      r.lookup = "M.force" ∧ r.target = "M.force")
    let ⟨len⟩ ← same? (arity a forceRoot) (some 1)
    let ⟨ty⟩ ← even? (placed d g.ty) (.pi k m X B)
    match ev : evalAt a 1 "M" [] (.name {} "force" []) with
    | some (.fn "M" [] ["f"] (.call x (.name y "f" []) [.name z "Z" []])) =>
      some ⟨by
        have closed : OneContext.Whole d.module.items := List.all_eq_true.mp whole
        obtain ⟨_,judgement⟩ := accepted ok
        have jt := judgement.typed
        rw [OneContext.wholeCtx closed] at jt
        have typed : Param.Types d.fams.sig [] t (placed d g.ty) := by
          unfold t placed
          rw [d.module.eq]
          exact jt
        have el := (El.of d.log.tabled.table.1 d.log.tabled.table.2.closed typed).conv ty
        have sh : Shut t := by have h := OneContext.Moves.shutClose t; rw [cl] at h; exact h
        intro claim
        obtain ⟨b,e',all⟩ := claim input c closed
        cases Except.ok.inj (written.symm.trans e')
        have key : forceRoot ∈ entries w a := by
          obtain ⟨⟨_,_,_,_⟩,h,rfl,rfl,rfl,rfl⟩ := member
          exact h
        obtain ⟨n,arity',A,sig,calls⟩ := all forceRoot key
        cases Option.some.inj (len.symm.trans arity')
        cases Option.some.inj (eq.symm.trans sig)
        obtain ⟨_,run⟩ := calls [stuck] [.global g.key] (.cons (.refl _) sh el C3.vacuous .nil) rfl
        obtain ⟨_,⟨f,i,j,h,ap⟩,_⟩ := run {}
        have same : f = force x y z := Meaning.Runs.unique (all := a) (home := "M") (vars := []) (e := .name {} "force" []) ⟨i,h⟩ ⟨1,ev⟩
        rw [same,C3.blocked] at ap
        contradiction⟩
    | _ => none
  | _,_ => none
end Yuta.Computation.Original
