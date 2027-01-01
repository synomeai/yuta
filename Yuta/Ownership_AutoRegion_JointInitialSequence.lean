import Yuta.Ownership_JointInitial
import Yuta.Ownership_AutoRegion_JointStart

/-! Supply a checked local sequence with the declarations it uses. -/
namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Metatheory Surface.Machine Yuta.Admission
open Research.Ownership (empty noneHeld)
variable {D : Fams} {u : Uses} {z : Expr}

def assembleSequence (m : Yuta.Admission.Module D) (c : Start.Sequence D m.scope u z) :
    Loader × (Scope → Start.Runner) :=
  assembleWith m (scopeDemand m.scope u) (fun P => Start.compile P c)

def runSequence (b : Loader × (Scope → Start.Runner)) : Action Result :=
  b.1 b.2

theorem sequenceClosed (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D)
    (whole : Whole m.items) (c : Start.Sequence D m.scope u z)
    (budget : Yuta.Typing.Budget m.scope.frame u) :
    ∃ r out x, Gives (runSequence (assembleSequence m c)) (r,out.map pack) ∧
      Holds D true x z ∧ Rep out x r ∧ Start.History #[] empty noneHeld noneHeld out := by
  have init := moduleChain (I := Start.Prior #[] empty noneHeld noneHeld)
    (fun _ hist => hist) Start.priorStep T m whole c.outside (scopeDemand_iff c.outside) budget
  exact Start.finishChain T.ready c init

/-- Run the local continuation with exactly the grants produced by the loader. -/
def executeSequence (T : Yuta.Admission.Table D) (m : Yuta.Admission.Module D)
    (whole : Whole m.items) (c : Start.Sequence D m.scope u z)
    (budget : Yuta.Typing.Budget m.scope.frame u) : Result :=
  (runSequence (assembleSequence m c)).get (by
    obtain ⟨_,_,_,⟨valid,_⟩,_⟩ := sequenceClosed T m whole c budget
    exact valid)

#print axioms sequenceClosed
end AutoRegion.Joint.Closure.IssuedRun
