import Yuta.Ownership_IssuedRun

/-! Branch-sensitive induction for a checked eliminator. The recursive
proof is erased. The selected arm determines the continuation. -/
namespace AutoRegion.Joint
open Yuta.Term Yuta.Admission Surface.Machine
variable {key : String} {rs : List (List Bool)} {bs : List Expr} {motive subject : Expr}
  {g : List Value} {ps : List Ptr} {h : Store}

def Discriminant (n : Nat) (g : List Value) (rs : List (List Bool)) (c : Code) (v : Value) : Prop :=
  ∃ cs arg, c = .elim rs cs arg ∧ evalAt (n-1) g arg = .ok v

/-- Keep the actual discriminant, including the recursively selected children.
The witness and its ancestry are erased. -/
theorem branchSources {d σ l c n x} (env : Many h g ps)
    (em : Emits d σ l (.elim key rs motive bs subject) c)
    (ev : evalAt n g c = .ok x) :
    ∃ v, Discriminant n g rs c v ∧ ∀ {p out}, Joint.run n ps c h = .ok (p,out) → Earlier h ps rs bs v p := by
  cases em with
  | elim len arms arg =>
    rename_i cs code
    cases n with
    | zero => rw [evalAt,evalWith.eq_def] at ev; contradiction
    | succ n =>
      dsimp only [Emission.instructions]
      rw [evalAt,evalWith.eq_def] at ev
      obtain ⟨v,subj,done⟩ := Yuta.Metatheory.bindOK.mp ev
      have avail : Available (fun _ => True) h :=
        ⟨fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩
      obtain ⟨q,u,step,grow,rep,_,world⟩ :=
        (joint n).1 env (fun _ _ _ _ => trivial) code v subj avail
      change (eval n ps code).run h = .ok (q,u) at step
      obtain ⟨p,s,run,_,_,⟨_,path⟩,_⟩ := dispatchSources len arms n (env.keep grow)
        (fun _ _ _ _ => trivial) rep x done world
      have all : (eval (n+1) ps (.elim rs cs code)).run h = .ok (p,s) := by
        rw [eval.eq_def]
        change ((eval n ps code) >>= dispatch n ps rs cs).run h = _
        rw [StateT.run_bind,step]
        exact run
      refine ⟨v,⟨cs,code,rfl,subj⟩,?_⟩
      intro z out hit
      unfold Joint.run at hit
      rw [all] at hit
      cases hit
      exact fun i eq lt => path i eq (Nat.lt_of_lt_of_le lt grow.size)

theorem freshOrigin {d σ l c n x}
    (fresh : FreshArms rs bs) (env : Many h g ps)
    (em : Emits d σ l (.elim key rs motive bs subject) c)
    (ev : evalAt n g c = .ok x) : Origin n h ps c .fresh := by
  obtain ⟨_,_,path⟩ := branchSources env em ev
  exact fun e _ i hit lt => (path e i hit lt).notFresh fresh

/-- The ordinary result proof also covers the conservative fallback.
The other case is established by the recursive simulation. -/
def ReturnSource (t : Expr) (src : Root) :=
  src = Root.of t ∨ (src = .fresh ∧ FreshElim t)

theorem ReturnSource.origin {t src d σ l c n x}
    (srcOk : ReturnSource t src) (env : Many h g ps)
    (em : Emits d σ l t c) (ev : evalAt n g c = .ok x) : Origin n h ps c src := by
  rcases srcOk with rfl | ⟨rfl,fresh⟩
  · exact fun _ prod => prod.2 (.inr em)
  · cases t <;> try contradiction
    exact freshOrigin fresh env em ev

theorem outputSource {t d σ} (o : Direct.Output d σ t) : ReturnSource t o.returnRoot := by
  unfold Direct.Output.returnRoot
  split
  · exact .inr ⟨rfl,o.freshElim_iff.mp (by assumption)⟩
  · exact .inl o.root_eq

#print axioms branchSources
#print axioms ReturnSource.origin
#print axioms Surface.Machine.Direct.Output.induction
end AutoRegion.Joint
