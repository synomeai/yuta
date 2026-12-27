import research.Right.Never
import research.Right.Fill

/-! A single layer of Filled checks misses a second never in equal.holds.
The source expression returns a function. Only the application exposes
the bad rewrite. This is a local comparison, not a yuta acceptance. -/
namespace Right.Outer
open Surface UK2 Surface.Reread OneContext.Moves Right.Never
open Meaning (evalAt applyAt)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem unfilled : ∃ ws, Reread.check deep src info.ty v c = .error (.never ws) ∧ ¬ Filled s ws := by
  have flag : (match Reread.check deep src info.ty v c with
    | .error (.never _) => true | _ => false) = true := by cbv
  split at flag
  · rename_i ws q
    exact ⟨ws,q,Fill.noSkip declared rfl here
      ⟨trivial,fun _ h => by cases h; simpa [info,θ,SigMap.act] using zv.ty⟩ q⟩
  · cases flag

def outer : Syn := .lam {} [.mk {} none "u" none] src
def A : Expr := .pi .many reuse (.fam "N" []) (.fam "N" [])
def l : Expr := .lam .many reuse (.fam "N" []) z

theorem ok : (sameBody {} "" outer A l v c).isOk = true := by cbv

theorem filledOf {v : View} {c : Case} (flag : (match Reread.check deep outer A v c with
    | .ok (_,d) => (d.waiting.map (fun (w : Reread.Waiting) => w.type)) == [A]
    | _ => false) = true) : Fill.Feasible s v outer A c := by
  split at flag
  · rename_i r d q
    have eqc : ∀ {e}, Fill.Reach v outer A c e → e = c := by
      intro e h
      induction h with
      | root => rfl
      | step _ at_ _ _ _ ih => rw [ih,q] at at_; cases at_
    refine ⟨?_,?_,?_⟩
    · intro _ _ _ _ h e; rw [eqc h,q] at e; cases e
    · intro _ _ h e; rw [eqc h,q] at e; cases e
    intro e u d' h read
    rw [eqc h,q] at read
    cases read
    intro w mem L η made good ty
    have m := List.mem_map_of_mem (f := fun (w : Reread.Waiting) => w.type) mem
    rw [eq_of_beq flag,List.mem_singleton] at m
    rw [m,A,SigMap.act] at ty ⊢
    have sh := good.shut (t := .fam "N" []) trivial
    refine ⟨.lam .many reuse (.univ 0) (.var 0),fun σ => by simp [UK3.up],El.lam ty ?_⟩
    intro x _ j
    rw [← UK3.runPlug [x],sh]
    simpa [UK3.plug] using j
  · cases flag

theorem filled : Fill.Feasible s v outer A c := filledOf (by cbv)

/-- The only global used by the expression is the ordinary force function. -/
def lib : List Module := [{pos := {},name := "M",role := .library,items := [.fn force]}]

theorem program : Program s M lib vs where
  here := comparedBad.here
  names := comparedBad.names
  told := by
    rintro _ _ _ _ _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩ nm hb db
    rcases choices nm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change none = _ at hb; cases hb
    · change some ("M",force) = _ at hb
      cases hb; cases db
      obtain ⟨y,hy⟩ := okOf forceEntered
      right
      exact ⟨θ,c,v,fi.ty,forceTerm,⟨rfl,rfl,rfl,rfl⟩,
        ⟨inOf _ (by decide +kernel),fun _ h => by cases h; simpa [fi,θ,arr,SigMap.act] using fv.ty⟩,
        .refl _,inOf _ (by decide +kernel),by simp [fi,θ,forceTerm,arr,z,SigMap.act]; exact .refl _,
        {},"force",v,y,here,hy,fun _ _ _ _ _ _ => Calm.rests (by decide +kernel) _ _⟩

theorem typed : Is s (Reread.One θ) Plain l A := by
  refine ⟨inOf _ (by decide +kernel),inOf _ (by decide +kernel),fun _ h => ?_⟩
  cases h
  have a := zv.ty
  have t : El s.fams l A := El.lam (Ty.pi a fun _ _ _ => by simpa [subst,mapVars] using a) fun _ _ _ => by simpa [subst,mapVars,z] using zv
  simpa [θ,l,A,z,SigMap.act] using t

theorem refute : ¬ Fill.LocalGoal := by
  intro claim
  obtain ⟨y,q⟩ := okOf ok
  let f := Meaning.Val.fn "M" [] ["u"] src
  have ev : evalAt lib 1 "M" [] outer = some f := by cbv
  have ap : applyAt lib 4 f [.con "Z" []] = some (.con "S" []) := by cbv
  have h := claim (J := Reread.cost 4 + 1) declared rfl here rfl typed (.holds q) filled
    ⟨.nil,program.knows declared rfl _ ⟨rfl,rfl,rfl,rfl⟩⟩ ev
  have arg : At s M lib (0 + Reread.cost 4) (.con "Z" []) z (.fam "N" []) := by
    rw [At.eq]
    exact .con (g := n) (r := ⟨[],[]⟩) (.refl _) (.refl _)
      (marked.names (world.insts.head (by decide)) (.head _) "Z" 0 (.head _)) rfl rfl .nil
  have j : At s M lib (Reread.cost 4 + 1) f l A := by simpa [θ,l,A,z,SigMap.act] using h
  have bad := j.app (J := 0) (by omega) (u := z) (fun _ => by simp [z]) zv arg ap
  rw [At.eq] at bad
  cases bad with
  | con _ eq mk =>
    have e := Ev.beta.symm.trans eq
    simp [subst,mapVars,z] at e
    obtain ⟨rfl,rfl,_⟩ := e.ofIntro
    have : "S" = "Z" := marked.same (world.insts.head (by decide)) (.head _) "Z" "S" 0 (.head _) mk
    contradiction

#print axioms unfilled
#print axioms refute
end Right.Outer
