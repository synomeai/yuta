-- Generated comparison. The closure itself lives in Layer.lean.
import research.PrinciplesClosureLayer
import research.PrinciplesClosureSplice
import Yuta.Kernel.Spec.Terms
namespace Yuta.Closure
open UK2 UK3 OneContext Yuta.Foundation

def original : Family
  | .step t u => Step t u
  | .path t u => Star t u
  | .meet t u => Join t u
  | .ty d g t a => Param.Types d g t a
  | .args d g seen bs xs => Param.Insts d g seen bs xs
  | .casesOK d g n ps k xs m cs => Param.Arms d g n ps k xs m cs
  | .use d s l t u => Admit d s l t u
  | .pass d s l bs xs u => Hands d s l bs xs u
  | .bills d s l n k cs ps => Branches d s l n k cs ps
  | .ok d s t a u => TermOK d s t a u

private theorem toRed {x y} (p : Step x y) : Red x y := step_eq ▸ p

theorem model : Closed Layer original := by
  intro x p
  cases p with
  | step_fire h0 => exact connectStep h0
  | step_under h0 h1 => exact .under h0 h1
  | path_nil => exact .refl
  | path_cons h0 h1 => exact .cons (Red.par (toRed h0)) h1
  | meet_join h0 h1 => exact ⟨_,h0,h1⟩
  | ty_var h0 => exact .var h0
  | ty_global h0 => exact .global h0
  | ty_univ => exact .univ
  | ty_pi h0 h1 => exact .pi h0 h1
  | ty_sigma h0 h1 => exact .sigma h0 h1
  | ty_lam h0 h1 => exact .lam h0 h1
  | ty_app h0 h1 h2 => exact .app h0 h1 h2
  | ty_pack h0 h1 h2 => exact .pack h0 h1 h2
  | ty_split h0 h1 h2 h3 => exact .split h0 h1 h2 h3
  | ty_fam h0 h1 => exact .fam h0 h1
  | ty_intro h0 h1 h2 => exact .intro h0 h1 h2
  | ty_elim h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .elim h0 h1 h2 h3 h4 h5 h6 h7 h8
  | args_nil => exact .nil
  | args_cons h0 h1 => exact .cons h0 h1
  | casesOK_empty => exact .empty
  | casesOK_branch h0 h1 h2 h3 => exact .branch h0 h1 h2 h3
  | use_var h0 => exact .var h0
  | use_univ => exact .univ
  | use_pi h0 h1 h2 => exact .pi h0 h1 h2
  | use_sigma h0 h1 h2 h3 => exact .sigma h0 h1 h2 h3
  | use_lam h0 h1 h2 h3 => exact .lam h0 h1 h2 h3
  | use_redex h0 h1 h2 h3 h4 h5 h6 h7 => exact .redex h0 h1 h2 h3 h4 h5 h6 h7
  | use_app h0 h1 h2 h3 h4 => exact .app h0 h1 h2 h3 h4
  | use_pack h0 h1 h2 h3 h4 h5 => exact .pack h0 h1 h2 h3 h4 h5
  | use_split h0 h1 h2 h3 h4 h5 => exact .split h0 h1 h2 h3 h4 h5
  | use_fam h0 h1 h2 => exact .fam h0 h1 h2
  | use_intro h0 h1 h2 h3 => exact .intro h0 h1 h2 h3
  | use_elim h0 h1 h2 h3 h4 h5 => exact .elim h0 h1 h2 h3 h4 h5
  | pass_nil => exact .nil
  | pass_cons h0 h1 h2 => exact .cons h0 h1 h2
  | bills_empty => exact .empty
  | bills_branch h0 h1 h2 => exact .branch h0 h1 h2
  | ok_term h0 h1 h2 => exact ⟨h0,h1,h2⟩
  | ty_forward h0 h1 => exact Param.Types.conv h0 (Reds.one (toRed h1)).star.join
  | ty_backward h0 h1 => exact Param.Types.conv h0 (Reds.one (toRed h1)).star.join.symm

theorem sound {x : Fact} (p : Holds x) : original x := p _ model

theorem stepIn {x y} (p : Step x y) : Holds (.step x y) := by
  induction p with
  | beta _ => exact build (.step_fire .fn)
  | pair _ => exact build (.step_fire .pair)
  | iota _ a b c => rw [← armSplice]; exact build (.step_fire (.family a b c))
  | under slot _ ih => exact build (.step_under slot ih)

theorem pathIn {x y} (p : Star x y) : Holds (.path x y) := by
  replace p := p.reds
  induction p with
  | refl => exact build .path_nil
  | cons e _ ih => exact build (.path_cons (stepIn (step_eq.symm ▸ e)) ih)

theorem meetIn {x y} (p : Join x y) : Holds (.meet x y) := by
  obtain ⟨_,a,b⟩ := p
  exact build (.meet_join (pathIn a) (pathIn b))

theorem transport {d g x a b} (p : Star a b) :
    Holds (.ty d g x a) ↔ Holds (.ty d g x b) := by
  replace p := p.reds
  induction p with
  | refl => exact Iff.rfl
  | cons e _ ih =>
    have h := stepIn (step_eq.symm ▸ e)
    exact Iff.trans ⟨fun q => build (.ty_forward q h),fun q => build (.ty_backward q h)⟩ ih

theorem convert {d g x a b} (j : Holds (.ty d g x a)) (e : Join a b) :
    Holds (.ty d g x b) := by
  obtain ⟨_,p,q⟩ := e
  exact (transport q).mpr ((transport p).mp j)

theorem typeIn {d g x a} (p : Param.Types d g x a) : Holds (.ty d g x a) := by
  induction p using Param.Types.rec
    (motive_2 := fun g s bs xs _ => Holds (.args d g s bs xs))
    (motive_3 := fun g n ps k xs m cs _ => Holds (.casesOK d g n ps k xs m cs)) with
  | var h0 => exact build (.ty_var h0)
  | global h0 => exact build (.ty_global h0)
  | univ => exact build (.ty_univ)
  | pi _ _ h0 h1 => exact build (.ty_pi h0 h1)
  | sigma _ _ h0 h1 => exact build (.ty_sigma h0 h1)
  | lam _ _ h0 h1 => exact build (.ty_lam h0 h1)
  | app _ h1 _ h0 h2 => exact build (.ty_app h0 (meetIn h1) h2)
  | pack _ h1 _ h0 h2 => exact build (.ty_pack h0 (meetIn h1) h2)
  | split _ h1 _ _ h0 h2 h3 => exact build (.ty_split h0 (meetIn h1) h2 h3)
  | fam h0 _ h1 => exact build (.ty_fam h0 h1)
  | intro h0 h1 _ h2 => exact build (.ty_intro h0 h1 h2)
  | elim h0 h1 h2 _ h4 h5 h6 _ _ h3 h7 h8 => exact build (.ty_elim h0 h1 h2 h3 (meetIn h4) h5 h6 h7 h8)
  | conv _ h ih => exact convert ih h
  | nil => exact build (.args_nil)
  | cons _ _ h0 h1 => exact build (.args_cons h0 h1)
  | empty => exact build (.casesOK_empty)
  | branch h0 h1 _ _ h2 h3 => exact build (.casesOK_branch h0 h1 h2 h3)

private theorem kindIn {d g x} (p : Param.TypeOf d g x) : Kind Holds d g x := by
  obtain ⟨l,h⟩ := p
  exact ⟨l,typeIn h⟩

private theorem copyIn {d g x} (p : Copyable d (marks g) x) : Copy Holds d g x := by
  obtain ⟨n,h,e⟩ := p
  exact ⟨n,pathIn h,e⟩

private theorem askIn {d g b} (p : Asks d g b) : Ask Holds d g b := fun e => copyIn (p e)
private theorem giveIn {d g m x} (p : Gives d g m x) : Give Holds d g m x := fun e => copyIn (p e)
private theorem fillIn {d g ns xs} (p : Filled d g ns xs) : Fill Holds d g ns xs :=
  fun i m x e => copyIn (p i m x e)

theorem useIn {d s l t u} (p : Admit d s l t u) : Holds (.use d s l t u) := by
  induction p using Admit.rec
    (motive_2 := fun s l bs xs u _ => Holds (.pass d s l bs xs u))
    (motive_3 := fun s l n k cs ps _ => Holds (.bills d s l n k cs ps)) with
  | var h0 => exact build (.use_var h0)
  | univ => exact build (.use_univ)
  | pi h0 _ _ h1 h2 => exact build (.use_pi (askIn h0) h1 h2)
  | sigma h0 h1 _ _ h2 h3 => exact build (.use_sigma (askIn h0) (askIn h1) h2 h3)
  | lam h0 _ _ h3 h1 h2 => exact build (.use_lam (askIn h0) h1 h2 h3)
  | redex h0 h1 h2 h3 _ _ _ h7 h4 h5 h6 => exact build (.use_redex (askIn h0) (kindIn h1) (typeIn h2) (giveIn h3) h4 h5 h6 h7)
  | app h0 h1 _ _ h4 h2 h3 => exact build (.use_app h0 (typeIn h1) h2 h3 (giveIn h4))
  | pack h0 _ _ _ h4 h5 h1 h2 h3 => exact build (.use_pack (meetIn h0) h1 h2 h3 (giveIn h4) (giveIn h5))
  | split h0 h1 _ _ _ h5 h2 h3 h4 => exact build (.use_split (typeIn h0) (kindIn h1) h2 h3 h4 h5)
  | fam h0 _ h2 h1 => exact build (.use_fam h0 h1 (fillIn h2))
  | intro h0 h1 _ h3 h2 => exact build (.use_intro h0 h1 h2 (fillIn h3))
  | elim h0 h1 h2 _ _ _ h3 h4 h5 => exact build (.use_elim h0 h1 h2 h3 h4 h5)
  | nil => exact build (.pass_nil)
  | cons _ h1 _ h0 h2 => exact build (.pass_cons h0 (giveIn h1) h2)
  | empty => exact build (.bills_empty)
  | branch h0 _ _ h1 h2 => exact build (.bills_branch h0 h1 h2)

theorem acceptance {d s x a u} : Holds (.ok d s x a u) ↔ TermOK d s x a u :=
  ⟨fun p => sound p,fun p => build (.ok_term (typeIn p.typed) (useIn p.admit) p.budget)⟩

theorem argsIn {d g s bs xs} (p : Param.Insts d g s bs xs) : Holds (.args d g s bs xs) := by
  induction p using Param.Insts.rec
    (motive_1 := fun g t a _ => Holds (.ty d g t a))
    (motive_3 := fun g n ps k xs m cs _ => Holds (.casesOK d g n ps k xs m cs)) with
  | var h0 => exact build (.ty_var h0)
  | global h0 => exact build (.ty_global h0)
  | univ => exact build (.ty_univ)
  | pi _ _ h0 h1 => exact build (.ty_pi h0 h1)
  | sigma _ _ h0 h1 => exact build (.ty_sigma h0 h1)
  | lam _ _ h0 h1 => exact build (.ty_lam h0 h1)
  | app _ h1 _ h0 h2 => exact build (.ty_app h0 (meetIn h1) h2)
  | pack _ h1 _ h0 h2 => exact build (.ty_pack h0 (meetIn h1) h2)
  | split _ h1 _ _ h0 h2 h3 => exact build (.ty_split h0 (meetIn h1) h2 h3)
  | fam h0 _ h1 => exact build (.ty_fam h0 h1)
  | intro h0 h1 _ h2 => exact build (.ty_intro h0 h1 h2)
  | elim h0 h1 h2 _ h4 h5 h6 _ _ h3 h7 h8 => exact build (.ty_elim h0 h1 h2 h3 (meetIn h4) h5 h6 h7 h8)
  | conv _ h ih => exact convert ih h
  | nil => exact build (.args_nil)
  | cons _ _ h0 h1 => exact build (.args_cons h0 h1)
  | empty => exact build (.casesOK_empty)
  | branch h0 h1 _ _ h2 h3 => exact build (.casesOK_branch h0 h1 h2 h3)

theorem casesOKIn {d g n ps k xs m cs} (p : Param.Arms d g n ps k xs m cs) : Holds (.casesOK d g n ps k xs m cs) := by
  induction p using Param.Arms.rec
    (motive_1 := fun g t a _ => Holds (.ty d g t a))
    (motive_2 := fun g s bs xs _ => Holds (.args d g s bs xs)) with
  | var h0 => exact build (.ty_var h0)
  | global h0 => exact build (.ty_global h0)
  | univ => exact build (.ty_univ)
  | pi _ _ h0 h1 => exact build (.ty_pi h0 h1)
  | sigma _ _ h0 h1 => exact build (.ty_sigma h0 h1)
  | lam _ _ h0 h1 => exact build (.ty_lam h0 h1)
  | app _ h1 _ h0 h2 => exact build (.ty_app h0 (meetIn h1) h2)
  | pack _ h1 _ h0 h2 => exact build (.ty_pack h0 (meetIn h1) h2)
  | split _ h1 _ _ h0 h2 h3 => exact build (.ty_split h0 (meetIn h1) h2 h3)
  | fam h0 _ h1 => exact build (.ty_fam h0 h1)
  | intro h0 h1 _ h2 => exact build (.ty_intro h0 h1 h2)
  | elim h0 h1 h2 _ h4 h5 h6 _ _ h3 h7 h8 => exact build (.ty_elim h0 h1 h2 h3 (meetIn h4) h5 h6 h7 h8)
  | conv _ h ih => exact convert ih h
  | nil => exact build (.args_nil)
  | cons _ _ h0 h1 => exact build (.args_cons h0 h1)
  | empty => exact build (.casesOK_empty)
  | branch h0 h1 _ _ h2 h3 => exact build (.casesOK_branch h0 h1 h2 h3)

theorem passIn {d s l bs xs u} (p : Hands d s l bs xs u) : Holds (.pass d s l bs xs u) := by
  induction p using Hands.rec
    (motive_1 := fun s l t u _ => Holds (.use d s l t u))
    (motive_3 := fun s l n k cs ps _ => Holds (.bills d s l n k cs ps)) with
  | var h0 => exact build (.use_var h0)
  | univ => exact build (.use_univ)
  | pi h0 _ _ h1 h2 => exact build (.use_pi (askIn h0) h1 h2)
  | sigma h0 h1 _ _ h2 h3 => exact build (.use_sigma (askIn h0) (askIn h1) h2 h3)
  | lam h0 _ _ h3 h1 h2 => exact build (.use_lam (askIn h0) h1 h2 h3)
  | redex h0 h1 h2 h3 _ _ _ h7 h4 h5 h6 => exact build (.use_redex (askIn h0) (kindIn h1) (typeIn h2) (giveIn h3) h4 h5 h6 h7)
  | app h0 h1 _ _ h4 h2 h3 => exact build (.use_app h0 (typeIn h1) h2 h3 (giveIn h4))
  | pack h0 _ _ _ h4 h5 h1 h2 h3 => exact build (.use_pack (meetIn h0) h1 h2 h3 (giveIn h4) (giveIn h5))
  | split h0 h1 _ _ _ h5 h2 h3 h4 => exact build (.use_split (typeIn h0) (kindIn h1) h2 h3 h4 h5)
  | fam h0 _ h2 h1 => exact build (.use_fam h0 h1 (fillIn h2))
  | intro h0 h1 _ h3 h2 => exact build (.use_intro h0 h1 h2 (fillIn h3))
  | elim h0 h1 h2 _ _ _ h3 h4 h5 => exact build (.use_elim h0 h1 h2 h3 h4 h5)
  | nil => exact build (.pass_nil)
  | cons _ h1 _ h0 h2 => exact build (.pass_cons h0 (giveIn h1) h2)
  | empty => exact build (.bills_empty)
  | branch h0 _ _ h1 h2 => exact build (.bills_branch h0 h1 h2)

theorem billsIn {d s l n k cs ps} (p : Branches d s l n k cs ps) : Holds (.bills d s l n k cs ps) := by
  induction p using Branches.rec
    (motive_1 := fun s l t u _ => Holds (.use d s l t u))
    (motive_2 := fun s l bs xs u _ => Holds (.pass d s l bs xs u)) with
  | var h0 => exact build (.use_var h0)
  | univ => exact build (.use_univ)
  | pi h0 _ _ h1 h2 => exact build (.use_pi (askIn h0) h1 h2)
  | sigma h0 h1 _ _ h2 h3 => exact build (.use_sigma (askIn h0) (askIn h1) h2 h3)
  | lam h0 _ _ h3 h1 h2 => exact build (.use_lam (askIn h0) h1 h2 h3)
  | redex h0 h1 h2 h3 _ _ _ h7 h4 h5 h6 => exact build (.use_redex (askIn h0) (kindIn h1) (typeIn h2) (giveIn h3) h4 h5 h6 h7)
  | app h0 h1 _ _ h4 h2 h3 => exact build (.use_app h0 (typeIn h1) h2 h3 (giveIn h4))
  | pack h0 _ _ _ h4 h5 h1 h2 h3 => exact build (.use_pack (meetIn h0) h1 h2 h3 (giveIn h4) (giveIn h5))
  | split h0 h1 _ _ _ h5 h2 h3 h4 => exact build (.use_split (typeIn h0) (kindIn h1) h2 h3 h4 h5)
  | fam h0 _ h2 h1 => exact build (.use_fam h0 h1 (fillIn h2))
  | intro h0 h1 _ h3 h2 => exact build (.use_intro h0 h1 h2 (fillIn h3))
  | elim h0 h1 h2 _ _ _ h3 h4 h5 => exact build (.use_elim h0 h1 h2 h3 h4 h5)
  | nil => exact build (.pass_nil)
  | cons _ h1 _ h0 h2 => exact build (.pass_cons h0 (giveIn h1) h2)
  | empty => exact build (.bills_empty)
  | branch h0 _ _ h1 h2 => exact build (.bills_branch h0 h1 h2)


theorem exactAll : Holds = original := by
  funext f
  apply propext
  refine ⟨sound,?_⟩
  cases f with
  | step => exact stepIn
  | path => exact pathIn
  | meet => exact meetIn
  | ty => exact typeIn
  | args => exact argsIn
  | casesOK => exact casesOKIn
  | use => exact useIn
  | pass => exact passIn
  | bills => exact billsIn
  | ok => exact acceptance.mpr

theorem minimalModel (P : Family) (h : Closed Layer P) : Le original P :=
  fun x e => (show Holds x from exactAll.symm ▸ e) _ h
end Yuta.Closure
