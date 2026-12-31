-- Generated comparison. The closure itself lives in Layer.lean.
import research.Closure.Layer
import research.RootReduction
namespace Yuta.Closure
open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Foundation

theorem armSplice (b : Expr) (xs : List Expr) :
    splice (openArm b xs.length) xs = apps b xs := by
  unfold splice openArm
  have shift := skipLift xs.reverse 0 b
  simp only [Nat.zero_add,List.length_reverse,lift_zero] at shift
  rw [← runPlug,runApps,shift,runPlug,indexVars xs _ rfl]

theorem natural (s : Yuta.Metatheory.Sub) (t : Expr) (xs : List Expr) :
    run s (splice t xs) = splice (run (raises s xs.length) t) (xs.map (run s)) := by
  simpa only [splice,List.length_reverse,List.map_reverse] using runSub s xs.reverse t

def original : Family
  | .step t u => Step t u
  | .path t u => Star t u
  | .meet t u => Join t u
  | .ty d g t a => Yuta.Typing.Types d g t a
  | .args d g seen bs xs => Yuta.Typing.Insts d g seen bs xs
  | .casesOK d g n ps k xs m cs => Yuta.Typing.Arms d g n ps k xs m cs
  | .use d s l t u => Admit d s l t u
  | .pass d s l bs xs u => Hands d s l bs xs u
  | .bills d s l n k cs ps => Branches d s l n k cs ps
  | .ok d s t a u => TermOK d s t a u

private theorem toRed {x y} (p : Step x y) : Red x y := step_eq ▸ p

theorem model : Closed Layer original := by
  intro x p
  cases p with
  | step_fire h =>
    cases h with
    | fn => exact .beta trivial
    | pair => exact .pair trivial
    | family a b c => rw [armSplice]; exact .iota trivial a b c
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
  | use_var h0 => exact .useVar h0
  | use_univ => exact .useUniv
  | use_pi h0 h1 h2 => exact .usePi h0 h1 h2
  | use_sigma h0 h1 h2 h3 => exact .useSigma h0 h1 h2 h3
  | use_lam h0 h1 h2 h3 => exact .useLam h0 h1 h2 h3
  | use_redex h0 h1 h2 h3 h4 h5 h6 h7 => exact .redex h0 h1 h2 h3 h4 h5 h6 h7
  | use_app h0 h1 h2 h3 h4 => exact .useApp h0 h1 h2 h3 h4
  | use_pack h0 h1 h2 h3 h4 h5 => exact .usePack h0 h1 h2 h3 h4 h5
  | use_split h0 h1 h2 h3 h4 h5 => exact .split h0 h1 h2 h3 h4 h5
  | use_fam h0 h1 h2 => exact .useFam h0 h1 h2
  | use_intro h0 h1 h2 h3 => exact .useIntro h0 h1 h2 h3
  | use_elim h0 h1 h2 h3 h4 h5 => exact .useElim h0 h1 h2 h3 h4 h5
  | pass_nil => exact .useNil
  | pass_cons h0 h1 h2 => exact .useCons h0 h1 h2
  | bills_empty => exact .useEmpty
  | bills_branch h0 h1 h2 => exact .useBranch h0 h1 h2
  | ok_term h0 h1 h2 => exact ⟨h0,h1,h2⟩
  | ty_forward h0 h1 => exact Yuta.Typing.Derivation.conv h0 (Reds.one (toRed h1)).star.join
  | ty_backward h0 h1 => exact Yuta.Typing.Derivation.conv h0 (Reds.one (toRed h1)).star.join.symm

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

private theorem copyIn {d g x} (p : Copyable d (marks g) x) : Copy Holds d g x := by
  obtain ⟨n,h,e⟩ := p
  exact ⟨n,pathIn h,e⟩

private theorem askIn {d g b} (p : Asks d g b) : Ask Holds d g b := fun e => copyIn (p e)
private theorem giveIn {d g m x} (p : Gives d g m x) : Give Holds d g m x := fun e => copyIn (p e)
private theorem fillIn {d g ns xs} (p : Filled d g ns xs) : Fill Holds d g ns xs :=
  fun i m x e => copyIn (p i m x e)

def inLayer : Yuta.Typing.Claim → Prop
  | .tyAt _ d g t a => Holds (.ty d g t a)
  | .args d g s bs xs => Holds (.args d g s bs xs)
  | .arms d g n ps k xs m cs => Holds (.casesOK d g n ps k xs m cs)
  | .use (.placed d) s l t u => Holds (.use d s l t u)
  | .pass (.placed d) s l bs xs u => Holds (.pass d s l bs xs u)
  | .bills (.placed d) s l n k cs ps => Holds (.bills d s l n k cs ps)
  | _ => True

-- All six judgments, including type premises inside use rules.
theorem derivationIn {c} (p : Yuta.Typing.Derivation Yuta.Typing.Selected c) : inLayer c := by
  induction p with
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
  | stable | useGlobal => trivial
  | useVar h0 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.use_var h0)
  | useUniv => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.use_univ)
  | usePi h0 _ _ h1 h2 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.use_pi (askIn h0) h1 h2)
  | useSigma h0 h1 _ _ h2 h3 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.use_sigma (askIn h0) (askIn h1) h2 h3)
  | useLam h0 _ _ h3 h1 h2 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.use_lam (askIn h0) h1 h2 h3)
  | useRedex h0 _ _ h3 _ _ _ h7 h1 h2 h4 h5 h6 => exact build (.use_redex (askIn h0) ⟨_,h1⟩ h2 (giveIn h3) h4 h5 h6 h7)
  | useApp h0 _ _ _ h4 h1 h2 h3 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.use_app h0 h1 h2 h3 (giveIn h4))
  | usePack h0 _ _ _ h4 h5 h1 h2 h3 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.use_pack (meetIn h0) h1 h2 h3 (giveIn h4) (giveIn h5))
  | useSplit _ _ _ _ _ h5 h0 h1 h2 h3 h4 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.use_split h0 ⟨_,h1⟩ h2 h3 h4 h5)
  | useFam h0 _ h2 h1 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.use_fam h0 h1 (fillIn h2))
  | useIntro h0 h1 _ h3 h2 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.use_intro h0 h1 h2 (fillIn h3))
  | useElim h0 h1 h2 _ _ _ h3 h4 h5 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.use_elim h0 h1 h2 h3 h4 h5)
  | useNil => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.pass_nil)
  | useCons _ h1 _ h0 h2 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.pass_cons h0 (giveIn h1) h2)
  | useEmpty => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.bills_empty)
  | useBranch h0 _ _ h1 h2 => cases ‹Yuta.Typing.Accounting› <;> first | trivial | exact build (.bills_branch h0 h1 h2)

theorem acceptance {d s x a u} : Holds (.ok d s x a u) ↔ TermOK d s x a u :=
  ⟨fun p => sound p,fun p => build (.ok_term (derivationIn p.typed) (derivationIn p.admit) p.budget)⟩

theorem exactAll : Holds = original := by
  funext f
  apply propext
  refine ⟨sound,?_⟩
  cases f with
  | step => exact stepIn
  | path => exact pathIn
  | meet => exact meetIn
  | ty | args | casesOK | use | pass | bills => exact fun h => derivationIn h
  | ok => exact acceptance.mpr

theorem minimalModel (P : Family) (h : Closed Layer P) : ∀ x, original x → P x :=
  fun x e => (show Holds x from exactAll.symm ▸ e) _ h
end Yuta.Closure
