import Yuta.Surface.Extraction
import research.Right.Retry6

/-! The two arms of the Box/Client example as a closed derivation.
The kernel representative is the eliminator, even when lambda returns a name. -/
namespace Right.Flip7
open Surface Surface.Reread UK2 OneContext.Moves
open Waiting3.Example (N A z nm mods)
open Flip5 (yes flip env params flipBody)
open Kept3 (s θ before n declared)
open Retry6 (marks)
open Judgement (language)

abbrev D := language s marks env θ
def src := Syn.lam {} params flipBody

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem accepted : everywhere 256 (sameBody {} "flip" src A flip) env before =
    .ok ((),before) := by cbv

inductive Branch (u : Expr) : Judgement.Facts → Prop where
  | left : Branch u [(u,z)]
  | right : Branch u [(u,yes)]

theorem cover {u} (sh : Shut u) (j : El s.fams u N) :
    Judgement.Cover [] (Branch u) := by
  intro _
  obtain ⟨i,r,ys,tag,_,ev,vs,_⟩ := j.data declared rfl (f := n) rfl rfl sh (by simp)
  match i with
  | 0 =>
    cases tag
    cases ys with
    | nil =>
      refine ⟨_,.left,?_⟩
      intro f mem
      cases List.mem_singleton.mp mem
      exact ev
    | cons => cases vs
  | 1 =>
    cases tag
    cases ys with
    | nil =>
      refine ⟨_,.right,?_⟩
      intro f mem
      cases List.mem_singleton.mp mem
      exact ev
    | cons => cases vs
  | _+2 => cases tag

theorem reading : Judgement.Reads D [] [] src flip A := by
  apply Judgement.Reads.fn
  intro u sh j
  change Judgement.Reads D [] [("b",u,N)] flipBody (.app flip u) (UK2.subst [u] N)
  rw [show UK2.subst [u] N = N by simp [N,UK2.subst,mapVars]]
  refine .split (cover sh j) ?_
  intro Ψ branch
  cases branch with
  | left =>
    have eq : Judgement.Equal ([(u,z)] ++ []) u z := .fact (.head _)
    have red : Ev (.app flip z) yes := by
      apply Even.of; apply UK3.Star.join; apply UK3.Compute.star (n := 50); cbv
    refine .compare ?_ (.equal (.trans (.app (.compute (.refl _)) eq) (.compute red)))
    refine .cases (Δ := []) (.var (t := u) (a := N) rfl) (.hit (.conv eq (.compute (.refl _)) ?_)) .none ?_
    · exact .con (k := "N") (j := 0) (g := n) (row := ⟨[],[]⟩)
        (as := []) (us := []) (ix := []) (ys := []) rfl rfl rfl rfl (fun h => h)
        (fun _ m => by simpa [marks] using m.2) .nil
    · exact .ctor (k := "N") (j := 1) (g := n) (row := ⟨[],[]⟩)
        (as := []) (us := []) (ix := []) (ys := []) (.bare rfl rfl rfl)
        ⟨rfl,.inr ⟨rfl,rfl⟩⟩ rfl rfl rfl rfl .noFields
  | right =>
    have eq : Judgement.Equal ([(u,yes)] ++ []) u yes := .fact (.head _)
    have red : Ev (.app flip yes) z := by
      apply Even.of; apply UK3.Star.join; apply UK3.Compute.star (n := 50); cbv
    refine .compare ?_ (.equal (.trans (.app (.compute (.refl _)) eq) (.compute red)))
    refine .cases (Δ := []) (.var (t := u) (a := N) rfl) (.skip (.conv eq (.compute (.refl _)) ?_)
      (.hit (.conv eq (.compute (.refl _)) ?_))) .none ?_
    · exact .miss (k := "N") (j := 1) (fun h => h)
        (fun _ m => by have := m.2; simp_all)
    · exact .con (k := "N") (j := 1) (g := n) (row := ⟨[],[]⟩)
        (as := []) (us := []) (ix := []) (ys := []) rfl rfl rfl rfl (fun h => h)
        (fun _ m => by simpa [marks] using m.2) .nil
    · exact .ctor (k := "N") (j := 0) (g := n) (row := ⟨[],[]⟩)
        (as := []) (us := []) (ix := []) (ys := []) (.bare rfl rfl rfl)
        ⟨rfl,.inl ⟨rfl,rfl⟩⟩ rfl rfl rfl rfl .noFields

theorem preserves (K) : At s marks mods K (.fn "M" [] ["b"] flipBody) flip A := by
  have g : Judgement.Globals D mods "M" (K + cost 1) := by
    rintro x t a ⟨f,⟨m,d,k,e,_,mem,_⟩,_⟩
    cases mem
  exact reading.sound (N := 1) (K := K) (fun _ i => by cases i) g .nil rfl

#print axioms accepted
#print axioms reading
#print axioms preserves
end Right.Flip7
