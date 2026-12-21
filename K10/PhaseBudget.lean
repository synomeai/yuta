import K10.UseTree

namespace Yuta.K10.UseTree
open K1 Mixed K7

def fits : Edge → D → Prop
  | .index, d => d = 0
  | .pass b, d => within b d = true

variable {n : Nat}
def plug (x : Tree n) : Fin (n+1) → Tree n := Fin.cases x Tree.var
def application (e : Edge) (body : Tree (n+1)) (x : Tree n) : Tree n :=
  .add (.bind body) (.scale e x)

theorem tailBasis (i : Fin n) : (basis i.succ : Vec D _) = extend (basis i) := by
  funext j
  cases j using Fin.cases <;> simp [extend,basis,Ne.symm (Fin.succ_ne_zero i)]

theorem appDemand (e : Edge) (b : Tree (n+1)) (x : Tree n) (i : Fin n) :
    demand (application e b x) i = demand b i.succ + weight e * demand x i := by
  simp only [application,demand,uses,eval,tailBasis]

theorem betaDemand (b : Tree (n+1)) (x : Tree n) (i : Fin n) :
    demand (subst (plug x) b) i = demand b i.succ + demand b 0 * demand x i := by
  unfold demand
  rw [matrix]
  unfold act
  rw [total]
  have h : (fun j : Fin n => columns weight (plug x) i j.succ) = basis i := by
    funext j
    simp [columns,plug,uses,eval,basis,eq_comm]
  simp only [show ∀ j : Fin n, columns weight (plug x) i j.succ = basis i j from congrFun h,
    select (fun j : Fin n => uses weight b j.succ)]
  rw [Rig.ac,Rig.mc]
  rfl

theorem indexBeta (b : Tree (n+1)) (x : Tree n) (h : fits .index (demand b 0)) :
    demand (subst (plug x) b) = demand (application .index b x) := by
  funext i
  change demand b 0 = 0 at h
  rw [betaDemand,appDemand,h]
  rfl

-- Use the existing two-field budget lemma with a second, closed, linear
-- argument. Its mandatory use contributes zero to every free slot.
theorem betaOK (e : Edge) (b : Tree (n+1)) (x : Tree n) (g : Env n)
    (h : fits e (demand b 0)) (ok : OK g (demand (application e b x))) :
    OK g (demand (subst (plug x) b)) := by
  cases e with
  | index => rwa [indexBeta b x h]
  | pass u =>
    let v : Demand (n+2) := Fin.cases 1 (demand b)
    let z : Demand n := fun _ => 0
    have pre : (fun i : Fin n => (hi u * demand x i + hi .linear * z i) + v i.succ.succ)
        = demand (application (.pass u) b x) := by
      funext i
      rw [appDemand]
      simp only [z,v,Fin.cases_succ,weight,Rig.mc _ (0 : D),Rig.zm,Rig.ac _ (0 : D),Rig.za,Rig.ac]
    have post : act (bothMatrix (demand x) z) v = demand (subst (plug x) b) := by
      rw [bothAct]
      funext i
      rw [betaDemand]
      simp only [z,v,Fin.cases_succ,Rig.mc _ (0 : D),Rig.zm,Rig.ac _ (0 : D),Rig.za,Rig.ac]
      rfl
    rw [← post]
    exact splitBudget (b := u) (c := .linear) (demand x) z v h
      (show within .linear (1 : D) = true by decide) (by rw [pre]; exact ok)
end Yuta.K10.UseTree
