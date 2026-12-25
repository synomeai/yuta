import research.UK2.Embedding
import research.UK3.Substitution
import YutaCore.Preservation
import research.UK25.Flow
namespace UK3
open YutaCore YutaUsage
open UK2 (embed mapVars lift Expr step)
variable {n m : Nat}

def RenOK (ρ : Ren n m) (d : Nat) :=
  ∀ i, (ρ i).val = if i.val < d then i.val else i.val + 1

theorem RenOK.next {ρ : Ren n m} {d} (h : RenOK ρ d) : RenOK (up ρ) (d+1) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [up]
  | succ j => simp [up,h j,apply_ite]

theorem rename (t : Term n) (ρ : Ren n m) (d : Nat) (h : RenOK ρ d) :
    embed (ren ρ t) = mapVars (shift 1) d (embed t) := by
  induction t generalizing m d with
  | var i =>
    simp [embed,ren,mapVars,shift,h i]
    split <;> simp_all <;> omega
  | _ => simp only [embed,ren,mapVars] <;> congr 1 <;> solve_by_elim [RenOK.next]

def Matches (xs : List Expr) (σ : Sub n m) (d : Nat) :=
  ∀ i, embed (σ i) = mapVars (replace xs) d (.var i.val)

theorem Matches.next {xs} {σ : Sub n m} {d} (h : Matches xs σ d) :
    Matches xs (under σ) (d+1) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [under,embed,mapVars]
  | succ j =>
    have hr : RenOK (Fin.succ : Ren m (m+1)) 0 := by intro z; simp
    simp only [under,Fin.cases_succ,wk,rename _ _ _ hr,h j,Fin.val_succ]
    by_cases hj : j.val < d
    · simp [mapVars,shift,hj]
    · simp [mapVars,hj,replace]
      split
      · exact lift_add d 1 _
      · simp [mapVars,shift,Nat.add_assoc]

theorem substitute (t : Term n) (xs : List Expr) (σ : Sub n m) (d : Nat)
    (h : Matches xs σ d) :
    embed (sub σ t) = mapVars (replace xs) d (embed t) := by
  induction t generalizing m d with
  | var i => exact h i
  | _ => simp only [embed,sub,mapVars] <;> congr 1 <;> solve_by_elim [Matches.next]

theorem one (x : Term n) : Matches [embed x] (single x) 0 := by
  intro i
  cases i using Fin.cases <;> simp [single,embed,mapVars,replace,lift_zero]

theorem two (x y : Term n) : Matches [embed y,embed x] (both x y) 0 := by
  intro i
  cases i using Fin.cases with
  | zero => simp [both,mapVars,replace,lift_zero]
  | succ j => simp only [both,Fin.cases_succ]; cases j using Fin.cases <;> simp [single,embed,mapVars,replace,lift_zero]

def Has (g : Ctx n) (e a : Expr) := ∃ t A, embed t = e ∧ embed A = a ∧ AtType g t A

theorem typedSub {g : Ctx n} {h : Ctx m} {σ : Sub n m} {xs : List Expr}
    {e a : Expr} (ok : Has g e a) (w : Maps g h σ) (r : Matches xs σ 0) :
    Has h (UK2.subst xs e) (UK2.subst xs a) := by
  obtain ⟨t,A,rfl,rfl,ty⟩ := ok
  exact ⟨_,_,substitute t xs σ 0 r,substitute A xs σ 0 r,ty.substitute w⟩

theorem head {t : Term n} {u : Expr} (red : step (embed t) = some u) :
    ∃ v, embed v = u ∧ Path t v := by
  cases t with
  | app f x =>
    cases f with
    | lam k b a e =>
      simp only [embed,step,Option.some.injEq] at red
      exact ⟨_,(substitute e _ _ _ (one x)).trans red,.beta⟩
    | _ => simp [embed,step] at red
  | split r M e =>
    cases r with
    | pack S x y =>
      simp only [embed,step,Option.some.injEq] at red
      exact ⟨_,(substitute e _ _ _ (two x y)).trans red,.openPair⟩
    | _ => simp [embed,step] at red
  | _ => simp [embed,step] at red

theorem preserve {g : Ctx n} {e a u : Expr} (ok : Has g e a)
    (red : step e = some u) : Has g u a := by
  obtain ⟨t,A,rfl,rfl,B,ty,conv⟩ := ok
  obtain ⟨v,rfl,p⟩ := head red
  exact ⟨v,A,rfl,rfl,(ty.preserve p).convert conv⟩

#print axioms typedSub
#print axioms preserve
end UK3

namespace UK3
open YutaCore YutaUsage
variable {n m : Nat}

theorem plannedSub {g : Ctx n} {h : Ctx m} {σ : Sub n m} {xs : List UK2.Expr}
    {t a : Term n} {p : Plan n} {r : Plan.Images n m}
    (ok : Accepted g t a p) (w : Admissible g h σ r p) (matchVars : Matches xs σ 0) :
    (∃ u b, UK2.embed u = UK2.subst xs (UK2.embed t) ∧
      UK2.embed b = UK2.subst xs (UK2.embed a) ∧ Accepted h u b (p.replace r)) ∧
    ∀ c : Fin 2, (fun i => ((p.replace r).demand i).get c) =
      act (fun i v => ((r v).demand i).get c) (fun v => (p.demand v).get c) := by
  obtain ⟨post,channels⟩ := UK25.typedFlow ok w
  exact ⟨⟨_,_,substitute t _ _ _ matchVars,substitute a _ _ _ matchVars,post⟩,channels⟩

#print axioms plannedSub
end UK3
