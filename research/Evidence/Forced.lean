import Yuta.Surface.Sample
import Yuta.Kernel.Runs

open Yuta.Term Yuta.Term.Expr Yuta.Metatheory Surface
namespace Evidence

abbrev Facts := List (Nat × Expr)
def Adds (xs : List Expr) (before : Facts) (result : Option Facts) :=
  ∃ out, result = some out ∧ ∀ p ∈ out, p ∈ before ∨ Star (subst xs (.var p.1)) p.2

private theorem steps {α} {xs} {f : Facts → α → Option Facts} (ps : List α)
    (step : ∀ p ∈ ps, ∀ a, Adds xs a (f a p)) (a : Facts) :
    Adds xs a (ps.foldlM f a) := by
  induction ps generalizing a with
  | nil => exact ⟨a, rfl, fun _ h => .inl h⟩
  | cons p ps ih =>
    obtain ⟨b, e, hb⟩ := step p (by simp) a
    rw [List.foldlM_cons, e]
    obtain ⟨c, ec, hc⟩ := ih (fun q h => step q (List.mem_cons_of_mem _ h)) b
    exact ⟨c, ec, fun q h => (hc q h).elim (hb q) Or.inr⟩

/-- No match fails, and every newly recorded field is a reduct of the substitution. -/
theorem forcedAdds (xs : List Expr) (r i : Expr) (a : Facts)
    (h : Star (subst xs r) i) : Adds xs a (forced r i a) := by
  induction r,i,a using forced.induct with
  | case1 a v i =>
    rw [forced]
    split
    · exact ⟨a, rfl, fun _ m => .inl m⟩
    · refine ⟨_, rfl, fun p m => ?_⟩
      rcases List.mem_cons.mp m with rfl | hm
      · exact .inr h
      · exact .inl hm
  | case2 a k j rs l z ys diff =>
    simp only [subst, mapVars] at h
    obtain ⟨_,e,_⟩ := Machine.introParts h
    cases e
    simp at diff
  | case3 a k j rs l z ys same ih =>
    simp only [subst, mapVars] at h
    obtain ⟨_,e,_,parts⟩ := Machine.introParts h
    cases e
    rw [forced, ite_eq_right same]
    apply steps
    intro p m b
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
    simp only [List.getElem_zip, List.getElem_attach]
    apply ih b _ (List.getElem_mem ..)
    apply parts n
    · rw [List.getElem?_map, List.getElem?_eq_getElem (by simp at hn; omega)]
      rfl
    · exact List.getElem?_eq_getElem _
  | case4 r i a nv ni =>
    have e : forced r i a = some a := by
      rw [forced.eq_def]
      split
      · exact False.elim (nv _ rfl)
      · exact False.elim (ni _ _ _ _ _ _ rfl rfl)
      · rfl
    exact ⟨a, e, fun _ m => .inl m⟩

theorem forcedComputed (xs : List Expr) (r i : Expr) (a : Facts)
    (h : compute (subst xs r) = .ok i)
    (prior : ∀ p ∈ a, Star (subst xs (.var p.1)) p.2) :
    ∃ out, forced r i a = some out ∧ ∀ p ∈ out, Star (subst xs (.var p.1)) p.2 := by
  obtain ⟨out,e,ok⟩ := forcedAdds xs r i a (Yuta.Metatheory.Compute.star h)
  exact ⟨out,e,fun p m => (ok p m).elim (prior p) id⟩

-- An arbitrary initial table can already contradict the requested substitution.
private def bit (j : Nat) := Expr.intro "B" j []
example : subst [bit 0] (.var 0) = bit 0 ∧
    forced (.var 0) (bit 0) [(0,bit 1)] = some [(0,bit 1)] ∧ bit 0 ≠ bit 1 := by
  simp [subst, mapVars, lift, bit, forced, List.lookup]

#print axioms forcedAdds
#print axioms forcedComputed
end Evidence
