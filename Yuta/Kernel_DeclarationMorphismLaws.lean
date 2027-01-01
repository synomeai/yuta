import Yuta.Kernel_MorphismLaws
import Yuta.Kernel_MorphismAccounting
import Yuta.Kernel_EnvironmentNormalization

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

/-! Identity, composition, budgets, and the four uses of the one action:
local substitution, filling holes, unfolding definitions, linking. -/
namespace Yuta.Metatheory
open Yuta.Term
open YutaUsage (D Q Grant Fits Rig rank)

variable {d e f : Env} {θ η : SigMap}

/-! Morphisms and substitutions compose -/

theorem Morphism.unit (d : Env) : Morphism d d (fun _ => false) {} := by
  have eq : SigMap.act {} = id := funext SigMap.actId
  have fld : SigMap.field {} = id := by funext x; cases x <;> simp [SigMap.field,SigMap.binder,eq]
  have row : SigMap.row {} = id := by funext r; simp [SigMap.row,eq,fld]
  refine ⟨fun _ _ => runGlobal _ _,?_,fun key f h => ⟨f,h,by simp [eq],by simp [row]⟩⟩
  intro a mem
  obtain ⟨i,lt,h⟩ := List.getElem_of_mem mem
  rw [SigMap.actId]
  exact .global (Yuta.Typing.Ordered.listedEntry (i := i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [← h])) rfl)

/-- Type holes of the composite are those of `d` that either step fills. -/
theorem Morphism.comp {A B : String → Bool} (w : Morphism d e A θ) (v : Morphism e f B η)
    (sig : Signature f) (images : ∀ a ∈ d.globals, avoids B (θ.glob a.name) = true) :
    Morphism d f (fun k => A k || B (θ.fam k)) (η.comp θ) := by
  refine ⟨?_,?_,?_⟩
  · intro key s
    change run s (η.act (θ.glob key)) = _
    have h := congrArg η.act (w.closed key (fun _ => .univ 0))
    rw [SigMap.actRun v.closed] at h
    change run s (η.act (θ.glob key)) = η.act (θ.glob key)
    rw [← h,runRun]
    congr 1
    funext i
    simp [SigMap.act]
  · intro a mem
    rw [SigMap.actComp]
    exact v.typed sig (w.globals a mem) (images a mem)
  · intro key g found
    obtain ⟨g',found',ix,rows⟩ := w.families key g found
    obtain ⟨g'',found'',ix',rows'⟩ := v.families _ g' found'
    refine ⟨g'',found'',?_,?_⟩
    · rw [ix',ix,List.map_map]
      exact List.map_congr_left fun t _ => (SigMap.actComp η θ t).symm
    · cases a : A key <;> cases b : B (θ.fam key) <;>
        simp only [a,b,Bool.false_eq_true,ite_false,ite_true,Bool.or_false,Bool.or_true] at rows rows' ⊢
      · rw [rows',rows,List.map_map]
        exact List.map_congr_left fun r _ => (SigMap.compRow η θ r).symm
      · rw [rows] at rows'; simpa using rows'
      · exact rows
      · exact rows

/-! Both halves of the action at once -/

/-- `(θ,s)`: fill the globals by `θ`, then the variables by `s`. -/
theorem Morphism.simultaneous {A : String → Bool} (w : Morphism d e A θ) (sig : Signature e)
    {g h : Ctx} {s : Sub} {t a} (j : TypesWith Listed (asSig d) g t a) (ok : avoids A t = true)
    (m : Maps e s (g.map θ.binder) h) :
    TypesWith Listed (asSig e) h (run s (θ.act t)) (run s (θ.act a)) := substitution sig (w.typed sig j ok) m

/-- Usage: first the weighted demand of the globals, then that of the variables. -/
theorem Filled.simultaneous {A : String → Bool} {vs : List Uses} (w : Filled d e A d.globals θ vs)
    (sig : Signature e) {g h : Ctx} {s : Sub} {G : Uses → Uses} {t a u}
    (j : TypesWith Listed (asSig d) g t a) (use : Spends d g t u) (ok : avoids A t = true)
    (hi : Usage.Upper (resources d g) u)
    (m : Usage.Partial e s (g.map θ.binder) h G)
    (mid : Usage.Upper (resources e (g.map θ.binder)) (besides (wire vs) g.length u)) :
    TypesWith Listed (asSig e) h (run s (θ.act t)) (run s (θ.act a)) ∧
      Spends e h (run s (θ.act t)) (G (besides (wire vs) g.length u)) := by
  obtain ⟨x,y⟩ := w.preserves sig j use ok hi
  exact ⟨substitution sig x m.typed,Usage.partialMove sig y m mid⟩

/-! Budgets -/

theorem wireMono (vs : List Uses) {u v : Uses}
    (h : ∀ i < vs.length, ∀ c, rank ((u i).get c) ≤ rank ((v i).get c)) (k : Nat) (c : Fin 2) :
    rank ((wire vs u k).get c) ≤ rank ((wire vs v k).get c) := by
  induction vs generalizing u v with
  | nil => exact Nat.le_refl _
  | cons w vs ih =>
    exact YutaUsage.addMono _ _ _ _
      (YutaUsage.mulMono _ _ _ _ (h 0 (by simp) c) (Nat.le_refl _))
      (ih (u := tail u) (v := tail v) fun i lt => h (i+1) (by simpa using lt))

theorem besidesBudget {g : Ctx} {vs : List Uses}
    (safe : InBudget (e.globals.map Entry.binding) (wire vs (ceiling (d.globals.map Entry.binding))))
    {u} (ok : InBudget (resources d g) u) :
    InBudget (resources e (g.map θ.binder)) (besides (wire vs) g.length u) := by
  induction g generalizing u with
  | nil => exact ((wireLinear vs).add.budget_iff _ _).mpr safe u ok
  | cons b g ih =>
    have src := Yuta.Typing.Budget.iff_fin.mpr ok
    have rest := ih (u := tail u) (Yuta.Typing.Budget.iff_fin.mp
      (fun i c found => src (i+1) c found))
    apply Yuta.Typing.Budget.iff_fin.mp
    intro i c found
    cases i with
    | zero =>
      change some (θ.binder b) = some c at found
      cases found
      exact src 0 b rfl
    | succ i => exact Yuta.Typing.Budget.iff_fin.mpr rest i c found

/-- What the checker accepted stays typed and within budget after filling. The
target term is not checked again. -/
theorem Filled.accepted {A : String → Bool} {vs : List Uses} (w : Filled d e A d.globals θ vs)
    (sig : Signature e) {g : Ctx} {t a p n}
    (run : infer d n true g t = .ok p) (eq : same p.ty a = .ok ())
    (budget : InBudget (resources d g) p.use) (ok : avoids A t = true)
    (safe : InBudget (e.globals.map Entry.binding) (wire vs (ceiling (d.globals.map Entry.binding)))) :
    TypesWith Listed (asSig e) (g.map θ.binder) (θ.act t) (θ.act a) ∧
      Spends e (g.map θ.binder) (θ.act t) (besides (wire vs) g.length p.use) ∧
      InBudget (resources e (g.map θ.binder)) (besides (wire vs) g.length p.use) := by
  obtain ⟨x,y⟩ := w.preserves sig (convert (Yuta.Metatheory.sound d n run) eq) (counts d n run) ok (Usage.upperBudget budget)
  exact ⟨x,y,besidesBudget safe budget⟩

/-- One more hole, filled by a term that passes the checker. -/
theorem Filled.fill {A : String → Bool} {es : List Entry} {vs : List Uses} (w : Filled d e A es θ vs)
    {a : Entry} (fresh : Delta.Fresh es a.name)
    (ty : ∃ s, TypesWith Listed (asSig {d with globals := es}) [] a.binding.ty s) {x p n}
    (run : infer e n true [] x = .ok p) (eq : same p.ty (θ.act a.binding.ty) = .ok ())
    (kept : a.binding.mode.weight.get 0 = .many → Capture (resources e []) p.use) :
    Filled d e A (a::es) ⟨θ.fam,fun k => if k = a.name then x else θ.glob k⟩ (p.use::vs) :=
  .cons w fresh ty (convert (Yuta.Metatheory.sound e n run) eq) (fun _ => counts e n run) kept

/-! Normal forms are not preserved -/

#print axioms Morphism.unit
#print axioms Morphism.comp
#print axioms Morphism.simultaneous
#print axioms Filled.simultaneous
#print axioms Additive.budget_iff
#print axioms Filled.accepted
#print axioms Filled.fill
end Yuta.Metatheory
