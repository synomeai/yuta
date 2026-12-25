import research.UK3.MorphismUsage
import research.UK3.Normalization

/-! Identity, composition, budgets, and the four uses of the one action:
local substitution, filling holes, unfolding definitions, linking. -/
namespace UK3
open UK2
open YutaUsage (D Q Mode Fits Rig rank)

variable {d e f : Env} {θ η : SigMap}

/-! Morphisms and substitutions compose -/

theorem SigMap.actId (t : Expr) : SigMap.act {} t = t := by
  induction t using Expr.rec (motive_2 := fun xs => xs.map (SigMap.act {}) = xs) <;>
    simp_all [SigMap.act]

theorem SigMap.actComp (η θ : SigMap) (t : Expr) : (η.comp θ).act t = η.act (θ.act t) := by
  induction t using Expr.rec
    (motive_2 := fun xs => xs.map (η.comp θ).act = (xs.map θ.act).map η.act) with
  | _ => simp_all [SigMap.act,SigMap.comp]

/-- `(η,r)` after `(θ,s)`: the images of variables go through both. -/
theorem SigMap.stages (cl : η.Closed) (s r : Sub) (t : Expr) :
    run r (η.act (run s (θ.act t))) = run (run r ∘ η.act ∘ s) ((η.comp θ).act t) := by
  rw [actRun cl,runRun,actComp]

theorem SigMap.compRow (η θ : SigMap) (r : Row) : (η.comp θ).row r = η.row (θ.row r) := by
  have eq : (η.comp θ).act = η.act ∘ θ.act := funext (actComp η θ)
  have fld : (η.comp θ).field = η.field ∘ θ.field := by
    funext x
    cases x <;> simp [SigMap.field,SigMap.binder,eq]
  simp [SigMap.row,eq,fld]

theorem Morphism.unit (d : Env) : Morphism d d (fun _ => false) {} := by
  have eq : SigMap.act {} = id := funext SigMap.actId
  have fld : SigMap.field {} = id := by funext x; cases x <;> simp [SigMap.field,SigMap.binder,eq]
  have row : SigMap.row {} = id := by funext r; simp [SigMap.row,eq,fld]
  refine ⟨fun _ _ => runGlobal _ _,?_,fun key f h => ⟨f,h,by simp [eq],by simp [row]⟩⟩
  intro a mem
  obtain ⟨i,lt,h⟩ := List.getElem_of_mem mem
  rw [SigMap.actId]
  exact .global (i := i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [← h])) rfl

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
    {g h : Ctx} {s : Sub} {t a} (j : Judges d g t a) (ok : avoids A t = true)
    (m : Maps e s (g.map θ.binder) h) :
    Judges e h (run s (θ.act t)) (run s (θ.act a)) := substitution sig (w.typed sig j ok) m

/-- Usage: first the weighted demand of the globals, then that of the variables. -/
theorem Filled.simultaneous {A : String → Bool} {vs : List Uses} (w : Filled d e A d.globals θ vs)
    (sig : Signature e) {g h : Ctx} {s : Sub} {G : Uses → Uses} {t a u}
    (j : Judges d g t a) (use : Spends d g t u) (ok : avoids A t = true)
    (hi : Usage.Upper (resources d g) u)
    (m : Usage.Partial e s (g.map θ.binder) h G)
    (mid : Usage.Upper (resources e (g.map θ.binder)) (besides (wire vs) g.length u)) :
    Judges e h (run s (θ.act t)) (run s (θ.act a)) ∧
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

def endpoint (m : Mode → D) (frame : Ctx) : Uses := fun i => ((frame[i]?).map fun b => m b.mode).getD 0

/-- Checking the two ends of the budget is enough for every use between them. -/
theorem wireBudget {frame target : Ctx} {vs : List Uses} (len : vs.length = frame.length)
    (lo : InBudget target (wire vs (endpoint Mode.low frame)))
    (hi : InBudget target (wire vs (endpoint Mode.weight frame)))
    {u} (ok : InBudget frame u) : InBudget target (wire vs u) := by
  intro i c
  constructor
  · refine Nat.le_trans (lo i c).1 (wireMono vs ?_ i.val c)
    intro j lt c
    have := (ok ⟨j,len ▸ lt⟩ c).1
    simpa [endpoint,List.getElem?_eq_getElem (len ▸ lt)] using this
  · refine Nat.le_trans (wireMono vs ?_ i.val c) (hi i c).2
    intro j lt c
    have := (ok ⟨j,len ▸ lt⟩ c).2
    simpa [endpoint,List.getElem?_eq_getElem (len ▸ lt)] using this

theorem besidesBudget {g : Ctx} {vs : List Uses}
    (safe : ∀ u, InBudget (d.globals.map Entry.binding) u → InBudget (e.globals.map Entry.binding) (wire vs u))
    {u} (ok : InBudget (resources d g) u) :
    InBudget (resources e (g.map θ.binder)) (besides (wire vs) g.length u) := by
  have fits : ∀ i b, (resources d g)[i]? = some b → Fits b.mode (u i) := by
    intro i b h
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact ok ⟨i,lt⟩
  intro ⟨i,lt⟩
  rw [besidesAt]
  by_cases small : i < g.length
  · have h := fits i g[i] (by simp [resources,List.getElem?_append_left small,small])
    simp only [small,ite_true]
    have eq : ((resources e (g.map θ.binder)).get ⟨i,lt⟩).mode = g[i].mode := by
      simp [resources,List.getElem_append_left (show i < (g.map θ.binder).length by simpa using small),SigMap.binder]
    rw [eq]; exact h
  · simp only [small,ite_false]
    have below : i - g.length < (e.globals.map Entry.binding).length := by
      simp [resources] at lt ⊢; omega
    have h := safe (fun j => u (g.length+j)) (by
      intro ⟨j,lt⟩
      exact fits _ _ (by
        rw [resources,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
        exact List.getElem?_eq_getElem lt)) ⟨i-g.length,below⟩
    have eq : (resources e (g.map θ.binder)).get ⟨i,lt⟩ = (e.globals.map Entry.binding).get ⟨i-g.length,below⟩ := by
      simp only [resources,List.get_eq_getElem]
      rw [List.getElem_append_right (by simpa using small)]
      simp
    rw [eq]; exact h

/-- What the checker accepted stays typed and within budget after filling. The
target term is not checked again. -/
theorem Filled.accepted {A : String → Bool} {vs : List Uses} (w : Filled d e A d.globals θ vs)
    (sig : Signature e) {g : Ctx} {t a p n}
    (run : infer d n true g t = .ok p) (eq : same p.ty a = .ok ())
    (budget : InBudget (resources d g) p.use) (ok : avoids A t = true)
    (safe : ∀ u, InBudget (d.globals.map Entry.binding) u → InBudget (e.globals.map Entry.binding) (wire vs u)) :
    Judges e (g.map θ.binder) (θ.act t) (θ.act a) ∧
      Spends e (g.map θ.binder) (θ.act t) (besides (wire vs) g.length p.use) ∧
      InBudget (resources e (g.map θ.binder)) (besides (wire vs) g.length p.use) := by
  obtain ⟨x,y⟩ := w.preserves sig (convert (UK3.sound d n run) eq) (counts d n run) ok (Usage.upperBudget budget)
  exact ⟨x,y,besidesBudget safe budget⟩

/-- One more hole, filled by a term that passes the checker. -/
theorem Filled.fill {A : String → Bool} {es : List Entry} {vs : List Uses} (w : Filled d e A es θ vs)
    {a : Entry} (fresh : Delta.Fresh es a.name)
    (ty : ∃ s, Judges {d with globals := es} [] a.binding.ty s) {x p n}
    (run : infer e n true [] x = .ok p) (eq : same p.ty (θ.act a.binding.ty) = .ok ())
    (kept : a.binding.mode.weight.get 0 = .many → Capture (resources e []) p.use) :
    Filled d e A (a::es) ⟨θ.fam,fun k => if k = a.name then x else θ.glob k⟩ (p.use::vs) :=
  .cons w fresh ty (convert (UK3.sound e n run) eq) (fun _ => counts e n run) kept

/-! Normal forms are not preserved -/

theorem stuckOpens : ∃ (θ : SigMap) (t : Expr), θ.Closed ∧ (∃ u, computeAt 9 t = .ok u ∧ u = t) ∧
    step (θ.act t) ≠ none := by
  refine ⟨{glob := fun _ => .lam .many .index (.univ 0) (.var 0)},.app (.global "f") (.univ 0),?_,?_,?_⟩
  · intro _ _; simp [up]
  · exact ⟨_,rfl,rfl⟩
  · simp [SigMap.act,step]

#print axioms Morphism.unit
#print axioms Morphism.comp
#print axioms Morphism.simultaneous
#print axioms Filled.simultaneous
#print axioms wireBudget
#print axioms Filled.accepted
#print axioms Filled.fill
#print axioms stuckOpens
end UK3
