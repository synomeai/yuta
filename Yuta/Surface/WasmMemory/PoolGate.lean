import Yuta.Surface.PoolCheck
import Yuta.Surface.WasmMemory.Mixed
import Yuta.Surface.WasmMemory.Branches

open Surface.Wasm Memory Memory.Path LinearIR LinearIR.Rows.Multi Borrow Mixed Coverage
namespace MixedCoverage

theorem projection (D : Schema) : Projected D (defs D) := by
  intro key
  unfold defs
  generalize D.shapes = shapes
  induction shapes with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,rs⟩ := x
    simp only [List.map_cons,List.lookup_cons]
    split <;> simp_all

theorem compatible (D : Schema) : Compatible D ⟨defs D,field D⟩ := by
  constructor
  · intro k rs hit
    exact (projection D k).trans (by rw [hit]; rfl)
  intro k rs j row i kind name hit a b edge
  change (kind.root <|> field D k j i) = some name at edge
  cases kind <;> simp [IR.Kind.root,field,hit,a,b] at edge
  next key own =>
    cases own <;> simp_all

end MixedCoverage

namespace Surface.Wasm.PoolCheck

variable {m : Mixed.Image} {x : Input} {r : Pool.Report}

theorem evidence {P : Prop} {a : Except String (Evidence P)} (ok : failure a = none) : P := by
  cases a with
  | error => contradiction
  | ok h => exact h.down

def RowsChecked (m : Mixed.Image) :=
  ∀ i, i < m.D.signatures.size → issue m i = none

theorem rows_checked (ok : (inspect x r).accepted = true) : RowsChecked (image x r) := by
  intro i lt
  have a := (Bool.and_eq_true_iff.mp ok).2
  simp only [inspect,examine,Array.all_eq_true] at a
  have e := a i (by simpa using lt)
  rw [Array.getElem_ofFn] at e
  exact Option.isNone_iff_eq_none.mp e

private theorem assemble (m : Mixed.Image) (scope : Mixed.Scope)
    (glob : globalIssue x r m = none)
    (proj : Projected m.D m.w.defs) (compat : Compatible m.D m.w.dataLayout)
    (issues : ∀ i, i < m.D.signatures.size → (scope.has i = true ∨ m.w.fns[i]?.join.isSome = true) →
      issue m i = none)
    (closures : scope.indirect = true → ∀ i f, m.D.signatures[i]? = some f →
      f.role = .closure → scope.has i = true)
    (links : ∀ i, i < m.D.signatures.size → scope.has i = true → m.w.fns[i]?.join = none →
      scope = .all ∨ Mixed.check scope m i (budget (m.w.body i)) (m.publicAt i)
        (tasks ((m.w.body i).code,(m.w.body i).last)) = true) :
    Mixed.CheckedOn m scope := by
  unfold globalIssue at glob
  split at glob <;> try contradiction
  split at glob <;> try contradiction
  next count =>
    split at glob <;> try contradiction
    next closed =>
      have len : m.w.fns.size = m.D.signatures.size := by simpa using count
      have worker : ∀ i sg, m.w.fns[i]?.join = some sg →
          Workers.checkFlow m.w m.env i (budget (m.w.body i)) (tasks ((m.w.body i).code,(m.w.body i).last)) = true ∧
          failure (checkWorker m.w i sg m.env) = none := by
        intro i sg hit
        have lt : i < m.D.signatures.size := by
          rw [← len]
          apply Nat.lt_of_not_ge
          intro ge
          rw [Array.getElem?_eq_none ge] at hit
          contradiction
        have e := issues i lt (.inr (by simp [hit]))
        simp only [issue,Array.getElem?_eq_getElem lt,hit] at e
        split at e <;> try contradiction
        split at e <;> try contradiction
        exact ⟨by assumption,e⟩
      have info : ∀ i f, m.D.signatures[i]? = some f → (scope.has i = true ∨ m.w.fns[i]?.join.isSome = true) → MixedCoverage.row m i f m.w.fns[i]?.join := by
        intro i f h active
        have e := issues i (Array.getElem?_eq_some_iff.mp h).choose active
        simp only [issue,h] at e
        split at e <;> try contradiction
        exact evidence (by assumption)
      refine ⟨⟨?_⟩,fun i sg hit => ⟨(budget (m.w.body i)),(worker i sg hit).1⟩,evidence glob,proj,compat,
        by simpa using closed,closures,?_,?_⟩
      · intro i sg hit
        obtain ⟨cert,a,localOk,plan,pop,bind,attach,prog⟩ := evidence (worker i sg hit).2
        exact ⟨cert,a,localOk,plan,populated_of_check pop,bind,attach,prog⟩
      · intro i f active hit plain
        have a := info i f hit (.inl active)
        rw [plain] at a
        rcases links i (Array.getElem?_eq_some_iff.mp hit).choose active plain with rfl|test
        · exact a
        · exact ⟨a.1,(budget (m.w.body i)),test⟩
      · intro i f sg hit copy
        have a := info i f hit (.inr (by simp [copy]))
        rw [copy] at a; exact a

theorem checked (ok : (inspect x r).accepted = true) : Mixed.Checked (image x r) :=
  assemble (x := x) (r := r) _ .all
    (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp ok).1)
    (MixedCoverage.projection _) (MixedCoverage.compatible _)
    (fun i lt _ => rows_checked ok i lt) (by intros; rfl) (by intros; exact .inl rfl)

theorem checkedOn (s : Selection x) {a : Mixed.Scope}
    (ok : validates s.model s.verdict a = true) : Mixed.CheckedOn (image x s.report) a := by
  rw [s.formed,s.computed] at ok
  unfold inspect at ok
  let m := image x s.report
  change validates m (examine x s.report m) a = true at ok
  obtain ⟨glob,rows⟩ := Bool.and_eq_true_iff.mp ok
  refine assemble (x := x) (r := s.report) m a (Option.isNone_iff_eq_none.mp glob)
    (MixedCoverage.projection _) (MixedCoverage.compatible _) ?_ ?_ ?_
  · intro i lt active
    have hit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp rows i (List.mem_range.mpr lt))).1).1
    have e := Bool.or_eq_true_iff.mpr active
    simp only [e,Bool.not_true,Bool.false_or,examine] at hit
    rw [Array.getElem?_eq_getElem (by simpa using lt),Array.getElem_ofFn] at hit
    exact Option.isNone_iff_eq_none.mp hit
  · intro ptr i f decl role
    have hit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp rows i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp decl).choose))).1).2
    simpa [m,ptr,decl,role,show (IR.Role.closure == IR.Role.closure) = true by rfl] using hit
  · intro i lt active plain
    have hit := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows i (List.mem_range.mpr lt))).2
    right
    simpa [m,active,plain] using hit

theorem entry (s : Selection x) {a : Mixed.Scope}
    (ok : validates s.model s.verdict a = true) {i f h ns vs} (included : a.has i = true)
    (host : Mixed.HostArgs (image x s.report) i f h ns vs) (n : Nat) :
    Mixed.OK (Mixed.Eval (image x s.report) n (.enter i (Memory.enter h) vs))
      (Mixed.Result (image x s.report).D (Memory.enter h) ns f.result) :=
  Mixed.programOn (checkedOn s ok) included host.entered n

theorem included_from_host (s : Selection x) {direct i f h ns vs}
    (ok : included s direct i = true)
    (host : Mixed.HostArgs (image x s.report) i f h ns vs) (n : Nat) :
    Mixed.OK (Mixed.Eval (image x s.report) n (.enter i (Memory.enter h) vs))
      (Mixed.Result (image x s.report).D (Memory.enter h) ns f.result) := by
  obtain ⟨valid,inside⟩ := Bool.and_eq_true_iff.mp ok
  exact entry s (a := region (assess s direct).bad s.report.bodies.size) valid inside host n

theorem from_host (ok : (inspect x r).accepted = true) {i f h ns vs}
    (host : Mixed.HostArgs (image x r) i f h ns vs) (n : Nat) :
    Mixed.OK (Mixed.Eval (image x r) n (.enter i (Memory.enter h) vs))
      (Mixed.Result (image x r).D (Memory.enter h) ns f.result) :=
  Mixed.from_host (checked ok) host n

theorem selected (s : Selection x) (ok : s.verdict.accepted = true) :
    Mixed.Checked (image x s.report) :=
  checked (by rwa [s.computed] at ok)

theorem selected_from_host (s : Selection x) (ok : s.verdict.accepted = true) {i f h ns vs}
    (host : Mixed.HostArgs (image x s.report) i f h ns vs) (n : Nat) :
    Mixed.OK (Mixed.Eval (image x s.report) n (.enter i (Memory.enter h) vs))
      (Mixed.Result (image x s.report).D (Memory.enter h) ns f.result) :=
  Mixed.from_host (selected s ok) host n

end Surface.Wasm.PoolCheck
