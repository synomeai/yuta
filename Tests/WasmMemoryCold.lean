import Yuta.Surface_WasmMemory_PoolGate

open Surface.Wasm Memory Memory.Path LinearIR LinearIR.Rows.Multi Borrow Mixed Coverage
namespace MixedCoverage
deriving instance DecidableEq for IR.Sig

-- An empty table image and all the plan widths. These are concrete
-- machine inputs, independent of the compiler's final byte encoding.
def emptyHeap (m : Mixed.Image) :=
  initial 0 0 ((List.range m.w.fns.size).flatMap fun i => (m.w.ctx i).plan.sizes)
    (fun _ => word 0)

theorem registered (m : Mixed.Image) : m.w.Registered (emptyHeap m) := by
  intro j sg hit size mem
  have lt : j < m.w.fns.size := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [Array.getElem?_eq_none ge] at hit
    contradiction
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr lt,mem⟩

theorem limits (m : Mixed.Image) (c : Mixed.Checked m)
    (short : ∀ pair ∈ m.D.shapes, pair.2.length ≤ 8) :
    Small m.D (emptyHeap m).start ∧ Reg m (emptyHeap m) := by
  have sizes : ∀ key rows, m.D.shapes.lookup key = some rows → rows.length ≤ 8 := by
    intro key rows hit
    apply short (key,rows)
    generalize m.D.shapes = shapes at hit ⊢
    induction shapes with
    | nil => contradiction
    | cons pair tail ih =>
      obtain ⟨name,rs⟩ := pair
      simp only [List.lookup_cons] at hit
      split at hit
      · next e => simp_all
      · exact List.mem_cons_of_mem _ (ih hit)
  constructor
  · intro key rows j hit atRow
    have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp atRow).choose (sizes _ _ hit)
    exact ⟨lt,Nat.lt_trans lt (by decide)⟩
  · refine ⟨registered m,bounded_constants (initial_good _ _ _ _ (by change 2 ≤ 65536; decide)) ?_⟩
    intro key rows hit
    rw [c.project] at hit
    obtain ⟨rs,eq,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [List.length_map]; exact sizes key rs eq

def zeros (f : IR.Sig) : List Operand := f.args.map fun _ => .const 0

def Launch (m : Mixed.Image) (i : Nat) :=
  ∃ f vs, Host m i f (emptyHeap m) [] vs ∧ (∀ t ys, Mixed.Result m.D (emptyHeap m) [] f.result (.ok (t,ys)) →
      Host m i f (reset t) [] vs) ∧
    ∀ n, OK (Mixed.Eval m n (.enter i (emptyHeap m) vs))
      (Mixed.Result m.D (emptyHeap m) [] f.result)

def launch (m : Mixed.Image) (c : Mixed.Checked m) (i : Nat) :
    Except String (Evidence (Launch m i)) := do
  let some f := m.D.signatures[i]? | throw "export index"
  let role ← need (f.role = .entry) "export role"
  let plain ← need (m.w.fns[i]?.join.isNone = true) "export mode"
  let hit ← need (m.D.signatures[i]? = some f) "export declaration"
  let short ← need (∀ pair ∈ m.D.shapes, pair.2.length ≤ 8) "tag bound"
  let inputs ← BorrowCoverage.args m.D [] f.args (zeros f)
  return ⟨by
    obtain ⟨small,reg⟩ := limits m c short.down
    have fit : (emptyHeap m).pages ≤ 65536 := by change 2 ≤ 65536; decide
    have w : World (emptyHeap m) [] :=
      ⟨initial_good _ _ _ _ fit,by constructor <;> simp⟩
    have valid : Borrow.Valid m.D {heap := emptyHeap m} [] [] :=
      ⟨w,small,fun _ => show 0 < modulus by decide,by simp [Models]⟩
    have host := cold (h := emptyHeap m) (count := 0) (bytes := 0)
      (sizes := (List.range m.w.fns.size).flatMap fun j => (m.w.ctx j).plan.sizes)
      (image := fun _ => word 0) rfl fit hit.down role.down (Option.isNone_iff_eq_none.mp plain.down)
      small reg (operands inputs.down valid)
    refine ⟨f,_,host,?_,program c host⟩
    intro t ys done
    exact restart host (by change 8 % 8 = 0; decide) done host.typed⟩

end MixedCoverage
