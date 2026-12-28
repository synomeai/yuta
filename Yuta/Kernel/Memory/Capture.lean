import Yuta.Kernel.Memory.Unique

namespace Yuta.Memory
open UK2 UK3 Param
open YutaUsage (Mode Fits rank)
variable {d : Column} {g : Ctx} {t : Expr} {u : Uses} {e : Frag}

theorem Erase.mask (sig : Tidy d.sig) (closed : d.slots = []) (x : Erase d g t e)
    (p : Spends d g t u) : Mask u e.uses := by
  obtain ⟨_,z,m⟩ := erases closed p
  rw [x.unique sig (fun _ _ h => ⟨_,h,.refl _⟩) z]
  exact m

theorem Mask.linear (m : Mask u e.uses) {i} (f : Fits linear (u i)) : e.uses i = true :=
  (m i).2 (by rw [f.exact rfl]; rfl)

theorem Mask.silent (m : Mask u e.uses) {i b} (f : Fits b (u i)) (off : b.live = false) :
    e.uses i = false := by
  have le := (f 1).2
  have z : b.weight.get 1 = 0 := by
    cases b with
    | pass x => cases x <;> first | rfl | contradiction
    | _ => rfl
  rw [z] at le
  apply (m i).1
  generalize (u i).get 1 = q at *
  cases q <;> first | rfl | contradiction

theorem Mask.captured (m : Mask u e.uses) {i} (hit : e.uses i = true) :
    (u i).get 0 ≠ 0 := by
  intro z
  have le := (u i).ordered 0 1 (by decide)
  rw [z] at le
  have eq : (u i).get 1 = 0 := by
    generalize (u i).get 1 = q at *
    cases q <;> first | rfl | contradiction
  exact Bool.noConfusion (hit.symm.trans ((m i).1 eq))

-- A repeated closure cannot capture a runtime linear slot. This also
-- rules out erased evidence, using the logical channel of Capture.
theorem manyCapture (sig : Tidy d.sig) (closed : d.slots = [])
    {b A} (p : Spends d g (.lam .many b A t) u)
    (body : Erase d (⟨b,d.view.act A⟩::g) t e) {i : Nat} {x : Binder}
    (atSlot : g[i]? = some x) (live : x.mode.live = true)
    (hit : e.uses (i+1) = true) : x.mode = reuse := by
  cases p with
  | lam paid _ cap =>
    have w := cap rfl i x (by simpa [resources,closed] using atSlot)
    have q := w.resolve_right ((body.mask sig closed paid).captured hit)
    cases z : x.mode with
    | index | copied => rw [z] at live; contradiction
    | pass m =>
      rw [z] at live q
      cases m <;> first | rfl | contradiction

theorem linearBody (sig : Tidy d.sig) (closed : d.slots = [])
    {k A} (p : Spends d g (.lam k linear A t) u)
    (body : Erase d (⟨linear,d.view.act A⟩::g) t e) : e.uses 0 = true := by
  cases p with
  | lam paid f _ => exact (body.mask sig closed paid).linear f

-- The same slot cannot be loaded in both halves of a sequential expression.
theorem divide {l r : Uses} {f g : Frag} {i} (x : Mask l f.uses) (y : Mask r g.uses)
    (one : Fits linear (plus l r i)) :
    (f.uses i = true ∧ g.uses i = false) ∨ (f.uses i = false ∧ g.uses i = true) := by
  have eq := congrArg (fun d : YutaUsage.D => d.get 1) (one.exact rfl)
  change (l i).get 1 + (r i).get 1 = 1 at eq
  have a := x i
  have b := y i
  generalize (l i).get 1 = p at *
  generalize (r i).get 1 = q at *
  cases p <;> cases q <;> first | contradiction |
    exact Or.inl ⟨a.2 rfl,b.1 rfl⟩ | exact Or.inr ⟨a.1 rfl,b.2 rfl⟩

-- For a linear external variable, a selected arm either loads the slot
-- directly or passes it through exactly one live linear recursive call.
theorem linearBranch {ps bill ms u i} (cost : Bill ps bill)
    (arm : (ms,u) ∈ ps) (one : Fits linear (bill i)) (mask : Mask u e.uses) :
    (e.uses i = true ∧ descentCost ms 1 = 0) ∨
    (e.uses i = false ∧ descentCost ms 1 = 1) := by
  have eq := cost.pays arm i 1
  rw [one.exact rfl] at eq
  have y := eq (by decide)
  change rank ((u i).get 1) + descentCost ms 1 * 1 = 1 at y
  have hit := mask i
  generalize (u i).get 1 = q at *
  cases q <;> simp only [rank] at y
  · exact .inr ⟨hit.1 rfl,by omega⟩
  · exact .inl ⟨hit.2 rfl,by omega⟩
  · omega

end Yuta.Memory
