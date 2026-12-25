import research.DiscoverView
import YutaLang.Replay

/-! Replay the finite observation learner on the checked B3.1 library. -/
namespace ReplayView
open DiscoverView YutaLang YutaLang.Replay

def certified {n m : Nat} (step : Fin m → Fin n → Fin n) (goal : Fin n → Bool) :
    Option {ts // Exact step goal ts} :=
  let xs := List.finRange n
  let ops := List.finRange m
  let k := (remaining step goal xs [[]]).length + 1
  match h : learn step goal xs ops k [[]] with
  | none => none
  | some ts => some ⟨ts,correct step goal (fun x => by simp [xs])
      (fun a => by simp [ops]) (by simp) h⟩

def analyze (t : Task) (limit : Nat) : Except String (Nat × List (List String)) := do
  let rules := ((t.rules.filter fun r => !t.conserve || r.preserves).take limit).toArray
  let n := t.dom.values.size
  unless rules.all (fun r => r.table.size == n && r.table.all (· < n)) do
    throw "table not total"
  let step := fun (a : Fin rules.size) (x : Fin n) =>
    let v := rules[a].table[x.val]!
    if h : v < n then (⟨v,h⟩ : Fin n) else x
  let goal := fun x : Fin n => ordered t x.val
  let some tests := certified step goal | throw "learner exhausted"
  let images := (List.finRange n).map fun x => tests.val.map fun w => goal (run step w x)
  return (images.eraseDups.length,tests.val.map fun w => w.map fun i => rules[i].name)

def library := UK35.Bridge.verify (include_str "../Examples/B31/Cells/Spec.yuta")
    (include_str "../Examples/B31/Cells/Impl.yuta") (some (include_str "../Examples/B31/Cells/Proof.yuta"))
def strong := prepare (include_str "../Examples/B31/Order.yuta") library
def weak := prepare (include_str "../Examples/B31/Weak.yuta") library

#guard ((strong.bind (analyze · 3)).toOption.map (fun (n,ws) => (n,ws.length))) == some (12,11)
#guard (strong.bind (analyze · 1)).toOption == some (3,[["left"],[]])
#guard ((weak.bind (analyze · 4)).toOption.map Prod.fst) == some 12

-- A goal tested for all outputs, as in B3.1, is preserved if two images
-- have the same set of signatures. No restriction on continuation length.
theorem images {A Op : Type} {step : Op → A → A} {goal : A → Bool} {ts}
    (ok : Exact step goal ts) (xs ys : List A)
    (cover : ∀ y ∈ ys, ∃ x ∈ xs, Same step goal ts x y)
    (w : List Op) (h : ∀ x ∈ xs, goal (run step w x) = true) :
    ∀ y ∈ ys, goal (run step w y) = true := by
  intro y hy
  obtain ⟨x,hx,e⟩ := cover y hy
  exact ((ok x y).mp e w).symm.trans (h x hx)

end ReplayView
