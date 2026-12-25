import YutaLang.Exchange
import Tests.B60

open YutaLang.Exchange

-- The same public and provider names are deliberate. Only one body calls take.
private def exercise (old new : String) (split : Bool) : Except String Nat := do
  let spec := include_str "../Examples/B60/Spec.yuta"
  let proof := some (include_str "../Examples/B60/Proof.yuta")
  let r ← (select spec ⟨old,proof⟩ ⟨new,proof⟩).mapError Prod.snd
  let oldHelper := r.current.project.env.globals.any (·.name == "take")
  let newHelper := r.selected.project.env.globals.any (·.name == "take")
  unless newHelper == split && oldHelper != split do throw "wrong linkage"
  B60.transitionsWith fun x y => do
    unless (← r.invoke "step" x) == y do throw s!"wrong replacement output on {x}"

#eval show IO Unit from do
  let a := include_str "../Examples/B60/Impl.yuta"
  let b := include_str "../Examples/B61/Impl.yuta"
  for (x,y,split) in [(a,b,true),(b,a,false)] do
    let count ← IO.ofExcept (exercise x y split)
    IO.println s!"exchange: {count} transitions with selected take helper = {split}"

#print axioms YutaLang.Exchange.Replacement.origin
#print axioms YutaLang.Exchange.Replacement.success

-- Reusing the previous program would require an actual equality of projects.
section
variable {spec : String} {old new : Offer}
example (r : Replacement spec old new) (_stale : UK4.Program r.current.project)
    (fresh : UK4.Program r.selected.project) : UK4.Program r.selected.project := by
  fail_if_success exact _stale
  exact fresh
end
