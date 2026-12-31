import research.LinkObservation
import Yuta.Surface.Parse

namespace Yuta.Foundation

namespace Source
open Surface

structure Public where
  run : String → List String → Err String
  links : Link.Key

abbrev Input := Err (List Surface.Spec)
def read (src : Input) : Err Public := do
  let xs ← src
  let w := release (← certify build xs)
  return ⟨w.run,Link.key w.world.env.kernel⟩

inductive Command where
  | append (file text : String)
  | fill (most index : Nat)

/-- Search order and absence of a candidate are observable. We do not
expose the searcher's separate exhaustion flag in this interface. -/
def advance (src : Input) (a : Command) : Option Input :=
  match src with
  | .error _ => none
  | .ok xs => match a with
    | .append f t => some ((parse f t).map fun ys => xs ++ ys)
    | .fill n i => match fillHoles xs [] n with
      | .error e => some (.error e)
      | .ok (found,_) => found[i]?.map fun a => .ok a.program

abbrev system := History.model read advance
abbrev code := save system
theorem exactHistory {x y : Input} :
    code x = code y ↔ ∀ cmds, History.ask read advance x cmds = History.ask read advance y cmds :=
  History.test read advance

theorem lowerBound {C : Type} (f : Input → C)
    (answer : C → List Command → Option (Err Public))
    (ok : ∀ x as, answer (f x) as = History.ask read advance x as)
    {x y} (eq : f x = f y) : code x = code y :=
  exactHistory.mpr fun as => by rw [← ok,← ok,eq]

theorem runResult (x : Input) (key : String) (args : List String) :
    ((reduced system).view (code x) >>= fun p => p.run key args) =
      (do let xs ← x; let w ← certify build xs; (release w).run key args : Err String) := by
  change (read x >>= _) = _
  cases x with
  | error => rfl
  | ok xs =>
    change ((Except.bind (certify build xs) _) >>= _) = Except.bind (certify build xs) _
    cases certify build xs <;> rfl
end Source
end Yuta.Foundation
