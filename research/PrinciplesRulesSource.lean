import research.PrinciplesRulesLink
import Yuta.Surface.Parse

namespace Yuta.Foundation

/- A deterministic interface needs no coinductive test to separate states.
A finite sequence suffices, with failure distinct from every returned value. -/
namespace History
variable {X A O : Type} (view : X → O) (next : X → A → Option X)

def model : System X A O := ⟨view,fun x a y => next x a = some y⟩

def ask (x : X) : List A → Option O
  | [] => some (view x)
  | a::as => (next x a).bind fun y => ask y as

theorem test {x y : X} : save (model view next) x = save (model view next) y ↔
    ∀ as, ask view next x as = ask view next y as := by
  rw [saved]
  constructor
  · intro h as
    induction as generalizing x y with
    | nil => exact congrArg some ((stable _).see h)
    | cons a as ih =>
      simp only [ask]
      cases e : next x a with
      | some v =>
        obtain ⟨w,f,p⟩ := (stable _).go h a v e
        rw [show next y a = some w from f]
        exact ih p
      | none =>
        cases f : next y a with
        | none => rfl
        | some w =>
          obtain ⟨v,m,_⟩ := (stable _).back h a w f
          exact absurd (show next x a = some v from m) (by simp [e])
  · intro h
    let R := fun p q => ∀ as, ask view next p as = ask view next q as
    have go : ∀ {p q}, R p q → Forward (model view next) R p q := by
      intro p q eq a z l
      change next p a = some z at l
      cases f : next q a with
      | none => have := eq [a]; simp [ask,l,f] at this
      | some w =>
        refine ⟨w,f,?_⟩
        intro as
        simpa [ask,l,f] using eq (a::as)
    refine ⟨R,⟨?_,go,?_⟩,h⟩
    · intro p q eq; exact Option.some.inj (eq [])
    · intro p q eq a z f
      obtain ⟨w,m,t⟩ := go (p := q) (q := p) (fun as => (eq as).symm) a z f
      exact ⟨w,m,fun as => (t as).symm⟩
end History

namespace Source
open Surface

structure Public where
  run : String → List String → Err String
  links : Link.Key

abbrev Input := Err (List Module)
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
