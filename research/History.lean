import research.LeastSystem

namespace Yuta.Foundation

/- A deterministic interface needs no coinductive test to separate states.
A finite sequence suffices, with failure distinct from every returned value. -/
namespace History
variable {X A O : Type} (view : X → O) (next : X → A → Option X)

def model : System X A O := ⟨view,fun x a y => next x a = some y⟩

def ask (x : X) : List A → Option O
  | [] => some (view x)
  | a::as => (next x a).bind fun y => ask y as

/-- For partial functions, equality of the sets of successor classes
is equality of mapped options, including the disabled case. -/
theorem single {x y : X} (h : save (model view next) x = save (model view next) y) (a : A) :
    (next x a).map (save (model view next)) = (next y a).map (save (model view next)) := by
  apply Option.ext
  intro z
  rw [Option.map_eq_some_iff, Option.map_eq_some_iff]
  have step := (enough (model view next)).next
  refine (step x a z).symm.trans (Iff.trans ?_ (step y a z))
  rw [h]

theorem test {x y : X} : save (model view next) x = save (model view next) y ↔
    ∀ as, ask view next x as = ask view next y as := by
  constructor
  · intro h as
    induction as generalizing x y with
    | nil => exact congrArg some ((stable _).see ((saved _).mp h))
    | cons a as ih =>
      let read : Small (model view next) → Option O :=
        Quotient.lift (fun z => ask view next z as) (fun _ _ r => ih ((saved _).mpr r))
      have e := congrArg (fun o => o.bind read) (single view next h a)
      simp only [Option.bind_map] at e
      exact e
  · intro h
    apply (saved _).mpr
    refine ⟨_, Stable.of_forward _ (Information.indist (ask view next))
      (fun e => Option.some.inj (congrFun e [])) ?_, funext h⟩
    intro p q eq a z l
    change next p a = some z at l
    cases f : next q a with
    | none => have := congrFun eq [a]; simp [ask,l,f] at this
    | some w =>
      refine ⟨w,f,funext fun as => ?_⟩
      simpa [ask,l,f] using congrFun eq (a::as)

/-- For deterministic steps the behavioural setoid is exactly the
static observation setoid of the whole finite-history response function. -/
theorem classes_eq : classes (model view next) = Information.indist (ask view next) :=
  Information.indist_eq _ _ fun _ _ =>
    (saved _).symm.trans ((test view next).trans funext_iff.symm)

end History
end Yuta.Foundation
