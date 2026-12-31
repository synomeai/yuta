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

/-- For partial deterministic systems, exactness of successor sets is
equivalent to commuting with the optional step, including rejection. -/
theorem exact_iff {Y : Type} (code : X → Y) (read : Y → O) (run : Y → A → Option Y) :
    Exact (model view next) code (model read run) ↔
      (∀ x, read (code x) = view x) ∧ (∀ x a, run (code x) a = (next x a).map code) := by
  constructor
  · intro h
    refine ⟨h.now, fun x a => Option.ext fun y => ?_⟩
    exact (h.next x a y).trans Option.map_eq_some_iff.symm
  · rintro ⟨now,step⟩
    refine ⟨now, fun x a y => ?_⟩
    change run (code x) a = some y ↔ _
    rw [step]
    exact Option.map_eq_some_iff

/-- A simulation need only hold on an invariant of the source. The
answer map can expose the final state or forget it and test success. -/
theorem mapAskOn {Y P : Type} (v : X → O) (f : X → A → Option X)
    (w : Y → P) (g : Y → A → Option Y) (p : X → Y) (read : O → P)
    (I : X → Prop) (closed : ∀ {x y}, I x → ∀ a, f x a = some y → I y)
    (now : ∀ x, I x → read (v x) = w (p x))
    (step : ∀ x, I x → ∀ a, (f x a).map p = g (p x) a)
    {x : X} (ok : I x) (as : List A) : (ask v f x as).map read = ask w g (p x) as := by
  induction as generalizing x with
  | nil => exact congrArg some (now x ok)
  | cons a as ih =>
    rw [ask,ask,← step x ok]
    cases e : f x a with
    | none => rfl
    | some y => exact ih (closed ok a e)

/-- A projection preserving answers and partial steps preserves every
finite experiment, including its first rejected request. -/
theorem mapAsk {Y : Type} (v : X → O) (f : X → A → Option X)
    (w : Y → O) (g : Y → A → Option Y) (p : X → Y)
    (now : ∀ x, v x = w (p x)) (step : ∀ x a, (f x a).map p = g (p x) a)
    (x : X) (as : List A) : ask v f x as = ask w g (p x) as := by
  exact (show ask v f x as = (ask v f x as).map id by cases ask v f x as <;> rfl).trans
    (mapAskOn v f w g p id (fun _ => True) (fun _ _ _ => trivial)
      (fun y _ => now y) (fun y _ => step y) (x := x) trivial as)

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

/-- Execute a partial step directly on the quotient. -/
def advance (q : Small (model view next)) (a : A) : Option (Small (model view next)) :=
  Quotient.lift (fun x => (next x a).map (save (model view next)))
    (fun _ _ h => single view next ((saved _).mpr h) a) q

theorem exactAdvance : Exact (model view next) (save (model view next))
    (model (reduced (model view next)).view (advance view next)) :=
  (exact_iff ..).mpr ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem replay (x : X) (as : List A) :
    ask (reduced (model view next)).view (advance view next) (save (model view next) x) as =
      ask view next x as :=
  (mapAsk view next (reduced (model view next)).view (advance view next)
    (save (model view next)) (fun _ => rfl) (fun _ _ => rfl) x as).symm

theorem test {x y : X} : save (model view next) x = save (model view next) y ↔
    ∀ as, ask view next x as = ask view next y as := by
  constructor
  · intro h as
    rw [← replay view next x, ← replay view next y, h]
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

/-- A quotient can answer all finite experiments exactly when it only
identifies states with equal observable behaviour. -/
theorem decode_iff (e : Setoid X) :
    Information.Factors (ask view next) (Quotient.mk e) ↔
      ∀ x y, e.r x y → save (model view next) x = save (model view next) y := by
  simp only [Information.lift_iff, test, funext_iff]

end History
end Yuta.Foundation
