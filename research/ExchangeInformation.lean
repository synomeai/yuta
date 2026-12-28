import research.HolesRules
import research.ExchangeDependence
import research.HolesRequirementComposition
import research.CheckerTotalPreservation

/-! What is the least information to keep? Work over admissible inputs.
Decoding need only be defined on codes which can actually be produced. -/
namespace Yuta.Information
open RequirementRules
variable {X M N Y I : Type}

/-- Distinctions required of a representation. -/
def Keeps (send : X → M) (see : X → Y) := ∀ x y, send x = send y → see x = see y

abbrev Image (send : X → M) := {m : M // ∃ x, send x = m}
def emit (send : X → M) (x : X) : Image send := ⟨send x,x,rfl⟩

theorem decode_iff (send : X → M) (see : X → Y) :
    Factors see (emit send) ↔ Keeps send see := by
  constructor
  · exact fun h _ _ e => necessary h (Subtype.ext e)
  · intro h
    exact ⟨fun m => see (Classical.choose m.property),
      fun x => h _ x (Classical.choose_spec (emit send x).property)⟩

theorem total_iff [Nonempty Y] (send : X → M) (see : X → Y) :
    Factors see send ↔ Keeps send see := factor_iff ..

theorem empty_answer :
    Keeps (fun _ : Empty => ()) (@id Empty) ∧ ¬ Factors (@id Empty) (fun _ => ()) := by
  constructor
  · intro x; cases x
  · rintro ⟨f,_⟩; exact (f ()).elim

theorem trans {a : X → M} {b : X → N} {c : X → Y}
    (ab : Keeps a b) (bc : Keeps b c) : Keeps a c :=
  fun x y e => bc x y (ab x y e)

theorem together (send : X → M) (observe : I → X → Y) :
    Keeps send (fun x i => observe i x) ↔ ∀ i, Keeps send (observe i) :=
  ⟨fun h i x y e => congrFun (h x y e) i,fun h x y e => funext fun i => h i x y e⟩

/-- The result of a second stage must be independent of the first stage's
representative. This equivalence needs no inhabitant of the answer type. -/
theorem staged (send : X → M) (next : M → N) (see : X → Y) :
    Keeps (next ∘ send) see ↔ ∃ read : Image send → Y,
      (∀ x, read (emit send x) = see x) ∧ Keeps (fun m : Image send => next m.val) read := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := (decode_iff send see).mpr (fun x y e => h x y (congrArg next e))
    refine ⟨r,hr,?_⟩
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ eq
    exact (hr x).trans ((h x y eq).trans (hr y).symm)
  · rintro ⟨r,hr,k⟩ x y e
    exact (hr x).symm.trans ((k (emit send x) (emit send y) e).trans (hr y))

def indist (see : X → Y) : Setoid X :=
  ⟨fun x y => see x = see y,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩
def minimal (see : X → Y) (x : X) : Quotient (indist see) := Quotient.mk _ x

theorem minimal_iff (see : X → Y) (x y : X) : minimal see x = minimal see y ↔ see x = see y :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound (s := indist see) e⟩

theorem least (send : X → M) (see : X → Y) :
    Keeps send see ↔ Factors (minimal see) (emit send) := by
  rw [decode_iff]
  exact ⟨fun h x y e => (minimal_iff ..).mpr (h x y e),
    fun h x y e => (minimal_iff ..).mp (h x y e)⟩

open M1.Dependence M1.Requirements
theorem fields (read : X → I → M) (see : X → Y) (keep : I → Prop) :
    Enough read see keep ↔ Keeps (fun x (i : Subtype keep) => read x i.val) see :=
  ⟨fun h x y e => h x y fun i hi => congrFun e ⟨i,hi⟩,
   fun h x y e => h x y (funext fun i => e i.val i.property)⟩

theorem residual (send : X → M) (c : Context X N) (d : Context N Y) (p : Y → Prop) :
    Keeps send (Needs (chain c d) p) ↔ Keeps send (Needs c (Needs d p)) := by
  rw [show Needs (chain c d) p = Needs c (Needs d p) from funext fun x => propext (chain_iff c d p x)]

open UK2 UK3 M1.Wiring M1.Exchange
theorem clients {d : Env} {g h : Ctx} (sig : Signature d)
    (obs : ∀ i j, Wire d i j → Y) (send : Wire d g h → M) :
    Keeps send (Profile sig obs) ↔ ∀ a b, send a = send b → Eqv sig obs a b := by
  constructor
  · intro ok x y e i j p q
    exact congrArg (fun z => z i j p q) (ok x y e)
  · intro ok x y e
    funext i j p q
    exact ok x y e i j p q

end Yuta.Information
