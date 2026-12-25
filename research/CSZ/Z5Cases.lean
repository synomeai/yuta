import research.CSZ.Z5Evidence
import research.CSZ.Z4Cases
import research.ConstructionSpec
import Tests.Language
import YutaRun.Realization

namespace Z5
-- Each constant implementation is permitted; identity combines their points.
theorem notLocal :
    ¬ ∃ Q : Pred (Bool × Bool), ∀ f : Bool → Bool,
      (f false = f true) ↔ only (fun g b => g b.1 = b.2) Q f := by
  rintro ⟨Q,h⟩
  have e := (h id).mpr fun b hb => (h (fun _ => b.1)).mp rfl b hb
  contradiction

-- Total candidates erase the distinction between no obligation and
-- a mandatory response of arbitrary value.
def free : Contract Unit Bool := ⟨fun _ => False,fun _ _ => True⟩
def must : Contract Unit Bool := ⟨fun _ => True,fun _ _ => True⟩
theorem totalOnly (r : Rel Unit Bool) (t : ∀ x, ∃ y, r x y) :
    free.ok r ∧ must.ok r := ⟨fun _ h => h.elim,fun x _ => ⟨t x,fun _ _ => trivial⟩⟩
theorem partialCase : ¬ free.refines must := by
  intro h
  obtain ⟨_,he⟩ := (h (fun _ _ => False) (fun _ e => e.elim) () trivial).1
  exact he

-- E6. Keep the full trace as the common argument of shape and behavior.
open Z4.Loan in
theorem loan : ¬ ∃ q : Pred (List (Fin 3)), ∀ w, legal w ↔ q (UsageTrace.visible w) := by
  rintro ⟨q,h⟩
  exact insufficient ⟨fun _ => q,h⟩

-- E9. The intermediate bytes are hidden only after connecting the same codec.
def graph {A B : Type} (f : A → B) : Rel A B := fun a b => f a = b
theorem codec {A B : Type} (old : A → B) (read : B → A) :
    (Contract.mk (fun _ => True) (@Eq A)).ok (Contract.seq (graph old) (graph read)) ↔
    ∀ a, read (old a) = a := by
  constructor
  · exact fun h a => ((h a trivial).2 _ ⟨old a,rfl,rfl⟩).symm
  · intro h a _
    refine ⟨⟨_,old a,rfl,rfl⟩,?_⟩
    rintro b ⟨v,hv,hb⟩
    exact (h a).symm.trans ((congrArg read hv).trans hb)

-- Evidence can carry two distinct certificates of exactly the same truth.
def audit : Checker (fun (_ _ : Unit) => True) Bool where
  check _ _ _ := true
  sound _ _ _ _ := trivial
  complete _ _ _ := ⟨false,rfl⟩
theorem auditLoss : ¬ Function.Injective (@Entry.ends _ _ (Cert audit)) := by
  intro h
  have e := (Entry.unique _).mp h () ()
  have z := e.elim ⟨false,rfl⟩ ⟨true,rfl⟩
  cases z

open ConstructionSpec in
theorem joint {C W B : Type} (d : Sem C W B) (p : Pred C) (q : C → W → B → Prop) (c : C) :
    Meets d (localSpec p q) c ↔
    p c ∧ (Contract.mk (fun _ => True) (q c)).ok (d c) := by
  constructor
  · exact fun h => ⟨h.1,fun x _ => ⟨h.2.1 x,h.2.2 x⟩⟩
  · exact fun h => ⟨h.1,fun x => (h.2 x trivial).1,fun x => (h.2 x trivial).2⟩

namespace Bridge
open YutaCore YutaUsage YutaLang ModuleBoundary YutaRun.Realization
-- Existing assembled product carries a proof on the actual term and plan.
abbrev Product := Σ A : Term 0, {v : Term 0 × Plan 0 // Accepted .nil v.1 A v.2}
def bundle (o : Output) : Product := ⟨o.ty,⟨(o.term,o.plan),o.accepted⟩⟩
def output (b : Product) : Output := ⟨b.2.val.1,b.1,b.2.val.2,b.2.property⟩
theorem outputBack (o : Output) : output (bundle o) = o := rfl
theorem productBack (b : Product) : bundle (output b) = b := rfl

theorem linked {I J K : Interface} {A : YutaRun.Realization.Contract I} {B B' : YutaRun.Realization.Contract J} {C : YutaRun.Realization.Contract K}
    (f : {v : Component I J // Carries v A B}) (g : {v : Component J K // Carries v B' C})
    (h : Offers B B') : Carries (chain f.val g.val) A C :=
  YutaRun.Realization.link f.property g.property h

-- Role test used in Resolve. This is a policy for a given slot.
def role (m : Mode) := if m == .pass .erased || m == .pass .ghostReuse then
  Role.proof else Role.impl
theorem tag (m : Mode) (r : Role) :
    ((m == .pass .erased || m == .pass .ghostReuse) == (r == .proof)) = true ↔
      r = role m := by
  cases r <;> cases m with
  | index => decide
  | pass p => cases p <;> decide

open YutaLang.Tests
-- Generate the role keyword from the target slot for two A4 providers.
def source (m : Mode) (body : String) :=
  (if role m == .proof then "Proof " else "Impl ") ++ body
def infer (field body : String) : String := Id.run do
  let .ok pkg := readFiles [buffer] | return ""
  let tel := pkg.spec.tel
  let [slot] := ((List.finRange tel.n).map tel.slots).filter (·.name == field) | return ""
  return source slot.mode body
def edit := infer "edit" (direct.drop 5).toString
def evidence := infer "writeLeft" (law.drop 6).toString
#guard (run ["Spec Only { fn reuse f(many linear x: U1): U1; }",
  "Impl Solo : Spec.Only { fn f(x) { x } }"] ["Impl.Solo"] "Only").toOption.isSome
#guard (run [include_str "../../Examples/A4/Identity.yuta",include_str "../../Examples/A4/Math.yuta"]
  ["Proof.Reflexive"] "Identity").toOption.isSome
#guard matchesCore [buffer,edit,evidence] first 10 20
#guard matchesCore [String.intercalate "\n" [buffer,edit,evidence]] first 10 20
#guard checkFailure (run [buffer,edit] ["Impl.Direct"]) "writeLeft"
#guard checkFailure (run allFiles ["Impl.Direct","Proof.RebuildLaw"]) "needs Impl.Rebuild"
-- Same proof body under a different provider name.
def renamed := evidence.replace "DirectLaw" "Alternative"
def sameProduct (x y : E Output) : Bool :=
  match x,y with
  | .ok a, .ok b => a.term == b.term && a.ty == b.ty && a.plan == b.plan
  | _,_ => false
#guard sameProduct (run allFiles first) (run [buffer,edit,renamed] ["Impl.Direct","Proof.Alternative"])
end Bridge
end Z5

namespace Z5
-- A finite, executable joint search over implementations and certificates.
def fits (x : Bool × Bool) := x.1 = true ∧ x.2 = x.1
instance (x : Bool × Bool) : Decidable (fits x) := by unfold fits; infer_instance
#guard (search fits [(false,false),(true,false),(true,true)]).map Subtype.val == some (true,true)
#guard (search fits [(false,false),(true,false)]).isNone
end Z5
