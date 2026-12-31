import research.ResourceOrigin.CopyChannels
import Yuta.Kernel.Walk
import research.ResourceOrigin.Equivalence
import Yuta.Kernel.DataRenaming

/-! The former copy test uses the same route grammar, with exact bills.
The reverse implication still needs independent typing evidence. -/
namespace Yuta.Admission.Unsettled
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Grant Fits)

open Yuta.CopyChannels (CopyableAt logical_forget kernel)
open Yuta.Metatheory.Compute (settled)

open Discarded in
/-- A function that may be called many times passes immediately. Its domain
can be Ω, whose only parallel reduct is itself. -/
theorem differ : ∃ d free a, Copyable d free a ∧ ¬ CopyableAt .logical d free a := by
  have fixed : ∀ {t}, Par omega t → t = omega := by
    intro t p
    have dupN : settled dup = true := by simp [dup,settled,Yuta.Term.step]
    cases p with
    | app l r => rw [← Compute.stable l dupN,← Compute.stable r dupN]; rfl
    | beta l r =>
      rw [← Compute.stable l (by simp [settled,Yuta.Term.step]),← Compute.stable r dupN]
      exact Option.some.inj spin
  have stuck : ∀ {t n}, Star t n → t = omega → n = omega := by
    intro t n p
    induction p with
    | refl => exact id
    | cons p _ ih => rintro rfl; exact ih (fixed p)
  refine ⟨{},fun _ => false,.pi .many .index omega (.univ 0),⟨_,.refl,by rw [copies]⟩,?_⟩
  rintro ⟨_,p,s,_⟩
  obtain ⟨_,_,rfl,l,_⟩ := p.pi
  rw [stuck l rfl] at s
  simp [settled,omega,dup,Yuta.Term.step] at s

#print axioms Yuta.CopyChannels.logical_iff
#print axioms Yuta.CopyChannels.kernel
#print axioms differ

namespace Old

def Asks (d : Sig) (g : Ctx) (b : Binder) : Prop :=
  (b.mode.logical == .many) = true → CopyableAt .logical d (marks g) b.ty

/-- A marked binder may only be given a type whose values can be copied. -/
def Gives (d : Sig) (g : Ctx) (m : Grant) (x : Expr) : Prop := m = .copied → CopyableAt .logical d (marks g) x

def Filled (d : Sig) (g : Ctx) (need : List Nat) (xs : List Expr) : Prop :=
  ∀ i ∈ need, ∀ x, xs[i]? = some x → CopyableAt .logical d (marks g) x

abbrev rules : Origin.Rules YutaUsage.D :=
  ⟨zero, delta, plus, Asks, Gives, Filled, Grant.consumes, Fits,
   fun b => times b.weight, spent, Reusable⟩

abbrev Admit := Origin.Rules.Route rules
abbrev ItemOK := Origin.Rules.Entry rules
abbrev Built := Origin.Rules.Module rules

abbrev TermOK := Origin.Rules.ValidAt rules

noncomputable abbrev policy : DataPolicy := ⟨Admit, Asks, CopyableAt .logical⟩
abbrev Tabled := TabledWith policy

end Old

variable {D : Fams} {S : Scope} {g : Ctx} {d : Sig}

/-- The old judgment retains every component of the bill. -/
theorem Old.projection : Origin.Rules.Projection Old.rules id :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
   fun ps => by change spent ps = spent (ps.map id); rw [List.map_id],
   fun _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl,
   fun h m => logical_forget (h m), fun h m => logical_forget (h m),
   fun h i hi x hx => logical_forget (h i hi x hx)⟩

theorem forgetAdmit {live t u} (a : Old.Admit D S live t u) : Admit D S live t u := by
  obtain ⟨v,h,e⟩ := Old.projection.liftRoute a
  exact (show v = u from e) ▸ h

/-! ## Recover a normal witness from the independent typing premises -/

theorem Old.guards (ok : Ready d) : Origin.Rules.Guards Old.rules d True where
  tidy _ := ok.tidy
  ask w j q m := (kernel (typeSN ok (w trivial) (j trivial))).mpr (q m)
  give w j q m := (kernel (ok.strong (w trivial) (j trivial).choose_spec)).mpr (q m)
  fill w j q i hi x hx :=
    (kernel (ok.strong (w trivial) (j trivial x (List.mem_of_getElem? hx)).choose_spec)).mpr (q i hi x hx)

theorem restore (ok : Ready D.sig) {live t u} (a : Admit D S live t u) :
    Formed D.sig S.ctx → Has D.sig S.ctx (S.at_ t) → Old.Admit D S live t u := by
  intro w j
  exact Old.projection.lower (Old.guards ok) a (fun _ => w) (fun _ => j)

theorem admit_iff (ok : Ready D.sig) (w : Formed D.sig S.ctx) {live t u} (j : Has D.sig S.ctx (S.at_ t)) :
    Admit D S live t u ↔ Old.Admit D S live t u :=
  ⟨fun a => restore ok a w j,forgetAdmit⟩

theorem termOK_iff (ok : Ready D.sig) (w : Formed D.sig S.ctx) {t a u} :
    TermOK D S t a u ↔ Old.TermOK D S t a u := by
  simpa only [id_eq, exists_eq_right] using
    (Old.projection.validAt (d := D) (s := S) (t := t) (a := a) (v := u)
      (Old.guards ok) (fun _ => w)).symm

/-- The actual decision also checks the written result type. -/
theorem termR_iff (ok : Ready D.sig) (n : Known D S) (t a : Expr) :
    @decide _ (termR ok n t a) = true ↔
      TypeOf D.sig S.ctx (S.at_ a) ∧ (∃ u, Old.Admit D S false a u) ∧ ∃ u, Old.TermOK D S t a u := by
  rw [@decide_eq_true_iff _ (termR ok n t a)]
  exact and_congr_right fun j =>
    and_congr (exists_congr fun _ => admit_iff ok n.formed ⟨_,j.choose_spec⟩)
      (exists_congr fun _ => termOK_iff ok n.formed)

theorem itemOK_iff (ok : Ready D.sig) (w : Formed D.sig S.ctx) {i} :
    ItemOK D S i ↔ Old.ItemOK D S i :=
  (Old.projection.entry (Old.guards ok) (fun _ => w)).symm

theorem formed {is} (h : Built D is) : Formed D.sig (scope is).ctx := by
  induction h with
  | nil => exact .nil
  | @cons is i _ j ih =>
    unfold scope Scope.add
    cases i.body with
    | none => exact .cons ih j.type.choose_spec
    | some => exact ih

theorem built_iff (ok : Ready D.sig) {is} : Built D is ↔ Old.Built D is :=
  BuiltWith.congr fun h => itemOK_iff ok (formed h)

/-! ## Declarations

A row checks each stored type in the context of its predecessors. The
`SmallW` premise supplies the type needed by both parts of `FieldW`. -/

theorem typeW_iff (ok : Ready D.sig) (w : Formed D.sig g) {a} :
    TypeW D g a ↔ TypeW D g a Old.policy :=
  and_congr_right fun j => exists_congr fun _ => admit_iff ok w ⟨_,j.choose_spec⟩

theorem smallW_iff (ok : Ready D.sig) (w : Formed D.sig g) {a} :
    SmallW D g a ↔ SmallW D g a Old.policy :=
  and_congr_right fun j => exists_congr fun _ => admit_iff ok w ⟨_,j⟩

theorem paramsW_iff (ok : Ready D.sig) (w : Formed D.sig g) {need i as} :
    ParamsW D need i g as ↔ ParamsW D need i g as Old.policy := by
  induction as generalizing i g with
  | nil => exact Iff.rfl
  | cons a as ih =>
    simp only [ParamsW,← typeW_iff ok w]
    exact and_congr_right fun h => ih (.cons w h.1.choose_spec)

theorem indexW_iff (ok : Ready D.sig) (w : Formed D.sig g) {as} :
    IndexW D g as ↔ IndexW D g as Old.policy := by
  induction as generalizing g with
  | nil => exact Iff.rfl
  | cons a as ih =>
    simp only [IndexW,← smallW_iff ok w]
    exact and_congr_right fun h => ih (.cons w h.1)

theorem fieldW_iff (ok : Ready D.sig) (w : Formed D.sig g) {f i b} (j : TypeOf D.sig g (still b.ty)) :
    FieldW D f i g b ↔ FieldW D f i g b Old.policy := by
  simp only [FieldW, Asks, Old.Asks, kernel (typeSN ok w j)]

theorem rowW_iff (ok : Ready D.sig) (w : Formed D.sig g) {f res i fs} :
    RowW D f res i g fs ↔ RowW D f res i g fs Old.policy := by
  induction fs generalizing i g with
  | nil => simp only [RowW,smallW_iff ok w]
  | cons a fs ih =>
    simp only [RowW,← smallW_iff ok w]
    exact and_congr_right fun _ => and_congr_right fun h =>
      and_congr (fieldW_iff ok w ⟨0,h.1⟩) (ih (.cons w h.1))

theorem headW_iff (ok : Ready D.sig) {f need} : HeadW D f need ↔ HeadW D f need Old.policy := by
  unfold HeadW
  rw [← paramsW_iff ok .nil]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h =>
      indexW_iff ok (h.formed .nil)

theorem dataOK_iff (K : Declared D.sig) {f need} : DataOK D f need ↔ DataOK D f need Old.policy := by
  simp only [DataOK,← headW_iff K.ready]
  exact and_congr_right fun h => forall_congr' fun _ => forall_congr' fun _ =>
    rowW_iff (h.header K).ready (ParamsW.opened K h)

theorem tabled_iff : Tabled D ↔ Old.Tabled D := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | push t j ih => exact .push ih ((dataOK_iff (Tabled.table t).1).mp j)
  · intro h
    induction h with
    | nil => exact .nil
    | push _ j ih => exact .push ih ((dataOK_iff ih.table.1).mpr j)

/-- Starting with checked declarations and entries discharges all ambient
hypotheses. Keep the written result type and the exact bill fixed. -/
theorem program_iff {is t a u} :
    (Tabled D ∧ Built D is ∧ TermOK D (scope is) t a u) ↔
    (Old.Tabled D ∧ Old.Built D is ∧ Old.TermOK D (scope is) t a u) := by
  rw [← tabled_iff]
  refine and_congr_right fun h => ?_
  have ok := h.table.2.ready
  rw [← built_iff ok]
  exact and_congr_right fun b => termOK_iff ok (formed b)

#print axioms termOK_iff
#print axioms termR_iff
#print axioms itemOK_iff
#print axioms built_iff
#print axioms dataOK_iff
#print axioms tabled_iff
#print axioms program_iff
end Yuta.Admission.Unsettled
