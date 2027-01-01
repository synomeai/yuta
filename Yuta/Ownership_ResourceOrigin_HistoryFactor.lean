import Yuta.Ownership_ResourceOrigin_HistoryAlgebra
import Yuta.Kernel_ResourceOrigin_HistoryWitness

/-! The grade embedding is a canonical representative, not reconstruction
of the execution of an arbitrary checked program. -/
namespace Yuta.HistoryAlgebra.Factor
open H E Census YutaUsage Yuta.Origin
def strip : H → H
 | hole => hole
 | act o => act o
 | hide _ => hide (act .borrow)
 | seq u v => seq (strip u) (strip v)
theorem stripRun (i : E) (u : H) : summarize i (strip u) = summarize i u := by
  induction u <;> simp_all [strip,summarize]
theorem stripGrade (u : H) (i : Fin 2) : (bill (strip u)).get i = (bill u).get 1 := by
  induction u with
  | hole | act => rfl
  | hide u =>
    rw [erasedBill]
    change 0 = (0:Q) * _
    rw [Rig.zm]
  | seq u v h k =>
    rw [strip,plusBill,plusBill]
    change (bill (strip u)).get i + (bill (strip v)).get i = _
    rw [h,k]; rfl
def padding : Q → H
 | .none => hide (act .borrow)
 | .once => hide hole
 | .many => hide (seq hole hole)
def fill (r l : Q) := if r = l then (0:Q) else l
theorem raise (r l : Q) (e : rank r ≤ rank l) : r + fill r l = l := by
  cases r <;> cases l <;> first | rfl | contradiction
theorem factor (t : H) (l : Q) (h : rank (bill t |>.get 1) ≤ rank l) :
    ∃ u, key u = (l, (bill t).get 1,response t) := by
  let r := (bill t).get 1
  let p := padding (fill r l)
  have a : (bill p).get 0 = fill r l := by unfold p; cases fill r l <;> rfl
  have b : (bill p).get 1 = 0 := by unfold p; cases fill r l <;> rfl
  have c (i : E) : summarize i p = unit := by unfold p; cases fill r l <;> rfl
  refine ⟨seq (strip t) p,?_⟩
  simp only [key,plusBill,Prod.mk.injEq]
  refine ⟨?_,?_,(response_eq _ _).mpr ?_⟩
  · change (bill (strip t)).get 0 + (bill p).get 0 = l
    rw [stripGrade,a]; exact raise _ _ h
  · change (bill (strip t)).get 1 + (bill p).get 1 = _
    rw [stripGrade,b,Rig.az]
  · intro i; rw [summarize,stripRun,c]; cases summarize i t <;> rfl
#print axioms factor

def basic : Paths → H
 | [] => hide (act .borrow)
 | b::bs => seq (if b then hole else hide hole) (basic bs)
def liftD (u : D) := basic (sample u)
theorem pathsBasic (w : Paths) : paths (basic w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [basic,paths,ih]
theorem retract (u : D) : bill (liftD u) = u := by
  unfold liftD bill; rw [pathsBasic,sampled]
def power (i : E) : Q → E
 | .none => unit
 | .once => i
 | .many => thenE i i
theorem powerLaw (i : E) (u : D) : summarize i (liftD u) = power i (u.get 1) := by
  rcases casesD u with rfl|rfl|rfl|rfl|rfl|rfl <;> cases i <;> rfl
theorem plusPower (i : E) (j k : Q) :
    power i (j+k) = thenE (power i j) (power i k) := by
  cases i with
  | arrow b c => cases b <;> cases c <;> cases j <;> cases k <;> rfl
  | _ => cases j <;> cases k <;> rfl
theorem mulPower (i : E) (j k : Q) :
    power i (j*k) = power (power i k) j := by
  cases i with
  | arrow b c => cases b <;> cases c <;> cases j <;> cases k <;> rfl
  | _ => cases j <;> cases k <;> rfl
theorem plusLift (u v : D) :
    key (liftD (u+v)) = key (seq (liftD u) (liftD v)) := by
  apply (key_eq _ _).mpr
  exact ⟨by rw [plusBill,retract,retract,retract],
    fun i => by rw [summarize,powerLaw,powerLaw,powerLaw]; exact plusPower _ _ _⟩
theorem timesLift (u v : D) :
    key (liftD (u*v)) = key (sub (liftD v) (liftD u)) := by
  apply (key_eq _ _).mpr
  exact ⟨by rw [timesBill,retract,retract,retract],
    fun i => by rw [table,powerLaw,powerLaw,powerLaw]; exact mulPower _ _ _⟩
theorem hideLift (u : D) :
    key (liftD (e*u)) = key (hide (liftD u)) := by
  apply (key_eq _ _).mpr
  refine ⟨by rw [erasedBill,retract,retract],fun i => ?_⟩
  rw [powerLaw]; change power i ((0:Q) * _) = unit; rw [Rig.zm]; rfl
theorem collapseBasic (w : Paths) : key (basic w) = key (liftD (Yuta.Origin.measure w)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Yuta.Origin.measure,plusLift,basic]
    apply seqCongr _ ih
    cases b <;> apply (key_eq _ _).mpr <;> rw [retract] <;>
      exact ⟨(Rig.az _),fun i => by rw [powerLaw]; rfl⟩
open Yuta.Admission Yuta.Closure.Separation
theorem termLift (u : D) :
    ∃ t a w, TermOK d s t a w ∧ key (liftD (w 0)) = key (liftD u) := by
  obtain ⟨t,a,w,h,e⟩ := Yuta.Origin.Real.allSix u
  exact ⟨t,a,w,h,by rw [e]⟩
#print axioms plusLift
#print axioms timesLift
#print axioms hideLift
#print axioms collapseBasic
#print axioms termLift

open Surface.Machine (Generates)
theorem noExtraction {A : Type} (op : Surface.Machine.Emission.Ops A) (live : List Bool) :
    ¬ ∃ read : A → E, ∀ t a w c, TermOK d s t a w → Generates op d.sig s live t c →
      read c = summarize (arrow false true) (liftD (w 0)) := by
  rintro ⟨read,h⟩
  have see (i : Fin 3) : read (CheckedExamples.code op live true) =
      power (arrow false true) ((CheckedExamples.bill true i).get 1) := by
    have p := CheckedExamples.checked op live true i
    exact (h _ _ _ _ p.1 p.2).trans (powerLaw _ _)
  have fail : arrow false true = dead := (see 0).symm.trans (see 2)
  contradiction
theorem typedProjection {env : Fams} {scope : Scope} {t a w}
    (h : TermOK env scope t a w) :
    ∃ f : Nat → H, (∀ i, bill (f i) = w i) ∧
      (∀ i b, scope.frame[i]? = some b → Fits b.mode (bill (f i))) ∧
      (∀ i k, summarize k (f i) = power k ((w i).get 1)) :=
  ⟨fun i => liftD (w i), fun _ => retract _,fun i b e => by
    dsimp; rw [retract]; exact h.2.2 i b e, fun _ _ => powerLaw _ _⟩
#print axioms noExtraction
#print axioms typedProjection
def liveKeys := (keys.map Prod.snd).eraseDups
theorem reduced : liveKeys.length = 56 := by decide +kernel
#print axioms reduced

theorem split94 (l r : Q) (f : Response) :
    (l,r,f) ∈ keys ↔ rank r ≤ rank l ∧ (r,f) ∈ liveKeys := by
  unfold liveKeys
  rw [List.mem_eraseDups,List.mem_map]
  constructor
  · intro h
    refine ⟨?_,(l,r,f),h,rfl⟩
    obtain ⟨t,eq⟩ := (exactKeys _).mp h
    simp only [key,Prod.mk.injEq] at eq
    rw [← eq.1, ← eq.2.1]
    exact (bill t).ordered 0 1 (by decide)
  · rintro ⟨h,k,hk,e⟩
    obtain ⟨t,rfl⟩ := (exactKeys _).mp hk
    change ((bill t).get 1, response t) = (r,f) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (exactKeys _).mpr (factor t l h)
theorem rigid (u v : D) : key (liftD u) = key (liftD v) ↔ u = v := by
  constructor
  · intro h; simpa only [retract] using ((key_eq _ _).mp h).1
  · rintro rfl; rfl
theorem compatibleEvery (t : H) :
    ∃ x a w, TermOK d s x a w ∧ w 0 = bill t := Yuta.Origin.Real.allSix _
#print axioms split94
#print axioms rigid
#print axioms compatibleEvery
end Yuta.HistoryAlgebra.Factor
