import research.ResourceOrigin.Equivalence
import research.ResourceOrigin.Six
import research.Closure.Separation
import Yuta.Kernel.SlotCode
open Yuta.Term Yuta.Metatheory Yuta.Admission YutaUsage Yuta.Origin Yuta.Closure.Separation
open Surface.Machine (Generates)

/-! Logical events and the limits of observations after erasure. A path
counts a potential use. Its bit records whether that use survives. -/
namespace Yuta.Origin.History
open Yuta.Closure (acceptance)
theorem identical {A : Type} (op : Surface.Machine.Native.Ops A)
    (live : List Bool) (m : Mode) :
    Generates op d.sig s live (drop m) (op.beta op.empty op.empty) := by
  have e := Generates.redex (o := op) (d := d.sig) (s := s) (l := live)
    (k := .many) (b := m) (a := .univ 1) (e := .univ 0) (x := .var 0)
    .univ .slot
  simpa [drop,Yuta.Closure.Cut.call,Surface.Machine.betaDemand,Surface.Machine.free] using e

theorem impossible {A Z : Type} (op : Surface.Machine.Native.Ops A)
    (live : List Bool) (trace : A → Z) :
    ¬ ∃ read : Z → Uses, ∀ m c u,
      Generates op d.sig s live (drop m) c →
      TermOK d s (drop m) (.univ 1) u → read (trace c) = u := by
  rintro ⟨read,law⟩
  have a := law _ _ _ (identical op live .index)
    (acceptance.mp (paid .index (by decide) (by decide)))
  have b := law _ _ _ (identical op live (.pass .reuse))
    (acceptance.mp (paid (.pass .reuse) (by decide) (by decide)))
  exact difference.2.2.2 (a.symm.trans b)

theorem noAdmission {A Z : Type} (op : Surface.Machine.Native.Ops A)
    (live : List Bool) (trace : A → Z) :
    ¬ ∃ test : Z → Prop, ∀ m c,
      Generates op d.sig s live (drop m) c →
      (test (trace c) ↔ ∃ u, TermOK d s (drop m) (.univ 1) u) := by
  rintro ⟨test,law⟩
  have yes := (law _ _ (identical op live .index)).mpr
    ⟨_,acceptance.mp (paid .index (by decide) (by decide))⟩
  obtain ⟨u,h⟩ := (law _ _ (identical op live (.pass .linear))).mp yes
  exact difference.2.2.1 ⟨u,acceptance.mpr h⟩

def step : Port → Bool → Option Port
  | .absent, _ => none
  | .exact l, e => if l = e then some .absent else none
  | .free l, e => if e && !l then none else some (.free l)

def run (p : Port) : Paths → Option Port
  | [] => some p
  | e::es => (step p e).bind fun q => run q es

def finish : Port → Prop
  | .exact _ => False
  | _ => True

def good (p : Port) (w : Paths) := ∃ q, run p w = some q ∧ finish q

theorem seq (x y : Paths) (p : Port) :
    run p (x ++ y) = (run p x).bind (fun q => run q y) := by
  induction x generalizing p with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append,run,Option.bind_assoc]
    exact congrArg (Option.bind (step p b)) (funext ih)

theorem ok (p : Port) (w : Paths) : good p w ↔ allows p w := by
  induction w generalizing p with
  | nil => cases p <;> simp [good,run,finish,allows]
  | cons x xs ih =>
    have next : ∀ a b, step a x = some b → (good a (x::xs) ↔ allows b xs) := by
      intro a b e
      rw [← ih]
      simp [good,run,e]
    cases p with
    | absent => simp [good,run,step,allows]
    | exact l =>
      by_cases h : l = x
      · subst l; rw [next _ .absent (by simp [step])]; simp [allows]
      · simp [good,run,step,allows,h,Ne.symm h]
    | free l =>
      cases l <;> cases x <;>
        first | (rw [next _ (.free false) rfl]; simp [allows])
              | (rw [next _ (.free true) rfl]; simp [allows])
              | simp [good,run,step,allows]

theorem exactMode (m : Mode) (w : Paths) :
    good (policy m) w ↔ Fits m (Yuta.Origin.measure w) := by
  rw [ok,reflect,fit,projects]
theorem exactFrame (f : Ctx) (w : Nat → Paths) :
    (∀ i b, f[i]? = some b → good (policy b.mode) (w i)) ↔
    Yuta.Typing.Budget f (fun i => Yuta.Origin.measure (w i)) := by
  simp only [exactMode,Yuta.Typing.Budget]

theorem traceTerm (D' : Fams) (S : Scope) (t A : Expr) :
    (∃ u, TermOK D' S t A u) ↔
    Yuta.Typing.Types D'.sig S.ctx (S.at_ t) (S.at_ A) ∧
    ∃ w : Nat → Paths, Yuta.Rebuilt.Route D' S true t (fun i => shape (w i)) ∧
      ∀ i b, S.frame[i]? = some b → good (policy b.mode) (w i) := by
  rw [← Yuta.Rebuilt.term]
  constructor
  · rintro ⟨ty,v,route,bud⟩
    exact ⟨ty,fun i => rep (v i),by simpa only [onto] using route,
      fun i b e => by rw [ok,reflect,onto]; exact bud i b e⟩
  · rintro ⟨ty,w,route,all⟩
    exact ⟨ty,_,route,fun i b e => (reflect _ _).mp ((ok _ _).mp (all i b e))⟩

def visible (w : Paths) := w.filter id
def total : Paths → Fin 3
  | [] => 0
  | [_] => 1
  | _::_::_ => 2
def rebuild (v : Paths) (n : Fin 3) : Shape :=
  if n = 0 then .empty
  else if n = 1 then if v.isEmpty then .hidden else .visible
  else if v.isEmpty then .hiddenMany else .other

theorem enough (w : Paths) : rebuild (visible w) (total w) = shape w := by
  match w with
  | [] => rfl
  | [b] => cases b <;> rfl
  | a::b::xs =>
    have aux (l : Paths) : (visible l).isEmpty = true ↔ true ∉ l := by
      simp [visible,List.filter_eq_nil_iff]
    simp only [rebuild,total,shape,aux]
    cases a <;> cases b <;> by_cases e : true ∈ xs <;> simp [e]

def hidden (n : Fin 3) : Paths := List.replicate n.val false
theorem lower {Z : Type} (extra : Paths → Z) (ans : Port → Paths → Z → Prop)
    (h : ∀ p w, ans p (visible w) (extra w) ↔ good p w) :
    Function.Injective (fun n : Fin 3 => extra (hidden n)) := by
  have blind : ∀ n, visible (hidden n) = [] := by decide
  intro i j same
  change extra (hidden i) = extra (hidden j) at same
  have agree (p : Port) : allows p (hidden i) ↔ allows p (hidden j) := by
    rw [← ok,← ok,← h,← h,blind,blind,same]
  have a : ∀ n, allows .absent (hidden n) ↔ n = 0 := by unfold allows; decide
  have b : ∀ n, allows (.exact false) (hidden n) ↔ n = 1 := by unfold allows; decide
  have e := agree .absent
  have f := agree (.exact false)
  rw [a,a] at e
  rw [b,b] at f
  omega

theorem permissionFromTrace (m : Mode) (w : Paths) :
    Fits m (Yuta.Origin.measure w) ↔ permits (policy m) (rebuild (visible w) (total w)) := by
  rw [enough,fit,projects]

theorem composition (m : Mode) (x y : Paths) :
    good (policy m) (Yuta.Origin.plug x y) ↔
    Fits m (Yuta.Origin.measure x * Yuta.Origin.measure y) := by rw [exactMode,plugD]

theorem linear (w : Paths) :
    good (policy (.pass .linear)) w ↔ w = [true] := ok _ _

theorem sameVisible :
    visible [true] = visible [false,true] ∧
    good (policy (.pass .linear)) [true] ∧
    ¬good (policy (.pass .linear)) [false,true] := by
  rw [linear,linear]; decide
#print axioms identical
#print axioms impossible
#print axioms noAdmission
#print axioms seq
#print axioms exactMode
#print axioms exactFrame
#print axioms traceTerm
#print axioms lower
#print axioms permissionFromTrace
#print axioms composition
#print axioms sameVisible
end Yuta.Origin.History
