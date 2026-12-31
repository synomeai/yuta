import research.ResourceOrigin.Six
import research.Closure.Separation

namespace Yuta.Origin.Real
open Yuta.Term Yuta.Metatheory Yuta.Admission YutaUsage Closure.Separation

def ty (b c : Grant) := Expr.sigma b c (.univ 1) (.univ 1)
def useTwice (b c : Grant) := Expr.pack (ty b c) (.var 0) (.var 0)
def amount (b c : Grant) := plus (times b.weight (delta 0)) (times c.weight (delta 0))

theorem pairOK (b c : Grant) (hb : b ≠ .copied) (hc : c ≠ .copied) :
    TermOK d s (useTwice b c) (ty b c) (amount b c) := by
  have give (v : Grant) (h : v ≠ .copied) : Gives d.sig s.ctx v (s.at_ (.var 0)) :=
    fun e => (h e).elim
  refine ⟨?_,?_,inputBudget _⟩
  · simp only [Scope.at_,useTwice,ty,place]
    refine .pack (a := .univ 1) (e := .univ 1) (b := b) (c := c)
      (.sigma (l := 2) (r := 2) .univ .univ) (.refl _) (.cons ?_ (.cons ?_ .nil))
    all_goals simpa [s,scope,Scope.add,Scope.bind,input,up,Yuta.Term.subst,mapVars] using inputType
  · refine .usePack (b := b) (c := c) (s := ty b c) (l := .univ 1) (r := .univ 1) ?_
      (.useSigma (fun _ => ⟨_,.refl,by simp [Scope.at_,place,copies]⟩)
        (fun _ => ⟨_,.refl,by simp [Scope.at_,place,copies]⟩) .useUniv .useUniv)
      (.useVar (by decide)) (.useVar (by decide)) (give b hb) (give c hc)
    exact .refl _

theorem allSix (v : D) : ∃ t a u, TermOK d s t a u ∧ u 0 = v := by
  have witness (b c : Grant) (hb : b ≠ .copied) (hc : c ≠ .copied) :
      ∃ t a u, TermOK d s t a u ∧ u 0 =
        pair ((amount b c 0).get 0) ((amount b c 0).get 1) ((amount b c 0).ordered 0 1 (by decide)) :=
    ⟨_,_,_,pairOK b c hb hc,(pairEta _).symm⟩
  rw [← pairEta v]
  rcases casesD v with rfl|rfl|rfl|rfl|rfl|rfl
  · exact witness .index .index (by decide) (by decide)
  · exact witness .index .erased (by decide) (by decide)
  · exact witness .index .linear (by decide) (by decide)
  · exact witness .erased .erased (by decide) (by decide)
  · exact witness .linear .erased (by decide) (by decide)
  · exact witness .linear .linear (by decide) (by decide)

/-- A bare placed term and its type lose even the accept/reject answer. -/
theorem noDecision :
    ¬ ∃ decideAt : Expr → Expr → Prop, ∀ b,
      decideAt (s.at_ (drop b)) (s.at_ (.univ 1)) ↔ ∃ u, TermOK d s (drop b) (.univ 1) u := by
  rintro ⟨f,h⟩
  simp only [placedDrop,← Closure.acceptance] at h
  exact difference.2.2.1 ((h (.linear)).mp ((h .index).mpr difference.1))

end Yuta.Origin.Real

open Yuta.Term Yuta.Metatheory Yuta.Admission YutaUsage Yuta.Origin Yuta.Closure.Separation
open Surface.Machine (Generates)

/-! Logical events and the limits of observations after erasure. A path
counts a potential use. Its bit records whether that use survives. -/
namespace Yuta.Origin.History
open Yuta.Closure (acceptance)
theorem impossible {A Z : Type} (op : Surface.Machine.Emission.Ops A)
    (live : List Bool) (trace : A → Z) :
    ¬ ∃ read : Z → Uses, ∀ m c u,
      Generates op d.sig s live (drop m) c →
      TermOK d s (drop m) (.univ 1) u → read (trace c) = u := by
  rintro ⟨read,law⟩
  refine noBill ⟨fun _ _ => read (trace (op.beta op.empty op.empty)), ?_⟩
  rintro m ⟨u,ok⟩
  simpa only [law _ _ _ (identical op live m) (acceptance.mp ok)] using ok

theorem noAdmission {A Z : Type} (op : Surface.Machine.Emission.Ops A)
    (live : List Bool) (trace : A → Z) :
    ¬ ∃ test : Z → Prop, ∀ m c,
      Generates op d.sig s live (drop m) c →
      (test (trace c) ↔ ∃ u, TermOK d s (drop m) (.univ 1) u) := by
  rintro ⟨test,law⟩
  exact Real.noDecision ⟨fun _ _ => test (trace (op.beta op.empty op.empty)),
    fun m => law _ _ (identical op live m)⟩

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

def accepted (m : Grant) (w : Paths) := good (policy m) w ∧ (m = .mixed → oneLive w)

theorem exactMode (m : Grant) (w : Paths) :
    accepted m w ↔ Fits m (Yuta.Origin.measure w) := by
  rw [accepted,ok,reflect,fit,projects,live_iff]

/-- Every grant is a client. No context or extra runtime sensor is needed. -/
theorem observational (x y : Paths) :
    (∀ b, accepted b x ↔ accepted b y) ↔ Yuta.Origin.measure x = Yuta.Origin.measure y := by
  simp only [exactMode,preciseAll]

theorem exactFrame (f : Ctx) (w : Nat → Paths) :
    (∀ i b, f[i]? = some b → accepted b.mode (w i)) ↔
    Yuta.Typing.Budget f (fun i => Yuta.Origin.measure (w i)) := by
  simp only [exactMode,Yuta.Typing.Budget]

theorem traceTerm (D' : Fams) (S : Scope) (t A : Expr) :
    (∃ u, TermOK D' S t A u) ↔
    Yuta.Typing.Types D'.sig S.ctx (S.at_ t) (S.at_ A) ∧
    ∃ w : Nat → Paths, Admit D' S true t (fun i => Yuta.Origin.measure (w i)) ∧
      ∀ i b, S.frame[i]? = some b → accepted b.mode (w i) := by
  simp only [exactFrame]
  constructor
  · rintro ⟨u,ty,h,b⟩
    refine ⟨ty,sample ∘ u,?_⟩
    simpa only [Function.comp_apply,sampled] using And.intro h b
  · rintro ⟨ty,w,h,b⟩
    exact ⟨_,ty,h,b⟩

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

theorem permissionFromTrace (m : Grant) (w : Paths) :
    Fits m (Yuta.Origin.measure w) ↔ permits (policy m) (rebuild (visible w) (total w)) ∧
      (m = .mixed → (visible w).length = 1) := by
  rw [enough,fit,projects,← live_iff]
  simp [visible,oneLive,List.count_eq_countP,List.countP_eq_length_filter]
  exact fun _ => Iff.rfl

theorem composition (m : Grant) (x y : Paths) :
    accepted m (Yuta.Origin.plug x y) ↔
    Fits m (Yuta.Origin.measure x * Yuta.Origin.measure y) := by rw [exactMode,plugD]

theorem linear (w : Paths) :
    good (policy (.linear)) w ↔ w = [true] := ok _ _

theorem sameVisible :
    visible [true] = visible [false,true] ∧
    good (policy (.linear)) [true] ∧
    ¬good (policy (.linear)) [false,true] := by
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
