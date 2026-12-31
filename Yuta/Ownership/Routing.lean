import Yuta.Kernel.UseSplit
import Yuta.Kernel.PlacementPreservation
import Yuta.Ownership.Ownership
import Yuta.Ownership.Storage

namespace LinearMemory
open YutaUsage Yuta.Term Yuta.Metatheory Yuta.Admission
abbrev shared : Grant := .reuse
def modes : List Grant := [.index,.copied,.erased,.ghostReuse,lin,shared,.mixed]
def demands : List D := [0, pair 1 0 (by decide), 1, pair .many 0 (by decide),
  pair .many 1 (by decide), shared.weight]

theorem allModes (m : Grant) : m ∈ modes := by
  rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem allDemands (d : D) : d ∈ demands := by
  have h := six d
  rw [← pairEta d]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h <;> rcases h with ⟨a,b⟩ <;>
    simp only [a,b] <;> simp [demands,shared,Grant.weight,Grant.reuse]
  · left; apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  · right; right; left; apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

example : (demands.map fun d => modes.map fun m => decide (Fits m d)) =
    [[true,true,false,true,false,true,false],
     [false,false,true,true,false,true,false],
     [false,false,false,false,true,true,true],
     [false,false,false,true,false,true,false],
     [false,false,false,false,false,true,true],
     [false,false,false,false,false,true,false]] := by decide

theorem runtimeOnce {m : Grant} {d : D} (ok : Fits m d) (one : m.runtime = .once) :
    d.get 1 = .once := by
  have h := (Usage.fits_iff.mp ok 1)
  rw [Grant.runtime_eq,one] at h
  exact h.2 (by decide)

theorem single {d : D} (ok : Fits lin d) : d.get 1 = .once := by
  exact runtimeOnce ok rfl

theorem acceptedRoute {d s t ty u v i b} (ok : TermOK d s t ty (plus u v))
    (slot : s.frame[i]? = some b) (once : b.mode.runtime = .once) :
    ((u i).get 1 = .once ∧ (v i).get 1 = .none) ∨
    ((u i).get 1 = .none ∧ (v i).get 1 = .once) := by
  have h := ok.budget i b slot
  exact routeOnce (runtimeOnce h once)

theorem cross {m : Grant} {u : Uses} {i} (one : (times m.weight u i).get 1 = .once) :
    m.runtime = .once ∧ (u i).get 1 = .once := by
  change m.weight.get 1 * (u i).get 1 = .once at one
  rw [Grant.runtime_eq] at one
  revert one
  cases m.runtime <;> cases (u i).get 1 <;> decide

theorem branch {ps : Bills} {i ms u} (one : (spent ps i).get 1 = .once)
    (arm : (ms,u) ∈ ps) :
    (rank ((u i).get 1) = 1 ∧ descentCost ms 1 = 0) ∨
    (rank ((u i).get 1) = 0 ∧ descentCost ms 1 = 1) := by
  have h := (spentBill ps).pays arm i 1
  change FitsArm (descentCost ms 1) ((u i).get 1) ((spent ps i).get 1) at h
  rw [one] at h
  have eq := h (by decide)
  change rank ((u i).get 1) + descentCost ms 1 * 1 = 1 at eq
  omega

theorem noCapture {g u i b} (cap : Capture g u) (slot : g[i]? = some b)
    (linear : b.mode = lin) : (u i).get 1 = 0 := by
  have h := (Yuta.Metatheory.Usage.absorb_iff ..).mp (cap i b slot)
  rw [linear] at h
  have z := h.resolve_left (by decide)
  exact Decidable.byContradiction fun used =>
    Q.nonzero ((u i).ordered 0 1 (by decide)) used z

-- A variable used once in a body passed to a reusable argument is charged many.
example : (times shared.weight (delta 0) 0).get 1 = .many := by decide
example : (plus (times (Grant.erased).weight (delta 0)) (delta 0) 0).get 1 = .once ∧
    (plus (times (Grant.erased).weight (delta 0)) (delta 0) 0).get 0 = .many := by decide
example : keep lin = .index ∧ keep shared = shared := by decide

#print axioms acceptedRoute
#print axioms branch
#print axioms noCapture
end LinearMemory

namespace LinearMemory
open YutaUsage Research.Ownership
open Yuta.Term (lin)
-- The operation comes from the consumer. The mode by itself never determines it.
inductive EndUse where
  | forward | replace (v : Nat) | discard
inductive Op where
  | move | store (v : Nat) | release | readOnly (use : EndUse)

def canConsume (d : D) (exclusive : Bool) := exclusive && d.get 1 == .once

def emit (d : D) (exclusive : Bool) (use : EndUse) : Op :=
  if canConsume d exclusive then
    match use with
    | .forward => .move
    | .replace v => .store v
    | .discard => .release
  else .readOnly use

-- readOnly leaves this cell alone. Any new result is allocated separately.
def applyOp (h : Heap) (a : Rights) (p : Addr) : Op → Heap × Rights
  | .move | .readOnly _ => (h,a)
  | .store v => (write h p v,a)
  | .release => (free h p,put a p none)

theorem emittedTrace {h : Heap} {a : Rights} {p : Addr} {exclusive : Bool}
    (origin : exclusive = true → ∃ g, a p = some g) (d : D) (e : EndUse) :
    let out := applyOp h a p (emit d exclusive e)
    Trace h a out.1 out.2 := by
  unfold emit canConsume
  split
  · rename_i test
    obtain ⟨g,hg⟩ := origin (Bool.and_eq_true_iff.mp test).1
    cases e with
    | forward => exact .done
    | replace v => exact .more (.store hg) .done
    | discard => exact .more (.dispose hg) .done
  · exact .done

theorem frameSafe {h : Heap} {a f : Rights} {p : Addr} {exclusive : Bool}
    (valid : Valid h a f) (origin : exclusive = true → ∃ g, a p = some g)
    (d : D) (e : EndUse) :
    let out := applyOp h a p (emit d exclusive e)
    Valid out.1 out.2 f ∧ ∀ i k, f i = some k → out.1 i = h i := by
  have s := traceValid (emittedTrace origin d e) valid
  exact ⟨s.1,s.2.1⟩

theorem ownedReplace {h : Heap} {a f : Rights} {p g d} (budget : Fits lin d)
    (valid : Valid h a f) (owns : a p = some g) (live : List Addr)
    (covered : ∀ i ∈ live, ∃ k, f i = some k) (v : Nat) :
    emit d true (.replace v) = .store v ∧
    Storage.reuse (fun i => (h i).value) live p (some v) =
      Storage.fresh (fun i => (h i).value) live (some v) := by
  refine ⟨by simp [emit,canConsume,single budget],(Storage.criterion ..).mpr (.inl ?_)⟩
  intro mem
  obtain ⟨k,hk⟩ := covered p mem
  exact noDouble valid owns hk

-- The identical input summary permits both safe and unsafe layouts.
theorem ambiguity :
    ∃ d : D, Fits shared d ∧ d.get 1 = .once ∧
      Storage.reuse (fun _ => false) [] 0 true = Storage.fresh (fun _ => false) [] true ∧
      Storage.reuse (fun _ => false) [0] 0 true ≠ Storage.fresh (fun _ => false) [0] true := by
  exact ⟨pair .many 1 (by decide), by decide, rfl, by decide, by decide⟩
-- Inversion of the real kernel lambda rule, including the erased body budget.
theorem lambdaBudget {D S k a body u} {b : Grant}
    (ok : Yuta.Admission.Admit D S true (.lam k b a body) u) :
    ∃ v, Yuta.Admission.Admit D (S.bind ⟨b,S.at_ a⟩) true body v ∧
      Yuta.Metatheory.tail v = u ∧ Fits b (v 0) := by
  cases ok with
  | useLam _ _ sub fits => exact ⟨_,sub,rfl,(fits rfl).1⟩

theorem lambdaStore {D S k a body u} {b : Grant} (once : b.runtime = .once) {h : Heap} {localRights frame : Rights} {p g}
    (ok : Yuta.Admission.Admit D S true (.lam k b a body) u)
    (valid : Valid h localRights frame) (owns : localRights p = some g) (w : Nat) :
    ∃ v, Yuta.Admission.Admit D (S.bind ⟨b,S.at_ a⟩) true body v ∧
      Yuta.Metatheory.tail v = u ∧ emit (v 0) true (.replace w) = .store w ∧
      Valid (write h p w) localRights frame ∧
      ∀ i j, frame i = some j → write h p w i = h i := by
  obtain ⟨v,sub,tail,fits⟩ := lambdaBudget ok
  have e : emit (v 0) true (.replace w) = .store w := by
    simp [emit,canConsume,runtimeOnce fits once]
  refine ⟨v,sub,tail,e,?_⟩
  have s := frameSafe (exclusive := true) (p := p) valid (fun _ => ⟨g,owns⟩) (v 0) (.replace w)
  rw [e] at s
  exact s

#print axioms lambdaStore
#print axioms frameSafe
#print axioms ownedReplace
end LinearMemory
