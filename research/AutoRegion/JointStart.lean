import ContextChain
import Yuta.Surface.Direct

/-! Start a sequence of checked, visible substitutions with no external
heap, grants or arguments. Each step transfers the heap and the captured slots directly. -/
namespace AutoRegion.Joint.Closure.IssuedRun.Start
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine
open DirectHeap (Input outsideCost)
open IssuedMemory (Mem Permits)
open Research.Ownership (Rights noneHeld)

variable {D : Fams} {S P : Scope} {t z : Expr} {u v : Uses}

-- The next expression sees the definition itself, including in types.
-- Its head demand charges the binder. Older slots keep all future uses.
inductive Sequence (D : Fams) : Scope → Uses → Expr → Type where
  | last {S : Scope} {t : Expr} (q : Piece D S t) : Sequence D S q.cost.den (S.at_ t)
  | more {S : Scope} {t : Expr} {v : Uses} {z : Expr} (q : Piece D S t) (b : YutaUsage.Mode)
      (tail : Sequence D (S.put b (S.at_ t)) v z) (ok : YutaUsage.Fits b (v 0)) :
      Sequence D S (plus q.cost.den (fun i => v (i+1))) z
def prepend? (q : Piece D S t) (b : YutaUsage.Mode)
    (tail : Sequence D (S.put b (S.at_ t)) v z) :
    Option (Sequence D S (plus q.cost.den (fun i => v (i+1))) z) :=
  if h : YutaUsage.Fits b (v 0) then
    some (.more q b tail h)
  else none

theorem Sequence.outside (c : Sequence D S u z) (i : Nat) (h : S.names.length ≤ i) : u i = 0 := by
  induction c generalizing i with
  | last q => exact outsideCost q.admit i h
  | more q b tail ok ih =>
    dsimp only [plus]
    rw [outsideCost q.admit i h,ih (i+1) (Nat.succ_le_succ h)]
    rfl

theorem initial (c : Sequence D {} u z) :
    Input D {} {} u [] [] #[] Research.Ownership.empty noneHeld noneHeld := by
  have no : ∀ i, ¬ used u i := by
    intro i e
    apply e
    rw [c.outside i (Nat.zero_le _)]
    rfl
  exact .empty no

variable {m : Mem} {a f : Rights}

abbrev live (S : Scope) := S.names.map (·.live)

abbrev Runner := List Ptr → Heap → Action Result

def compile (P : Scope) : {S : Scope} → {u : Uses} → {z : Expr} → Sequence D S u z → Runner
  | S, _, _, .last q => (linkOutput P S.names.length q.cost.den q.output (live S)).runAt
  | S, _, _, @Sequence.more _ _ t _ _ q b tail _ =>
    bindContext (fun _ => S.names.length) ⟨b,q.ty⟩ t (EntryCode.cache (live S) q.cost q.emit)
      (fun next => compile next tail) P

-- Record every ownership handoff in Prop, never in the generated heap.
open Research.Ownership (Join Valid)
inductive History : Store → Mem → Rights → Rights → Store → Prop where
  | done {h : Store} {m : Mem} {a f : Rights} :
      Valid m a f → Backed h m → Closed h → History h m a f h
  | step {h s out : Store} {m m' : Mem} {a f total owned rest frame : Rights} :
      Transition h m a s m' total → Join owned rest total → Join rest f frame →
      Valid m' owned frame → History s m' owned frame out → History h m a f out

theorem History.final {h out : Store} (hist : History h m a f out) :
    Closed out ∧ ∃ m' owned frame, Backed out m' ∧ Valid m' owned frame := by
  induction hist with
  | done valid back closed => exact ⟨closed,_,_,_,back,valid⟩
  | step _ _ _ _ _ ih => exact ih

/-- Prefixes act on any remaining history, without storing its intermediate states. -/
def Prior (h : Store) (m : Mem) (a f : Rights) : Invariant :=
  fun s m' own frame => ∀ out, History s m' own frame out → History h m a f out

theorem priorStep {h : Store} : Stable (Prior h m a f) :=
  fun before tr j r valid out hist => before out (.step tr j r valid hist)

theorem finishChain {h : Store} {l : Loader} {n : Nat}
    (ready : Yuta.Typing.Ready D.sig) (c : Sequence D S u z)
    (chain : Chain D (Prior h m a f) S u n l) :
    ∃ r out x, Gives (l (fun P => compile P c)) (r,out.map pack) ∧
      Holds D true x z ∧ Rep out x r ∧ History h m a f out := by
  induction c generalizing l n with
  | last q =>
    obtain ⟨P,_,g,ps,s,_,_,_,run,prior,seed⟩ := chain
    rw [← plusZero q.cost.den] at seed
    obtain ⟨x,r,out,_,_,_,_,_,hx,hit,rep,tr,j,k,fin⟩ :=
      advance seed (linkOutput_ok _ _ _ q.output _) ready q.typed q.admit (q.output.emits _)
        (mode := .pass .linear) (d := 1) (by decide)
    rw [Yuta.Metatheory.idRun] at hx
    exact ⟨r,out,x,run _ _ hit,hx,rep,prior out (.step tr j k fin.fit.valid
      (.done fin.fit.valid fin.back tr.closed))⟩
  | @more S t v z q b tail ok ih =>
    exact ih (.put (b := ⟨b,q.ty⟩) (width := fun _ => S.names.length)
      (c := EntryCode.cache (live S) q.cost q.emit) chain ready priorStep (fun _ _ => rfl)
      q.typed q.admit (q.output.emits _) (outputSource q.output) q.output.relays_eq ok)

theorem compile_ok (ready : Yuta.Typing.Ready D.sig) (c : Sequence D S u z)
    {g ps s} (seed : Input D S P u g ps s m a f) :
    ∃ r out x, Gives (compile P c ps (s.map pack)) (r,out.map pack) ∧
      Holds D true x z ∧ Rep out x r ∧ History s m a f out := by
  exact finishChain (l := fun k => k P ps (s.map pack)) ready c
    (n := P.names.length) ⟨P,rfl,g,ps,s,m,a,f,(fun _ _ hit => hit),(fun _ hist => hist),seed⟩

theorem preservation (ready : Yuta.Typing.Ready D.sig) (c : Sequence D {} u z) :
    ∃ r out x, Gives (compile {} c [] #[]) (r,out.map pack) ∧ Holds D true x z ∧
      Rep out x r ∧ History #[] Research.Ownership.empty noneHeld noneHeld out := by
  simpa only [Array.map_empty] using compile_ok ready c (initial c)

def run (ready : Yuta.Typing.Ready D.sig) (c : Sequence D {} u z) : Result :=
  (compile {} c [] #[]).get (by
    obtain ⟨_,_,_,⟨h,_⟩,_⟩ := preservation ready c
    exact h)

#print axioms preservation

-- Check definitions left-to-right, accumulate remaining demand right-to-left.
def meaning (body : Expr) (S : Scope) : List (YutaUsage.Mode × Expr) → Expr
  | [] => S.at_ body
  | (b,t)::ts => meaning body (S.put b (S.at_ t)) ts

abbrev Checked (D : Fams) (S : Scope) (z : Expr) := Σ u, Sequence D S u z

theorem Sequence.typed (c : Sequence D S u z) : ∃ A, Yuta.Typing.Types D.sig S.ctx z A := by
  induction c with
  | last q => exact ⟨_,q.typed⟩
  | more _ _ _ _ ih => exact ih

def check (ready : Yuta.Typing.Ready D.sig) (body : Expr) :
    {S : Scope} → Known D S → (xs : List (YutaUsage.Mode × Expr)) → E (Checked D S (meaning body S xs))
  | _, k, [] => do
    let q ← piece ready k body
    return ⟨_,.last q⟩
  | S, k, (b,t)::ts => do
    let q ← piece ready k t
    unless b.live do throw "expected a runtime binding"
    let .isTrue _ := asksR ready k.formed ⟨b,q.ty⟩ q.formed | throw "noncopyable type"
    if b == .pass .reuse then
      let .isTrue _ := reusableR S.frame q.cost | throw "exclusive dependency"
    let ⟨_,tail⟩ ← check ready body (k.put (m := b) q.typed q.formed) ts
    let some c := prepend? q b tail | throw "combined demand violates binder mode"
    return ⟨_,c⟩

/-- Core expressions in a declared family signature. There are no incoming
module values. Bindings here are eager, runtime-only substitutions. -/
def build (d : Surface.Kernel) (bindings : List (YutaUsage.Mode × Expr)) (body : Expr) :=
  check d.log.tabled.table.2.ready body .empty bindings

theorem built (d : Surface.Kernel) (xs : List (YutaUsage.Mode × Expr)) (body : Expr)
    (c : Checked d.fams {} (meaning body {} xs)) :
    (∃ A, Yuta.Typing.Types d.fams.sig [] (meaning body {} xs) A) ∧
    ∃ r out x, Gives (compile {} c.2 [] #[]) (r,out.map pack) ∧
      Holds d.fams true x (meaning body {} xs) ∧ Rep out x r ∧
      History #[] Research.Ownership.empty noneHeld noneHeld out :=
  ⟨c.2.typed,preservation d.log.tabled.table.2.ready c.2⟩

-- Attempting to charge two separately admitted uses to one exclusive root.
theorem duplicated : ¬ YutaUsage.Fits (.pass .linear) (1 + 1) := by decide

theorem alias {h : Store} {p : Nat} {m : Mem} {a f : Rights}
    (l : P.names[0]? = some (.pass .linear)) (hu : used u 0) (hv : used u 1) :
    ¬ Layout P [some p,some p] u h m a f := by
  intro fit
  have e := fit.privateRoot 0 (ref p) l hu rfl 1 (ref p) hv rfl rfl
  contradiction

#print axioms built

section Examples
private def bit := Expr.fam "B" []
private def one := Expr.intro "B" 1 []
private def many := YutaUsage.Mode.pass .reuse
private def test (xs : List (YutaUsage.Mode × Expr)) (body : Expr) : E Nat := do
  let some d := (default : Surface.Kernel).push
    (.data "B" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none) | throw "signature"
  let ⟨_,c⟩ ← build d (xs.map fun (b,t) => (b,d.entry t)) (d.entry body)
  let (some r,out) := run d.log.tabled.table.2.ready c | throw "absent"
  let some (.node _ i []) := out[r]? | throw "wrong result"
  return i

private def rejects (e : E Nat) (expected : String) : Bool :=
  match e with
  | .error msg => msg == expected
  | .ok _ => false

#guard (test [] one).toOption == some 1
#guard (test [(lin,one)] (.var 0)).toOption == some 1
-- An earlier linear variable survives across an unrelated computation.
#guard (test [(lin,one),(many,.intro "B" 0 [])] (.var 1)).toOption == some 1
-- Consumed exactly once at an intermediate stage.
#guard (test [(lin,one),(lin,.var 0)] (.var 0)).toOption == some 1
#guard (test [(many,one),(many,.var 0)] (.var 1)).toOption == some 1
-- A closure captures the earlier binding and crosses a call boundary.
#guard (test [(many,one),(many,.lam .many many bit (.var 1))]
  (.app (.lam .once many bit (.app (.var 1) (.var 0))) (.intro "B" 0 []))).toOption == some 1

#guard rejects (test [(lin,one),(many,.var 0)] (.var 1)) "exclusive dependency"
#guard rejects (test [(lin,one),(lin,.var 0)]
  (.pack (.sigma lin lin bit bit) (.var 0) (.var 1))) "combined demand violates binder mode"
#guard rejects (test [(lin,one)] one) "combined demand violates binder mode"
#guard rejects (test [] (.var 0)) "the kernel refuses it"
end Examples
end AutoRegion.Joint.Closure.IssuedRun.Start
