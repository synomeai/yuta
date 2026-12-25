import YutaRun.Eliminate
import Tests.Direct

namespace Tests.Eliminate
open YutaCore YutaUsage YutaRun YutaRun.Direct YutaRun.Direct.Elim Tests.Direct
open Binary (lin)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def predTask : Task natD [] := .constant .inspect (.univ 0) (ns.ty (.univ 0))
def copyTask : Task natD [] := {predTask with kind := .fold}
def predSrc : Source predTask := fun j => match j with
  | ⟨0,_⟩ => numeral 0
  | ⟨1,_⟩ => (.var 0 : Term 4)
def copySrc : Source copyTask := fun j => match j with
  | ⟨0,_⟩ => numeral 0
  | ⟨1,_⟩ => ns.up.up.make s (.univ 0) [.var 0]

def execute (t : Task d ds) (src : Source t) (v : E Value) (fuel := 64) : E Value := do
  let tab ← prepare 64 t src
  run tab fuel (← v)

example : execute predTask predSrc (runNat 3) 1 = .ok (number 2) := rfl
example : execute copyTask copySrc (runNat 3) = .ok (number 3) := rfl
#guard !(execute copyTask copySrc (runNat 3) 1).isOk
#guard !(execute predTask predSrc (.ok (node natD z [x]))).isOk
#guard !(execute predTask predSrc (.ok (.closure true (.slot 0) [.absent]))).isOk

-- A live use of the child instead of its recursive result has the same type.
def rawChild : Source copyTask := fun j => match j with
  | ⟨0,_⟩ => numeral 0
  | ⟨1,_⟩ => (.var 1 : Term 5)
#guard !(prepare 64 copyTask rawChild).isOk

-- Shared state type List Nat in the tail of both declaration scopes.
def state : Term 9 := .app (.var 5) (.var 8)
def action : Term 9 := .pi .once lin state (wk state)
def lists : Task listD [listD,natD] := .constant .fold (.var 8 : Term 9) action
def trees : Task treeD [listD,natD] := .constant .fold (.var 8 : Term 9) action
def prepend (op a x acc : Term n) : Term n := .app (.app (.app op a) x) acc

def listSrc : Source lists := fun j => match j with
  | ⟨0,_⟩ => .lam .once lin state (.var 0)
  | ⟨1,_⟩ => .lam .once lin (wk (wk (wk state)))
      (.app (.var 1) (prepend (.var 8) (.var 12) (.var 3) (.var 0)))

def treeSrc (left right : Fin 14) : Source trees := fun j => match j with
  | ⟨0,_⟩ => .lam .once lin (wk state)
      (prepend (.var 6) (.var 10) (.var 1) (.var 0))
  | ⟨1,_⟩ => .lam .once lin (wk (wk (wk (wk state))))
      (.app (.var right) (.app (.var left) (.var 0)))

def cons (v w : Value) := node listD consTag [v,w]
def empty := node listD nilTag []
def start := cons (number 0) empty
def a := number 1
def b := number 2
def tree := node treeD fork [node treeD leaf [a],node treeD leaf [b]]
def applyState (t : Task d ds) (src : Source t) (v : Value) : E Value := do
  let f ← execute t src (.ok v)
  eval 64 [f,start] (.app (.slot 0) (.slot 1))

example : applyState lists listSrc empty = .ok start := rfl
example : applyState lists listSrc (cons a (cons b empty)) = .ok (cons b (cons a start)) := rfl
example : applyState trees (treeSrc 3 1) tree = .ok (cons b (cons a start)) := rfl
example : applyState trees (treeSrc 1 3) tree = .ok (cons a (cons b start)) := rfl
example : cons a (cons b start) ≠ cons b (cons a start) := by
  intro h
  have eq := (injective h).2
  have same := (List.cons.inj eq).1
  have e := (injective same).2
  have bad := (injective (List.cons.inj e).1).1
  contradiction
#guard !(prepare 64 trees (treeSrc 3 3)).isOk
#guard !(prepare 64 trees (treeSrc 1 1)).isOk


def copyTab : Table copyTask :=
  match h : prepare 64 copyTask copySrc with
  | .ok tab => tab
  | .error _ => by contradiction

theorem copies : LocalLaw copyTab (fun _ => False) Eq := by
  intro j xs g h arr
  have len : xs.length = (row natD j).length := by
    generalize e : node natD j xs = v at h
    cases h with
    | make i ys size _ _ =>
      obtain ⟨rfl,rfl⟩ := injective e
      exact size
  refine ⟨_,?_,rfl⟩
  match j with
  | ⟨0,_⟩ =>
    change xs.length = 0 at len
    have := List.eq_nil_of_length_eq_zero len
    subst xs
    cases arr
    exact Meaning.of_eval (k := 8) rfl
  | ⟨1,_⟩ =>
    change xs.length = 1 at len
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    have lv : Meaning.live v = true := by
      apply Built.liveValue (P := fun _ => False) (d := natD)
      exact h.child ⟨s,[v],rfl,by change (Field.child,v) ∈ [(Field.child,v)]; simp⟩
    change Arrange Kind.fold Eq [(Field.child,v)] (frame [natD]) g at arr
    cases arr with
    | pass e _ => simp at e
    | child _ eq rest =>
      cases eq
      cases rest
      exact construct (d := natD) (j := s) (vs := [v]) (cs := [.slot 0]) (f := .slot 3)
        (.slot rfl rfl) (.cons (.slot rfl lv) lv .nil) rfl

theorem everyNat {x} (h : Built natD (fun _ => False) x) :
    Eventually (fun n => run copyTab n x) x := by
  obtain ⟨y,rfl,e⟩ := realizes copies h
  exact e

-- Dropping the state in the base case is ill-formed, even if the
-- particular invocation would never select that branch.
def lose : Source lists := fun j => match j with
  | ⟨0,_⟩ => .lam .once lin state (.app (.var 4) (.var 9))
  | ⟨1,h⟩ => listSrc ⟨1,h⟩
#guard !(prepare 64 lists lose).isOk

-- The two copies have equal values but distinct positions.
example : applyState trees (treeSrc 3 1) (node treeD fork
    [node treeD leaf [a],node treeD leaf [a]]) = .ok (cons a (cons a start)) := rfl

-- Capture of consumed, erased evidence in a reusable closure.
def ghost := Mode.pass .erased
def ctx := Ctx.bind (.bind .nil .index (.univ 0)) ghost (.var 0)
def pairTy : Term 3 := .sigma ghost lin (.var 2) (.var 3)
def captureTest (k : Calls) :=
  YutaCheck.check 32 ctx (.lam k lin (.var 1) (.pack pairTy (.var 1) (.var 0)))
    (.pi k lin (.var 1) pairTy)
example : captureTest .many = .error (.rejected .capture) := rfl
example : captureTest .once = .ok (.lam lin (.pack ghost lin (.var 1) (.var 0))) := rfl

end Tests.Eliminate
