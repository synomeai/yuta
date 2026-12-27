import Yuta.Surface.Waiting
import Yuta.Surface.Meaning

namespace Right.Waiting3
open Surface Surface.Reread UK2
open Surface.Meaning (evalAt applyAt)

/-- The former guard around each of the two lookups in term. -/
theorem localRule {α : Type} (vars : List (String × α)) (x : String) (ts : List Syn) :
    local_ vars x ts = (if ts.isEmpty then vars.lookup x else none) := rfl

#print axioms localRule

namespace Example

def nm (x : String) : Syn := .name {} x []
def N : Expr := .fam "N" []
def A : Expr := .pi .many reuse N N
def z : Expr := .intro "N" 0 []
def constZ : Expr := .lam .many reuse N z
def ps : List Surface.Param := [.mk {} none "x" none]
def branch (r : String) : Syn := .cases {} (nm "x") ""
  [(.ctor {} "Z" [],nm r),(.ctor {} "S" [],nm r)]
def source (p : Pos) : Syn :=
  .tuple {} (.mk {} none "" (some (.lam {} ps (branch "Z")))) (.lam p ps (branch "S"))
def mods : List Module := [{pos := {}, name := "M", role := .library, items := [
  .data {pos := {},name := "N",info := true,ctors := some [⟨{},"Z",[],none,none⟩,⟨{},"S",[],none,none⟩]}]}]
def world : World := {
  env := { families := [("N",true,⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩)] }
  insts := [⟨.mk "M.N" [],"M","N",[],true,[("Z",0),("S",1)],false⟩] }
def v : View := {w := world,all := mods,mods := ["M"]}
def c : Case := {env := world.env}
def pairTy : Expr := .sigma reuse reuse A A
def bothZ : Expr := .pack pairTy constZ constZ
def observe (p : Pos) := evalAt mods 12 "M" [] (.bind {} none
  (.tuple {} (.wild {}) (.var {} "f")) none (source p) (.call {} (nm "f") [nm "Z"]))
def accepts (p : Pos) := (enter {} "test" v (source p) [] pairTy bothZ [] v c).isOk

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def newArg (s : Case) : Case :=
  {s with next := s.next+1, env := {s.env with globals :=
    ⟨freshName s.next,⟨reuse,N⟩,.external⟩ :: s.env.globals}}
def f : Reread.Waiting := ⟨waitName 0,v,(newArg c).toFrame,{},ps,branch "Z",A⟩
def first : Case := {newArg c with waiting := [f], env := {(newArg c).env with globals :=
  ⟨f.name,⟨reuse,A⟩,.external⟩ :: (newArg c).env.globals}}
def second := newArg first

theorem registered :
    lambda deep {} ps (branch "Z") A v c = .ok ((.global f.name,A),first) := by cbv
theorem differentBody :
    sameWaiting {} ps (branch "S") A f v second = .ok (false,second) := by cbv

theorem differentParams :
    sameWaiting {} [.mk {} none "y" none] (branch "Z") A f v second =
      .ok (false,second) := by cbv

def atZ (b : Syn) := applyAt mods 8 (.fn "M" [] (ps.map nameOf) b) [.con "Z" []]

/-- Even agreement of the two closures at a single argument fails. -/
theorem different : atZ f.body = some (.con "Z" []) ∧ atZ (branch "S") = some (.con "S" []) := by
  constructor <;> cbv

def keys : Option (String × String) :=
  match Reread.check deep (source {}) pairTy v c with
  | .ok (.pack _ (.global k) (.global j),_) => some (k,j)
  | _ => none

theorem separateKeys : keys = some (waitName 0,waitName 1) := by cbv

theorem observed : observe {} = some (.con "S" []) := by cbv
theorem kernelZ : compute (.split bothZ N (.app (.var 0) z)) = .ok z := by cbv
theorem rejected : accepts {} = false := by cbv
theorem separated : accepts {col := 1} = false := by cbv

#print axioms registered
#print axioms differentBody
#print axioms differentParams
#print axioms different
#print axioms separateKeys
#print axioms observed
#print axioms kernelZ
#print axioms rejected
#print axioms separated
/-- The old equalQuietRun also has a counterexample independent of
    source positions. Its right hand side does not depend on the fuel. -/
def asked : Case := {first with facts := [(.app (.global "h") (.global f.name), z)]}
def pair (x : Expr) : Expr := .pack (.sigma reuse reuse N N) z x
def left := pair z
def right := pair (.intro "N" 1 [])

theorem quietCounterexample :
    UK3.mentions (asked.waiting.map (·.name)).contains
      (openedAt (asked.facts.filter (·.1 matches .global _)) 64 right) = false ∧
    equal 1 left right v asked ≠ equal 2 left right v asked := by
  have one : (equal 1 left right v asked).isOk = false := by cbv
  have two : (equal 2 left right v asked).isOk = true := by cbv
  exact ⟨by cbv,fun e => Bool.false_ne_true (one.symm.trans ((congrArg Except.isOk e).trans two))⟩

#print axioms quietCounterexample

/-- Fits constrains facts but does not constrain the meaning of a waiting
    function. In this valuation f returns S although its saved body returns Z. -/
def s : Expr := .intro "N" 1 []
def callH (a : Expr) : Expr := .app (.global "h") a
def askPair : Case := {first with facts := [(callH (.global f.name),pair s)]}
def kernel : Expr := .split (callH constZ) N (.var 0)
def assignment : SigMap := {glob := fun k => if k == "h" then .lam .many reuse A (pair (.app (.var 0) z)) else .lam .many reuse N s}

theorem quietMeaningFails :
    Fits assignment v askPair ∧
    UK3.mentions (askPair.waiting.map (·.name)).contains
      (openedAt (askPair.facts.filter (·.1 matches .global _)) 64 s) = false ∧
    (∃ d, equal 12 kernel s v askPair = .ok (true,d)) ∧ ¬ Agree assignment kernel s := by
  refine ⟨⟨⟨?_,fun _ _ _ h => (by cases h)⟩,fun _ _ h => (by cases h),?_⟩,by cbv,?_,?_⟩
  · refine ⟨?_,fun _ _ h => (by cases h),fun _ => ⟨Nat.le_refl _,fun _ _ h => (by simp [assignment] at h)⟩,
      fun _ => rfl,fun _ _ _ => rfl⟩
    intro k σ
    simp only [assignment]
    split <;> simp [A,N,z,s,pair,UK3.up]
  · intro fact i
    cases List.mem_singleton.mp i
    apply Agree.of
    apply UK3.Star.join
    apply UK3.Compute.star (n := 100)
    simp [callH,pair,z,N,s,assignment,SigMap.act,A,f,waitName]
    cbv
  · have h : (equal 12 kernel s v askPair).toOption.map Prod.fst = some true := by cbv
    cases q : equal 12 kernel s v askPair with
    | error => rw [q] at h; cases h
    | ok r =>
      obtain ⟨b,d⟩ := r
      rw [q] at h
      cases h
      exact ⟨d,rfl⟩
  · have e : Agree assignment kernel z := by
      apply Agree.of
      apply UK3.Star.join
      apply UK3.Compute.star (n := 100)
      simp [kernel,callH,constZ,pair,z,N,s,assignment,SigMap.act,A]
      cbv
    intro a
    have bad := e.symm.trans a
    simp [Agree,assignment,z,s,SigMap.act,OneContext.Many.erase] at bad
    cases bad.ofIntro.2.1

#print axioms quietMeaningFails
end Example
end Right.Waiting3
