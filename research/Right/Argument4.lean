import research.Right.Kept3
import Yuta.Surface.Values
import Yuta.Surface.Reads

/-! A well-scoped waiting function and an application whose result is
    a member, although its argument does not belong to the domain. -/
namespace Right.Argument4
open Surface Surface.Reread UK2 OneContext.Moves
open Right.Kept3
open Right.Waiting3.Example (N ps nm z)

def bodyE := Syn.cases {} (nm "x") "" []
def initial := before.more void
def afterFn := initial.register view {} ps bodyE outerType
def names := WithName live initial
def f := Expr.lam .many reuse void z

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem registered :
    Reread.lambda 64 {} ps bodyE outerType view before =
      .ok ((.global (waitName 0),outerType),afterFn) := by cbv

theorem scopedFn : Made names view afterFn :=
  ((made.back (laterMore before void) rfl).register (p := {}) (ps := ps) (b := bodyE)
    (a := outerType) ⟨trivial,trivial⟩).2

theorem noArg (u : Expr) (sh : Shut u) (j : El s.fams u void) : False := by
  obtain ⟨i,r,ys,tag,_⟩ := j.data declared rfl (f := empty) rfl rfl sh (by simp)
  simp [empty] at tag

theorem hasValue : ∃ η, Ext live θ η ∧ Good names η s view afterFn ∧ η.glob (waitName 0) = f := by
  have k : UK3.In live 0 outerType := ⟨trivial,trivial⟩
  have te : Ty s.fams void := Ty.fam declared rfl (f := empty) rfl trivial
  have ty : Ty s.fams outerType := .pi te fun _ _ _ => by simpa [N,subst,mapVars] using zv.ty
  have j : El s.fams f outerType := El.lam ty fun u sh i => (noArg u sh i).elim
  have j' : El s.fams f (θ.act outerType) := by simpa [outerType,void,N,SigMap.act,θ] using j
  have sh : Shut f := fun σ => by simp [f,void,z]
  have m := made.back (laterMore before void) rfl
  obtain ⟨η,e,g,h,_⟩ := (good.back made (laterMore before void) rfl).register
    (p := {}) (ps := ps) (b := bodyE) m k sh j'
  exact ⟨η,e,g,h⟩

theorem resultTyped {η} (e : Ext live θ η) (h : η.glob (waitName 0) = f) :
    Is s (Now s (· = η) names view afterFn) names callZ N := by
  refine ⟨⟨.inr rfl,trivial⟩,trivial,?_⟩
  intro ξ p
  obtain ⟨eq,_⟩ := p
  subst ξ
  have ev : Ev (.app f z) z := by
    unfold f
    refine Ev.beta.trans ?_
    simp [z,UK2.subst,mapVars]
    exact .refl _
  simpa [callZ,N,z,SigMap.act,e.fam,θ,h] using zv.even ev.symm

theorem argumentNotTyped {η} (e : Ext live θ η) (g : Good names η s view afterFn) :
    ¬ Is s (Now s (· = η) names view afterFn) names z void := by
  intro j
  have u := j.mean η ⟨rfl,g⟩
  have eq : η.act void = void := by simp [void,SigMap.act,e.fam,θ]
  rw [eq] at u
  exact noArg _ (g.shut j.live) u

theorem stopped : goesOn 64 callZ view afterFn = .error (.never afterFn.waiting) := by cbv

theorem callsNeedDomain : ¬ CallsTyped s 64 := by
  intro typed
  obtain ⟨η,e,g,h⟩ := hasValue
  exact (typed scopedFn (resultTyped e h) (by cbv)).never _ stopped η g rfl

theorem patNever :
    bindPat 66 (.ctor {} "Z" []) callZ N view afterFn = .error (.never afterFn.waiting) := by cbv

theorem patNeedsDomain : ∃ η, Good names η s view afterFn ∧
    Is s (Now s (· = η) names view afterFn) names callZ N ∧
    ∀ A B, ¬ Says s (· = η) names view afterFn (bindPat 66 (.ctor {} "Z" []) callZ N) A B := by
  obtain ⟨η,e,g,h⟩ := hasValue
  exact ⟨η,g,resultTyped e h,fun _ _ p => p.never _ patNever η g rfl⟩

theorem notReads : ¬ Unrestricted s 66 := by
  obtain ⟨η,g,j,h⟩ := patNeedsDomain
  exact fun read => h _ _ (read.bindPat _ _ _ scopedFn j)

def localView := { view with vars := ("y",callZ,N) :: view.vars }
def inspectY := Syn.cases {} (nm "y") "" [(.ctor {} "Z" [],nm "Z")]
def delayed := afterFn.more N
def badResult := delayed.register localView {} ps inspectY impossibleType

theorem readImpossible :
    Reread.lambda 80 {} ps inspectY impossibleType localView afterFn =
      .ok ((.global (waitName 1),impossibleType),badResult) := by cbv

theorem checkedNever : check 80 inspectY void localView afterFn =
    .error (.never afterFn.waiting) := by cbv

theorem invalidView : ∃ η, Made names localView afterFn ∧ Good names η s localView afterFn ∧
    η.act impossibleType = impossibleType ∧ Ty s.fams (η.act impossibleType) := by
  obtain ⟨η,e,g,h⟩ := hasValue
  have j := resultTyped e h
  have l := j.mean η ⟨rfl,g⟩
  have eq : η.act impossibleType = impossibleType := by simp [impossibleType,N,void,SigMap.act,e.fam,θ]
  refine ⟨η,scopedFn.view rfl rfl ?_,g.view rfl rfl ?_,eq,?_⟩
  · intro x i; cases i with
    | head => exact ⟨j.live,j.type⟩
    | tail _ i => exact scopedFn.vars x i
  · intro x i; cases i with
    | head => exact l
    | tail _ i => exact g.vars x i
  · rw [eq]
    have te : Ty s.fams void := Ty.fam declared rfl (f := empty) rfl trivial
    exact .pi zv.ty fun _ _ _ => by simpa [void,subst,mapVars] using te

theorem noLambdaValue : ∃ η, Made names localView afterFn ∧ Good names η s localView afterFn ∧
    IsTy s (Now s (· = η) names localView afterFn) names impossibleType ∧
    ¬ AsIs s (· = η) names localView afterFn impossibleType
      (Reread.lambda 80 {} ps inspectY impossibleType) := by
  obtain ⟨η,m,g,eq,ty⟩ := invalidView
  have k : UK3.In names 0 impossibleType := ⟨trivial,trivial⟩
  refine ⟨η,m,g,⟨k,fun _ h => h.1.symm ▸ ty⟩,fun run => ?_⟩
  obtain ⟨M,_,_,kr,ok⟩ := run.ok _ _ readImpossible
  obtain ⟨ξ,ext,gd,j⟩ := ok η g rfl
  rw [ext.act k,eq] at j
  exact noClosed ⟨_,gd.shut kr.1,j⟩

theorem notReads80 : ¬ Unrestricted s 80 := by
  obtain ⟨η,m,_,ty,no⟩ := noLambdaValue
  exact fun h => no (h.lambda _ _ _ _ m ty)

def nextBody := Syn.bind {} none (.wild {}) none
  (.call {} (nm "h") [.lam {} ps inspectY])
  (.cases {} (nm "n") "" [(.ctor {} "Z" [],nm "Z"),(.ctor {} "S" [],nm "Z")])
def nextTest := sameBody {} "test" nextBody N z

theorem nextRequest : nextTest localView afterFn =
    .error (.open_ (.global (freshName 0)) N badResult.waiting) := by cbv

/-- An invariant on the table alone cannot constrain an argument supplied
    by the caller's local variables. -/
theorem nextNotInterpreted : ∃ η, Good names η s localView afterFn ∧
    ∀ T, T afterFn.waiting → ¬ InterpretsOpen s nextTest localView names η T := by
  obtain ⟨η,m,g,eq,_⟩ := invalidView
  refine ⟨η,g,fun T start h => ?_⟩
  obtain ⟨K,ξ,_,_,ext,md,gd,_⟩ :=
    h names η afterFn _ _ _ start (fun _ i => i) (.refl _ _) m g nextRequest
  let u := (badResult.waiting.head (by decide))
  have i : u ∈ (afterFn.keep badResult.waiting).waiting := .head _
  have j := (waitingIs (P := (· = ξ)) (s := s) md i)
  have v := j.mean ξ ⟨rfl,gd⟩
  change El _ _ (ξ.act impossibleType) at v
  rw [ext.act (show UK3.In names 0 impossibleType from ⟨trivial,trivial⟩),eq] at v
  exact noClosed ⟨_,gd.shut j.live,v⟩

def closedFn := Syn.lam {} ps bodyE

theorem readFn :
    check deep closedFn outerType view before = .ok (.global (waitName 0),afterFn) := by cbv

theorem checkedFn :
    everywhere 256 (sameBody {} "test" closedFn outerType f) view before =
      .ok ((),before) := by cbv

theorem notResting : ¬ Rests s view closedFn outerType := by
  intro r
  have no := r.done _ _ _ rfl readFn
  cases no

/-- The signature also meets both explicit premises of reads. -/
theorem readsStatementFalse :
    ¬ (∀ {σ : _root_.Param.Sig}, _root_.Param.Declared σ → σ.holes = [] → ∀ n, Unrestricted σ n) :=
  fun h => notReads (h declared rfl 66)

#print axioms noArg
#print axioms argumentNotTyped
#print axioms nextRequest
#print axioms nextNotInterpreted
#print axioms readsStatementFalse
#print axioms noLambdaValue
#print axioms notReads80
#print axioms notReads
#print axioms readImpossible
#print axioms checkedNever
#print axioms invalidView
#print axioms readFn
#print axioms checkedFn
#print axioms notResting
#print axioms patNever
#print axioms patNeedsDomain
#print axioms registered
#print axioms scopedFn
#print axioms hasValue
#print axioms resultTyped
#print axioms stopped
#print axioms callsNeedDomain
end Right.Argument4
