import research.ReducibilityTests
import research.EnvironmentAudit
import research.AdmissionTests

namespace Yuta.Decision.Total.Trials
open Yuta.Term Yuta.Metatheory
open Yuta.Decision.Total.Tests (deep)

def deepEntry (n : Nat) : Entry :=
  ⟨"deep",.index (.univ 1),.definition (deep n)⟩

theorem deepBuilt (n : Nat) : Built (Incremental.push {} (deepEntry n)) := by
  apply (extendGlobal_iff _ _).mpr
  refine ⟨builtEmpty,by simp [Delta.Fresh],?_,⟨2,.univ⟩,?_,?_,deep n,rfl,
    deepTyped n [],Yuta.Metatheory.zero,deepAllows n [] true,fun i => Fin.elim0 i⟩
  · simp [fixedAt,deepEntry,Binder.index,mapVars]
  · simp [Yuta.Typing.MayShare,deepEntry,Binder.index,YutaUsage.Grant.index]
  · exact ⟨Yuta.Metatheory.zero,by change Allow _ _ _ (.univ 1) _; rw [Allow]; rfl⟩

theorem anyAuditLimit (n : Nat) :
    audit (Incremental.push {} (deepEntry n)) = true ∧
    ∀ p, Yuta.Term.infer {} n true [] (deep n) ≠ .ok p :=
  ⟨(audit_iff _).mpr (deepBuilt n),depthBound n [] true⟩

theorem oldAuditGap :
    ∃ d, audit d = true ∧ d.audit true ≠ .ok () := by
  refine ⟨Incremental.push {} (deepEntry limit),(anyAuditLimit limit).1,fun h => ?_⟩
  obtain ⟨out,z⟩ := Delta.familyPrefix h
  change forIn [deepEntry limit] ({} : Env) Delta.extendOne = .ok out at z
  rw [List.forIn_cons,bindOK] at z
  obtain ⟨_,check,_⟩ := z
  simp only [Delta.extendOne,deepEntry,Bool.not_true,Bool.false_eq_true,ite_false,bindOK] at check
  obtain ⟨_,a,_⟩ := check
  unfold Env.extend at a
  simp only [List.any_nil,Bool.false_eq_true,ite_false,bindOK] at a
  obtain ⟨_,_,_,_,_,_,p,eq,_⟩ := a
  exact depthBound limit [] true p eq

#print axioms oldAuditGap
end Yuta.Decision.Total.Trials

namespace Yuta.Decision.Total.AuditTrials
open Yuta.Term Expr
open Yuta.Metatheory.NormalizationTests (N zero succ Vec one rebuild)
open YutaUsage (Grant)

def natF : Family := ⟨[],[⟨[],[]⟩,⟨[.child lin []],[]⟩]⟩
def vecF : Family := ⟨[N],[⟨[],[zero]⟩,
  ⟨[.stored (.index N),.stored ⟨lin,N⟩,.child lin [.var 1]],[succ (.var 2)]⟩]⟩
def reuse : Grant := .reuse
def val (k : String) (m : Grant) (x : Expr) : Entry := ⟨k,⟨m,N⟩,.definition x⟩
def field (x : Field) : Family := ⟨[],[⟨[x],[]⟩]⟩

def compare (label : String) (d : Env) (want : Bool) : E Unit := do
  let old := d.audit true
  let new := Yuta.Decision.Total.audit d
  match classify old with
  | .unknown msg => throw s!"timeout {label}: {msg}"
  | _ => unless new == want && old.isOk == want do
      throw s!"{label}: expected {want}, new {new}, legacy {repr old}"

def casesOf : E Unit := do
  let n := pushFamily {} "N" true natF
  let v := pushFamily n "Vec" true vecF
  let d := Incremental.push v (val "a" reuse (succ zero))
  let e := Incremental.push d (val "b" reuse (.global "a"))
  let privateN := pushFamily {} "N" false natF
  let dTy := fam "D" []
  let tests : List (String × Env × Bool) := [
    ("empty",{},true),("nat",n,true),("indexed vector",v,true),
    ("unresolved index",pushFamily {} "Vec" true vecF,false),
    ("duplicate family",pushFamily n "N" false natF,false),
    ("forged registry",{privateN with data := ["N"]},false),
    ("missing data",{n with data := []},false),
    ("duplicate data",{n with data := ["N","N"]},false),
    ("wrong order",{v with data := ["N","Vec"]},false),
    ("negative self",pushFamily {} "D" true (field (.stored ⟨lin,pi .once reuse dTy dTy⟩)),false),
    ("direct self",pushFamily {} "D" true (field (.child reuse [])),true),
    ("opaque self reuse",pushFamily {} "D" false (field (.child reuse [])),false),
    ("stored self",pushFamily {} "D" false (field (.stored ⟨lin,dTy⟩)),false),
    ("nested self",pushFamily {} "D" false (field (.stored ⟨lin,sigma lin lin dTy dTy⟩)),false),
    ("invalid index",pushFamily n "D" false ⟨[N],[⟨[],[N]⟩]⟩,false),
    ("free result",pushFamily n "D" true ⟨[N],[⟨[],[.var 0]⟩]⟩,false),
    ("bad child index",pushFamily n "D" false ⟨[N],[⟨[.child lin [N]],[zero]⟩]⟩,false),
    ("stored after child",pushFamily n "D" false ⟨[],[⟨[.child lin [],.stored ⟨lin,N⟩],[]⟩]⟩,true),
    ("dependent result",pushFamily n "D" true ⟨[N],[⟨[.stored (.index N),.child lin [.var 0]],[.var 1]⟩]⟩,true),
    ("opaque storage",pushFamily privateN "D" true (field (.stored ⟨lin,N⟩)),false),
    ("opaque index",pushFamily privateN "D" true (field (.stored (.index N))),true),
    ("opaque reuse",Incremental.push privateN (val "x" reuse zero),false),
    ("external",Incremental.push n ⟨"x",⟨lin,N⟩,.external⟩,false),
    ("module input",Incremental.push n ⟨"x",⟨lin,N⟩,.moduleInput⟩,false),
    ("two definitions",e,true),
    ("duplicate global",Incremental.push d (val "a" reuse zero),false),
    ("self",Incremental.push n (val "a" reuse (.global "a")),false),
    ("cycle",Incremental.push (Incremental.push n (val "a" reuse (.global "b"))) (val "b" reuse (.global "a")),false),
    ("forward",{e with globals := e.globals.reverse},false),
    ("wrong body",Incremental.push n (val "x" lin N),false),
    ("open type",Incremental.push n ⟨"x",.index (.var 0),.definition zero⟩,false),
    ("linear capture",Incremental.push (Incremental.push n (val "a" lin zero)) (val "b" lin (.global "a")),false),
    ("hidden duplicate",Incremental.push n ⟨"x",⟨lin,pi .once lin N (sigma lin lin N N)⟩,
      .definition (lam .once lin N (pack (sigma lin lin N N) (.var 0) (.var 0)))⟩,false),
    ("raw omega",Incremental.push n (val "x" lin Yuta.Metatheory.Discarded.omega),false),
    ("universe",Incremental.push {} (Trials.deepEntry 0),true),
    ("deep",Incremental.push {} (Trials.deepEntry 540),true)]
  for (label,a,want) in tests do compare label a want
  unless tests.length == 36 do throw "count"
  let some p := addFamily Yuta.Decision.Total.empty "N" true natF | throw "N"
  let some p := addFamily p "Vec" true vecF | throw "Vec"
  let some p := addGlobal p (val "a" reuse (succ zero)) | throw "a"
  let some p := addGlobal p (val "b" reuse (.global "a")) | throw "b"
  unless (addFamily p "Late" false ⟨[],[]⟩).isNone do throw "late family"
  unless (addGlobal p (val "a" reuse zero)).isNone do throw "shadow"
  let reqs : List (Request × Expr × Bool) := [
    (⟨[],N⟩,.global "b",true), (⟨[],N⟩,.global "c",false),
    (⟨[],Vec (succ zero)⟩,rebuild one,true), (⟨[],Vec zero⟩,rebuild one,false),
    (⟨[⟨lin,N⟩],N⟩,.var 0,true),(⟨[⟨lin,N⟩],N⟩,zero,false)]
  for (q,t,want) in reqs do
    unless checkIn p q t == want && Yuta.Decision.Total.accepts e q t == want &&
        (q.check e t).isOk == want do throw s!"request {repr t}"
  let modes : List Grant := [.index,lin,.erased,reuse,.ghostReuse]
  let mut count := 0
  for flag in [true,false] do
    let base := pushFamily {} "N" flag natF
    for a in modes do
      for b in modes do
        for x in [zero,.global "a",succ (.global "a"),.global "b"] do
          let test := Incremental.push (Incremental.push base (val "a" a zero)) (val "b" b x)
          let old := test.audit true
          match classify old with
          | .unknown _ => throw "unexpected timeout"
          | _ =>
            unless old.isOk == Yuta.Decision.Total.audit test do throw s!"{flag} {repr a} {repr b} {repr x}"
            count := count+1
  unless count == 200 do throw "matrix"

#eval show IO Unit from do
  IO.ofExcept casesOf
  IO.println "M1-N5: 36 audits, 200 capture comparisons, 6 requests and incremental controls passed"
end Yuta.Decision.Total.AuditTrials

namespace Yuta.Decision.Total.AuditTrials
open Yuta.Term Expr Yuta.Metatheory.ReducibleTests

def largeElimination : E Unit := do
  let d ← world
  let forged ← forced
  compare "forged negative recursive field" forged false
  if Yuta.Decision.Total.accepts forged ⟨[],Em⟩ paradox then throw "paradox"
  let test := fun a => pushFamily d "K" true (field (.stored ⟨lin,a⟩))
  compare "transparent arm" (test (pick 0 U R tt)) true
  compare "opaque arm" (test (pick 0 U R ff)) false
  compare "self under a discarded arm" (test (pick 0 U (fam "K" []) tt)) false
  compare "large stored field" (test (pick 1 (.univ 0) (.univ 0) tt)) false
  for l in [0,1,2,3,8,16] do
    let a := if l == 0 then U else Expr.univ (l-1)
    let t := pick l a a tt
    let q : Request := ⟨[],.univ l⟩
    unless (q.check d t).isOk && Yuta.Decision.Total.accepts d q t do throw s!"large elimination {l}"
    let bad : Request := ⟨[],.univ (l+1)⟩
    unless !(bad.check d t).isOk && !Yuta.Decision.Total.accepts d bad t do throw s!"wrong universe {l}"

#eval show IO Unit from do
  IO.ofExcept largeElimination
  IO.println "M1-N5/UK-H24: 5 audits, forged loop and 12 universe checks passed"
end Yuta.Decision.Total.AuditTrials

namespace Yuta.Decision.Total.Trials
open Yuta.Term Yuta.Metatheory

-- Typing and spending alone miss a sharing obligation inside a Pi.
def hidden : Entry := ⟨"hidden",.index (.univ 1),.definition Tests.opaqueReuse⟩

theorem validityGap : ValidEnv (Incremental.push {} hidden) ∧ ¬ Built (Incremental.push {} hidden) := by
  constructor
  · refine ⟨scope_iff.mp ?_,trivial,.empty,.define .empty (by simp [Delta.Fresh]) rfl
      Tests.reuseJudgment.1 Tests.reuseJudgment.2.1 ?_ ⟨Yuta.Metatheory.zero,.pi,?_⟩⟩
    · simp [Env.scoped,Incremental.push,hidden,Binder.index,fixedAt,mapVars]
    · simp [SharingEvidence,hidden,Binder.index,YutaUsage.Grant.index]
    · simp [CapturesOnlyReusable]
  · intro h
    obtain ⟨_,_,_,_,_,_,t,e,_,u,a,_⟩ := (extendGlobal_iff _ _).mp h
    cases e
    unfold Tests.opaqueReuse at a
    rw [Allow] at a
    obtain ⟨_,_,_,_,x,_⟩ := a
    rw [Allow] at x
    exact opaqueDenied x.1

#print axioms validityGap
end Yuta.Decision.Total.Trials

namespace Yuta.Decision.Total.Trials
open Yuta.Term Yuta.Metatheory

theorem admitsAloneInsufficient :
    ∃ d q t, Admits d q t ∧ accepts d q t = false := by
  let d := Incremental.push {} hidden
  refine ⟨d,⟨[],.univ 1⟩,.univ 0,⟨validityGap.1,Yuta.Metatheory.zero,⟨.nil,⟨_,.univ⟩,.univ,trivial,
    ⟨Yuta.Metatheory.zero,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [Allow]; rfl
  · rw [Allow]; rfl
  · change InBudget [Binder.index (.univ 1)] Yuta.Metatheory.zero
    unfold InBudget
    decide
  · apply Bool.eq_false_iff.mpr
    intro h
    exact validityGap.2 ((accepts_iff _ _ _).mp h).1

#print axioms admitsAloneInsufficient
end Yuta.Decision.Total.Trials

namespace Yuta.Decision.Total
theorem cannotDropAudit :
    ¬ (∀ e q t, Admits e q t → accepts e q t = true) := by
  obtain ⟨e,g,x,h,b⟩ := Trials.admitsAloneInsufficient
  intro k; have ok := k e g x h; rw [b] at ok; contradiction

#print axioms cannotDropAudit
end Yuta.Decision.Total
