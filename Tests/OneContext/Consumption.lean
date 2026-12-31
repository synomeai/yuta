import Yuta.Kernel.DataRenaming
import Tests.Witnesses

/-! The same usage may describe returning a value, consuming it, or reading
a reusable slot once. Exercise the actual open-term checker in all cases. -/
namespace Tests.Consumption
open Yuta.Term Yuta.Admission ContextExchange Witnesses Surface.Machine

private abbrev lin : YutaUsage.Grant := .linear
private def bit := tag "B" 0
private def flip (x : Expr) : Expr :=
  .elim "B" [[],[]] (.lam .many .index B B) [tag "B" 1,bit] x

-- Reverse both operands, including when the left operand was already normal.
@[instance_reducible] private def reversed : Yuta.Typing.Conversion where
  test _ _ x y := decidable_of_iff _ ((Yuta.Decision.Total.exactJoin y x).trans
    ⟨fun h => h.symm, fun h => h.symm⟩)

#guard Id.run do
  let some ⟨_,log⟩ := table | return false
  let ok := (founds log).2.ready
  let some c := checked ok [⟨lin,B,none⟩] | return false
  let .yes g := Yuta.Admission.walk ok c.known (.var 0) | return false
  let t := flip (.var 0)
  let r := WalkWith.projectDemand (cv := reversed) false ok c.known t g.formed true
  let bad := WalkWith.projectDemand (cv := reversed) true ok c.known t
    (a := .univ 1) ⟨_,.univ⟩ true
  return r.run.isSome && bad.run.isNone

private def check (xs : List Item) (t a : Expr) (pick : Option Nat) (left : List YutaUsage.Q) (inferred : Expr := a) :
    Option Bool := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let c ← checked ok xs
  let r ← Direct.checked ok c.known t a
  let code := r.output.code (xs.map (·.mode.live))
  let op := match code with
    | .call (.slot i) _ | .split (.slot i) _ | .elim _ _ (.slot i) => some i
    | _ => none
  return r.consume == pick && (pick.isNone || op == pick) &&
    ((List.range xs.length).map fun i => (r.remaining i).get 1) == left &&
    (r.cost.den 0).get 1 == .once && r.ty == inferred

-- The result of substituting an argument may itself be a redex. Its parent
-- can demand a sort without normalizing at the application boundary.
#guard Id.run do
  let some ⟨_,log⟩ := table | return false
  let ok := (founds log).2.ready
  let F := Expr.pi .once .index (.univ 1) (.univ 1)
  let f := Expr.pi .once .index F (.app (.var 0) (.univ 0))
  let x := Expr.lam .once .index (.univ 1) (.var 0)
  let some c := checked ok [⟨lin,f,none⟩] | return false
  let .yes g := Yuta.Admission.walk ok c.known (.app (.var 0) x) | return false
  let .yes l _ := Yuta.Typing.asSort ok c.known.formed g.ans | return false
  return l == 0 && g.ty == .app x (.univ 0)

private def flipType := Expr.app (.lam .many .index B B) (.var 0)

#guard check [⟨lin,B,none⟩] (.var 0) B none [.once] == some true
#guard (Surface.parse "mixed" "Spec M { data B { L; H; } fn mixed(reuseOnce x: B): B { x } }").isOk
#guard Surface.modeName .mixed == "reuseOnce"

-- A mixed slot must be transferred once. Erased observations may repeat.
#guard check [⟨.mixed,B,none⟩] (.var 0) B none [.once] == some true
#guard (check [⟨.mixed,B,none⟩] bit B none []).isNone
#guard (check [⟨.mixed,B,none⟩] (.pack (.sigma lin lin B B) (.var 0) (.var 0))
  (.sigma lin lin B B) none []).isNone
#guard Id.run do
  let some ⟨_,log⟩ := table | return false
  let ok := (founds log).2.ready
  let some c := checked ok [⟨.mixed,B,none⟩] | return false
  let build := fun k => (Direct.checked ok c.known (.lam k .index B (.var 1)) (.pi k .index B B)).isSome
  let inner := Expr.sigma .erased .linear B B
  let outer := Expr.sigma .linear .linear (.pi .many .index B inner) B
  let f := Expr.lam .many .index B (.pack inner (.var 1) bit)
  return build .once && !build .many &&
    (Direct.checked ok c.known (.pack outer f (.var 0)) outer).isSome

#guard check [⟨lin,B,none⟩] (flip (.var 0)) B (some 0) [.none] flipType == some true
#guard check [⟨many,B,none⟩] (flip (.var 0)) B none [.once] flipType == some true

private def pair := Expr.sigma many many B B
-- The executable projection tests exactly the premises, even with holes.
example {d : Yuta.Typing.Sig} (ok : Yuta.Typing.Ready d) {g : Ctx} (w : Yuta.Typing.Formed d g) (t : Expr) :
    (@decide _ (Yuta.Typing.inferType ok w t).origin) = true ↔ Yuta.Typing.Has d g t := by
  letI := (Yuta.Typing.inferType ok w t).origin
  exact decide_eq_true_iff.trans Yuta.Typing.has_iff_origin.symm

-- A declared hole is a valid type-level subject. Unresolved global
-- names cannot silently acquire an ownership bill in a placed scope.
theorem holeBoundary {D : Fams} (ok : Yuta.Typing.Ready D.sig) {k c}
    (h : D.sig.hole? k = some c) :
    @decide _ (Yuta.Typing.inferType ok .nil (.global k)).origin = true ∧
    ¬ Fine D {} (.global k) := by
  refine ⟨?_, fun ⟨_,_,_,u⟩ => nomatch u⟩
  exact @decide_eq_true _ (Yuta.Typing.inferType ok .nil (.global k)).origin
    ⟨_,.global h⟩

-- A declaration needs no body. The very same written name is
-- unavailable after placement, where only local positions are charged.
open Yuta.Typing Yuta.Metatheory in
theorem namedBoundary (D : Fams) (S : Scope) (slot : Slot) (rest : List Slot) :
    Allow {sig := D.sig, slots := slot :: rest} S.ctx true (.global slot.name) (delta S.ctx.length) ∧
    ¬ ∃ u, Admit D S true (.global slot.name) u := by
  refine ⟨.useGlobal ⟨(slot,0),?_,rfl⟩,fun ⟨_,h⟩ => nomatch h⟩
  simp [Yuta.Decision.Total.found,List.zipIdx]

-- The last syntax rule is decided independently of the written bill.
-- Its argument and both dependent fields are still compulsory.
private def hasOrigin (t : Expr) : Option Bool := do
  let ⟨_,log⟩ ← table
  let ans := Yuta.Typing.inferType (founds log).2.ready .nil t
  return @decide _ ans.origin

#guard hasOrigin (.lam .once lin B bit) == some true
#guard hasOrigin (.app (.lam .once .index (.univ 1) (.univ 0)) (.global "missing")) == some false
#guard hasOrigin (.pack pair bit bit) == some true
#guard hasOrigin (.pack pair bit B) == some false
#guard hasOrigin (.split (.pack pair bit bit) B (.var 0)) == some true
#guard hasOrigin (flip bit) == some true
#guard hasOrigin (tag "B" 2) == some false

#guard check [⟨lin,pair,none⟩] (.split (.var 0) B (.var 0)) B (some 0) [.none] == some true
#guard check [⟨lin,B,none⟩,⟨lin,.pi .once lin B B,none⟩] (.app (.var 1) (.var 0)) B
    (some 1) [.once,.none] == some true

-- A failed budget or annotation cannot issue a usable result.
#guard (check [⟨lin,B,none⟩] bit B none []).isNone
#guard (check [⟨lin,B,none⟩] (.var 0) pair none []).isNone
#guard (check [⟨lin,B,none⟩] (.pack (.sigma lin lin B B) (.var 0) (.var 0))
  (.sigma lin lin B B) none []).isNone

-- One derivation, two boundaries. The constant may leave a linear
-- obligation to a sibling. It cannot discharge the entire context.
#guard Id.run do
  let some ⟨_,log⟩ := table | return false
  let ok := (founds log).2.ready
  let some c := checked ok [⟨lin,B,none⟩] | return false
  let w := WalkWith.walkBoth ok c.known bit
  let part := w.resolve true (fun _ => True) (fun _ => .isTrue trivial) "use" id
  let whole := w.resolve true (Yuta.Typing.Budget (Yuta.Admission.scope [⟨lin,B,none⟩]).frame)
    (fun s => budgetR (Yuta.Admission.scope [⟨lin,B,none⟩]).frame s.den) "budget" id
  return part.isOk && !whole.isOk

private theorem unusedLinear (D : Fams) (k : YutaUsage.Calls) (l : Nat) :
    ¬ ∃ u, Admit D {} true (.lam k lin (.univ l) (.univ 0)) u := by
  rintro ⟨_,h⟩
  cases h with
  | useLam _ _ body fits =>
    cases body
    exact (by decide : ¬ YutaUsage.Fits lin 0) (fits rfl).1

-- The two remaining premises are independent even in the empty scope.
-- Conversion cannot repair a missing linear use.
theorem typedWithoutUsage (D : Fams) :
    Yuta.Typing.Has D.sig [] (.lam .once lin (.univ 0) (.univ 0)) ∧
    ¬ ∃ u, Admit D {} true (.lam .once lin (.univ 0) (.univ 0)) u :=
  ⟨⟨_,.lam .univ .univ⟩,unusedLinear D _ _⟩

-- No relation, even one with arbitrary additional evidence hidden in J,
-- can recover both unrestricted judgments by forgetting the other index.
theorem noExactProjections (D : Fams) :
    ¬ ∃ J : Expr → Expr → Uses → Prop,
      (∀ t A, Yuta.Typing.Types D.sig [] (({} : Scope).at_ t) A ↔ ∃ u, J t A u) ∧
      (∀ t u, Admit D {} true t u ↔ ∃ A, J t A u) := by
  rintro ⟨J,types,usage⟩
  obtain ⟨⟨A,ty⟩,bad⟩ := typedWithoutUsage D
  have src : Yuta.Typing.Types D.sig [] (({} : Scope).at_ (.lam .once lin (.univ 0) (.univ 0))) A := by
    simpa only [Scope.at_,place] using ty
  obtain ⟨u,j⟩ := (types _ _).mp src
  exact bad ⟨u,(usage _ _).mpr ⟨A,j⟩⟩

-- The same example is expressible as one query with no usage witness.
example (D : Fams) :
    Judgment D {} (.lam .once lin (.univ 0) (.univ 0))
      (fun ty use => (∃ a, ty a) ∧ ¬ ∃ u, use true u) := by
  simpa only [Judgment,Scope.at_,place,Yuta.Typing.Has] using typedWithoutUsage D

-- Same reusable function type, same empty environment, different uses of
-- a linear parameter. Copy permission alone cannot reconstruct the bill.
example (D : Fams) :
    let A := Expr.pi .many lin (.univ 1) (.univ 1)
    let keep := Expr.lam .many lin (.univ 1) (.var 0)
    let drop := Expr.lam .many lin (.univ 1) (.univ 0)
    Copyable D.sig (marks []) A ∧
    Judgment D {} keep (fun ty use => ty A ∧ use true (Yuta.Metatheory.tail (Yuta.Metatheory.delta 0))) ∧
    Yuta.Typing.Types D.sig [] drop A ∧ ¬ ∃ u, Admit D {} true drop u := by
  intro A keep drop
  refine ⟨⟨A,.refl,by simp only [A,copies]⟩,⟨?_,?_⟩,.lam .univ .univ,?_⟩
  · simp only [keep,A,Scope.at_,place]
    refine .lam .univ ?_
    have v := Yuta.Typing.Derivation.var (resolve := Yuta.Typing.Selected) (conversion := true) (d := D.sig) (g := [⟨lin,.univ 1⟩]) (i := 0) (b := ⟨lin,.univ 1⟩) rfl
    simpa [Yuta.Metatheory.up,lift,mapVars] using v
  · refine .useLam (by intro h; contradiction) .useUniv (.useVar (by change 0 < 1; decide)) ?_
    intro _
    exact ⟨by decide,by intro _ i b e; simp [Scope.frame] at e⟩
  · exact unusedLinear D .many 1

-- A lambda in the domain of a Pi passes the usage rules for erased
-- annotations. Its type is a Pi and cannot convert to a universe.
theorem usageWithoutType (D : Fams) :
    let t := Expr.pi .once .index (.lam .once .index (.univ 0) (.univ 0)) (.univ 0)
    Judgment D {} t (fun ty use => use true Yuta.Metatheory.zero ∧ ¬ ∃ a, ty a) := by
  refine ⟨.usePi (by intro h; contradiction)
    (.useLam (by intro h; contradiction) .useUniv .useUniv (by intro h; contradiction)) .useUniv,?_⟩
  rintro ⟨_,ty⟩
  simp only [Scope.at_,place] at ty
  obtain ⟨⟨_,dom⟩,_⟩ := Yuta.Typing.Has.pi ⟨_,ty⟩
  obtain ⟨_,_,bad⟩ := Yuta.Typing.stablePi (Yuta.Typing.typeUnique (.lam .univ .univ) dom)
    (Yuta.Decision.Total.stableOfSettled (by rw [Yuta.Metatheory.Compute.settled]))
  contradiction

-- Typing does not force a usage premise. Conversely the erased
-- domain above witnesses failure of the exact replacement criterion.
open Yuta.Typing WalkWith in
example {D : Fams} (ok : Ready D.sig) (emit : Bool) :
    let t := Expr.lam .once lin (.univ 0) (.univ 0)
    let bad := Expr.pi .once .index (.lam .once .index (.univ 0) (.univ 0)) (.univ 0)
    (∃ a, derivedTypes ok .nil t a) ∧
    ¬ (∀ ask, ask (derivedTypes ok .nil (({} : Scope).at_ bad))
      (derivedUsage (D := D) emit ok Known.empty bad) ↔ Judgment D {} bad ask) := by
  intro t bad
  constructor
  · rw [derivedTypes_eq]
    exact (typedWithoutUsage D).1
  · intro all
    have lost := (derivedJudgment_iff (D := D) emit ok Known.empty bad).mp all
    exact (usageWithoutType D).2 (lost ⟨true,_,(usageWithoutType D).1⟩)

-- Only an outer conversion is forbidden. A body can still be converted.
open Yuta.Metatheory in
example (d : Yuta.Typing.Sig) :
    let B := Expr.app (.lam .once .index (.univ 2) (.var 0)) (.univ 1)
    Yuta.Typing.Types d [] (.univ 0) B ∧
    ¬ Yuta.Typing.Origin d [] (.univ 0) B ∧
    Yuta.Typing.Origin d [] (.lam .once .index (.univ 1) (.univ 0))
      (.pi .once .index (.univ 1) B) := by
  intro B
  have red : Red B (.univ 1) := by
    simpa [B,Yuta.Term.subst,mapVars,lift] using
      Red.beta (k := .once) (b := .index) (a := .univ 2) (t := .var 0) (x := .univ 1)
  have eq := (Reds.one red).star.join.symm
  exact ⟨.conv .univ eq,(fun h => by unfold B at h; cases h),.lam .univ (.conv .univ eq)⟩

-- The result of an application alone cannot discharge its argument premise.
example (d : Yuta.Typing.Sig) (a : Expr) :
    ¬ Yuta.Typing.Origin d [] (.app (.lam .once .index (.univ 1) (.univ 0)) (.var 0)) a := by
  intro h
  cases h with
  | app _ _ args =>
    cases args with
    | cons arg _ =>
      obtain ⟨_,o,_⟩ := Yuta.Typing.Types.origin arg
      cases o with | var e => cases e

-- A visible application can lose its argument during placement. Both
-- executable projections reject it, although the placed type is valid.
theorem placedTypeLost {D : Fams} (ok : Yuta.Typing.Ready D.sig) (emit : Bool) :
    let t := Expr.app (.lam .once .index (.univ 1) (.univ 0)) (.global "missing")
    Judgment D {} t (fun ty _ => ty (.univ 1)) ∧
      ¬ (WalkWith.project emit ok Known.empty t).forget.observes (fun ty _ => ty (.univ 1)) := by
  intro t
  constructor
  · simp only [t,Judgment,Scope.at_,place]
    exact .univ
  · unfold t
    rw [WalkWith.project_step]
    simp only [WalkWith.rule,WalkWith.premises,WalkWith.substituteAt,WalkWith.siblings,WalkWith.domain]
    rw [WalkWith.project_step (t := .global _)]
    simp only [WalkWith.rule,WalkWith.premises]
    split <;> exact id

-- Conversely, the usage-only example forces refusal for every certified
-- implementation, not just for a hypothetical negative answer.
theorem usageLost (D : Fams) :
    let t := Expr.pi .once .index (.lam .once .index (.univ 0) (.univ 0)) (.univ 0)
    ∀ w : Walk D {} t, ¬ w.observes (fun _ use => use true Yuta.Metatheory.zero) := by
  intro t w
  cases w with
  | no => exact id
  | yes g => exact ((usageWithoutType D).2 g.has).elim

-- Emission alone is not a typing judgment. The slot rule can erase an
-- out-of-scope name, but the usage rule requires a binder.
example (D : Fams) :
    Generates Emission.instructions D.sig ({} : Scope) [] (.var 0) .absent ∧
    ¬ ∃ u, Admit D {} true (.var 0) u := by
  refine ⟨.slot, ?_⟩
  rintro ⟨u,h⟩
  cases h with | useVar lt => exact Nat.not_lt_zero _ lt

-- All these applications place to the same universe. The logical charge
-- survives even when the runtime channel is zero (History.sameVisible).
private def dropped (emit : Bool) (m : YutaUsage.Grant) : Option (YutaUsage.Q × YutaUsage.Q) := do
  let ⟨_,log⟩ ← table
  let ok := (founds log).2.ready
  let c ← checked ok [⟨many,.univ 1,none⟩]
  let t := Expr.app (.lam .many m (.univ 1) (.univ 0)) (.var 0)
  let w := WalkWith.project emit ok c.known t
  let frame := (Yuta.Admission.scope [⟨many,.univ 1,none⟩]).frame
  (w.resolve true (Yuta.Typing.Budget frame) (fun s => budgetR frame s.den) "budget"
    (fun q => ((q.cost.den 0).get 0,(q.cost.den 0).get 1))).toOption

#guard [false,true].all fun e =>
  dropped e .index == some (.none,.none) &&
  dropped e (.ghostReuse) == some (.many,.none) &&
  dropped e many == some (.many,.many) &&
  (dropped e lin).isNone

end Tests.Consumption

namespace Tests.Consumption
open Yuta.Term Yuta.Admission

-- Cross a binder and focus on the second field without rebuilding a walk.
example {D S k b a p x y} (r : Issued D S (.lam k b a (.pack p x y))) :
    ∃ live u, Admit D (S.bind ⟨b,S.at_ a⟩) live y u ∧
      (∀ w : Walk D (S.bind ⟨b,S.at_ a⟩) y, w.bill live = some u) ∧
      Bridge.Splits u :=
  r.bridgeAt fun h => (finePack (fineLam h).2).2.2

end Tests.Consumption

namespace Tests.Consumption
open Yuta.Term Yuta.Metatheory Yuta.Admission YutaUsage

-- Both indices are erased. Only the marked index requires copyability.
example (s : Yuta.Typing.Sig) (g : Ctx) (a : Expr) :
    Grant.index.weight = Grant.copied.weight ∧ Grant.index.live = Grant.copied.live ∧
    Gives s g .index a ∧ (Gives s g .copied a ↔ Copyable s (marks g) a) :=
  ⟨rfl,rfl,(fun h => nomatch h),⟨fun h => h rfl,fun h _ => h⟩⟩

-- One erased use and one live use give two logical uses but only one
-- runtime use. A ghost binder cannot supply that live use.
example :
    let mixed := (Grant.erased).weight + (Grant.linear).weight
    mixed.get 0 = .many ∧ mixed.get 1 = .once ∧
    Fits .mixed mixed ∧ Fits .reuse mixed ∧ ¬ Fits .ghostReuse mixed := by decide

-- Equal obligations on the type do not give equal runtime permissions.
example (s : Yuta.Typing.Sig) (g : Ctx) (a : Expr) :
    (Asks s g ⟨.ghostReuse,a⟩ ↔ Asks s g ⟨.reuse,a⟩) ∧
    (Asks s g ⟨.mixed,a⟩ ↔ Asks s g ⟨.reuse,a⟩) ∧
    Grant.ghostReuse.weight.get 1 = 0 ∧
    Grant.reuse.weight.get 1 = .many :=
  ⟨Iff.rfl,Iff.rfl,rfl,rfl⟩

end Tests.Consumption

namespace Tests.Consumption
open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Typing

-- Compare acceptance on a common fragment only. A mismatched type fails
-- in either mode, but dropping a linear binder fails only in the live mode.
private def emptyTable : Fams := {sig := {}}
private theorem emptyReady : Ready emptyTable.sig := Tabled.nil.table.2.ready

private def demandAgrees (t a : Expr) (ty : TypeOf emptyTable.sig [] a) (live accepted : Bool) : Bool :=
  let n := Known.empty (D := emptyTable)
  let direct := Column.demand (flatReady emptyReady) .nil t ty live
  let sparse := WalkWith.projectDemand false emptyReady n t ty live
  let emitted := WalkWith.projectDemand true emptyReady n t ty live
  let cached := (sharedWalk emptyReady n t).demand emptyReady n ty live
  direct.run.isSome == accepted && sparse.run.isSome == accepted &&
    emitted.run.isSome == accepted && cached.run.isSome == accepted

#guard demandAgrees (.univ 0) (.univ 1) ⟨_,.univ⟩ true true
#guard demandAgrees (.univ 0) (.univ 0) ⟨_,.univ⟩ true false
#guard demandAgrees (.var 0) (.univ 0) ⟨_,.univ⟩ false false
#guard demandAgrees (.lam .once .linear (.univ 0) (.univ 0))
  (.pi .once .linear (.univ 0) (.univ 1)) ⟨_,.pi .univ .univ⟩ true false
#guard demandAgrees (.lam .once .linear (.univ 0) (.univ 0))
  (.pi .once .linear (.univ 0) (.univ 1)) ⟨_,.pi .univ .univ⟩ false true

end Tests.Consumption
