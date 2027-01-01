import Lean
import Yuta.Ownership_AutoRegion_JointFilling
import Yuta.Ownership_AutoRegion_OwnedRun
import Tests.NativeRun
import Yuta.Surface_Witness
import Tests.Witnesses

-- Compatibility with the previous evaluator is tested separately from
-- the ownership certificate and its implementation.
namespace AutoRegion.Joint.Closure.IssuedRun
open Yuta.Term Yuta.Metatheory Yuta.Admission Surface.Machine
variable {t : Expr} {kernel : Surface.Kernel}

-- Inspect both statements and proof bodies. Even an unused default
-- evaluator in a theorem type would couple the owned path to Native.
open Lean in
set_option maxHeartbeats 8000000 in
run_elab do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [``Surface.World.run, ``Surface.World.run_safe,
    ``Surface.CheckedWorld.runParsed, ``Surface.CheckedWorld.runParsed_safe,
    ``Surface.World.RunResult.owned, ``certifiedMinimum, ``Surface.Kernel.memory]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if [``Surface.Machine.Native.values, ``Surface.Machine.Native.fixed,
        ``Surface.Machine.Native.execute, ``Surface.Kernel.directAt,
        ``Surface.Machine.Native.eval, ``Surface.Machine.Native.dispatch].contains n then
      throwError "owned execution depends on {n}"
    if let some ci := env.find? n then
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some body := ci.value? (allowOpaque := true) then
        todo := body.getUsedConstants.toList ++ todo

/-- Native execution eventually succeeds. Every successful depth agrees
with the value represented in the ownership model at every observation depth.
The closures themselves need not have the same representation. -/
theorem nativeAgreement (c : kernel.Call t) (whole : Whole kernel.module.items)
    {v : Value} (h : Holds kernel.fams true v (kernel.module.scope.at_ (kernel.entry t))) :
    Executes (kernel.directAt whole c) (fun x =>
      ∀ l b, viewAt kernel.families l x = .ok b ↔ viewAt kernel.families l v = .ok b) := by
  refine kernel.direct_executes whole c ?_
  intro x hx l b
  rw [Native.view_eq]
  exact hx.sameView h c.sn (.refl _) l b

/-- The actual array reader and every successful Native evaluation agree.
Execution fuel and observation depth are independent. -/
theorem observeOwned_iff (c : kernel.Call t) (whole : Whole kernel.module.items)
    {n x} (ran : kernel.directAt whole c n = .ok x) (l : Nat) (b : Yuta.Observation.View) :
    observeOwned c whole l = .ok b ↔ viewAt kernel.families l x = .ok b := by
  obtain ⟨v,z,out,_,_,_,eq,rep,holds,_⟩ := (certifiedMinimum c whole).1
  unfold observeOwned
  simp only [eq,heapView_eq _ _ rep]
  exact ((nativeAgreement c whole holds).answer (n := n) ran l b).symm

private def nativeView (d : Surface.Kernel) (t ty : Expr) (refused : Unit → String) :=
  d.runViewUsing (fun c whole => d.directAt whole c Yuta.Term.limit >>= viewAt d.families Yuta.Term.limit) t ty refused

/-- Only the closed, successfully compiled branch changes evaluator. -/
theorem runView_owned (d : Surface.Kernel) (t ty : Expr) (refused : Unit → String) :
    Keeps (nativeView d t ty refused) (d.runView t ty refused) := by
  unfold Surface.Kernel.runView nativeView Surface.Kernel.runViewUsing
  split
  · split
    · exact .refl
    rename_i c _
    intro b hit
    obtain ⟨x,ran,shown⟩ := bindOK.mp hit
    exact (observeOwned_iff c _ ran _ b).mpr shown
  · exact .refl

/-- The argument checker and printer are shared, so preservation composes. -/
theorem runWith_of_native {α : Type} (w : Surface.World) {key inputs text}
    {read : α → Surface.Err Surface.Syn} (hit : w.runUsing nativeView key inputs read = .ok text) :
    w.runWith key inputs read = .ok text := by
  suffices Keeps (w.runUsing nativeView key inputs read) (w.runWith key inputs read) from this text hit
  unfold Surface.World.runWith Surface.World.runUsing
  refine Keeps.refl.bind ?_
  rintro ⟨world,scope,call,ty⟩
  exact (runView_owned world.env.kernel call ty _).bind fun _ => .refl

#print axioms runWith_of_native
#print axioms observeOwned_iff
#print axioms nativeAgreement
end AutoRegion.Joint.Closure.IssuedRun

namespace AutoRegion.Joint.Closure.IssuedRun.Tests
open Surface Yuta.Term Yuta.Term.Expr
private def surfaceResult (extra : String) : Err String := do
  let w ← accept (← parse "owned" ("Spec S { data B { L; H; } fn keep(x:B):B { x } " ++ extra ++ " }"))
  w.run "S.keep" ["H"]

#guard (surfaceResult "").toOption == some "H"
#guard (surfaceResult "fn gap:B;").toOption == some "H"

private abbrev many : YutaUsage.Grant := .reuse
private def B := fam "Bit" []
private def bit (n : Nat) := intro "Bit" n []
private def base := (default : Kernel).push
  (.data "Bit" true false ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩ none)

-- Observe the returned array itself, independently of the Native value.
private def compareResult {d : Kernel} {t} (c : d.Call t) (whole : Yuta.Admission.Whole d.module.items) :
    Option (Measured Result) := do
  let r := runClosed c whole
  let .ok a := heapView d.families r.value.2 64 r.value.1 | none
  let .ok b := d.directAt whole c 64 >>= Machine.viewAt d.families 64 | none
  guard (a == b && decide (r.value.2.size ≤ r.peak))
  return r

-- No initial store is supplied. A linear declaration of a borrowed root
-- must not acquire the grant merely by giving that root another name.
private def reverse (mode : YutaUsage.Grant) (borrow : Bool) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
  let d ← base
  let ty := sigma lin lin B B
  let make := Expr.pack ty (bit 0) (bit 1)
  let d ← if borrow then d.push (.const "shared" ⟨many,ty⟩ (some make)) else some d
  let d ← d.push (.const "p" ⟨mode,ty⟩ (some (if borrow then .global "shared" else make)))
  let d ← d.push (.const "unused" ⟨many,B⟩ (some (bit 1)))
  let c ← d.compileCall (Expr.split (.global "p") ty (Expr.pack ty (.var 0) (.var 1))) ty
  -- Only p is demanded directly. A borrowed p can itself depend on shared.
  guard (!c.roots.getD 0 false && c.roots.getD 1 false && !c.roots.getD 2 false)
  if h : d.isClosed then
    let r ← compareResult c (d.isClosed_iff.mp h)
    let (some p,s) := r.value | none
    let .pair true true (some x) (some y) ← s[p]? | none
    let .pair true true (some a) (some b) ← s[2]? | none
    return (p,s.size,x,y,a,b,r.peak)
  else none

#guard reverse lin false == some (2,3,1,0,1,0,3)
#guard reverse many false == some (3,4,1,0,0,1,4)
#guard reverse lin true == some (3,4,1,0,0,1,4)

private def captured : Option (Nat × Nat) := do
  let d ← base
  let fn := pi .many many B B
  let d ← d.push (.const "keep" ⟨many,pi .many many B fn⟩
    (some (Expr.lam .many many B (Expr.lam .many many B (.var 1)))))
  let d ← d.push (.const "held" ⟨many,fn⟩ (some (Expr.app (.global "keep") (bit 1))))
  let d ← d.push (.const "id" ⟨many,fn⟩ (some (Expr.lam .many many B (.var 0))))
  let c ← d.compileCall (Expr.app (.global "id") (Expr.app (.global "held") (bit 0))) B
  if h : d.isClosed then
    let r ← compareResult c (d.isClosed_iff.mp h)
    let (some p,s) := r.value | none
    let .node key 1 [] ← s[p]? | none
    guard (d.entry (bit 1) == .intro key 1 [])
    return (s.size,r.peak)
  else none

#guard captured == some (4,5)

private def noEntries : Option Bool := do
  let d ← base
  let c ← d.compileCall (bit 0) B
  if h : d.isClosed then
    let r ← compareResult c (d.isClosed_iff.mp h)
    let (some 0,s) := r.value | none
    return s.size == 1 && r.peak == 1
  else none

#guard noEntries == some true
-- The argument is discarded. Its cell must count even if it is trimmed
-- before the loader hands control to the main expression.
private def transient (inModule : Bool) : Option (Nat × Nat) := do
  let d ← base
  let d ← d.push (.const "root" ⟨many,B⟩ (some (bit 1)))
  let temp := Expr.app (Expr.lam .many many B (.global "root")) (bit 0)
  let d ← if inModule then d.push (.const "tmp" ⟨many,B⟩ (some temp)) else some d
  let c ← d.compileCall (if inModule then .global "tmp" else temp) B
  if h : d.isClosed then
    let r ← compareResult c (d.isClosed_iff.mp h)
    return (r.value.2.size,r.peak)
  else none

#guard transient true == some (1,2)
#guard transient false == some (1,2)

-- Neither an erased field nor a missing slot should be traversed as data.
#guard (heapView (default : Kernel).families #[.pair false false none none] 1 (some 0)).toOption ==
  some (.pair [])
#guard !(heapView (default : Kernel).families #[] 1 (some 0)).isOk
#guard !(heapView (default : Kernel).families #[.pair false false none none] 0 (some 0)).isOk

-- Check the client once, then supply two different pairs. Read back
-- both fields, so reusing the previous implementation cannot pass.
private def refill (mode : YutaUsage.Grant) (expected : Nat) : Option Bool := do
  let d ← base
  let T := d.log.tabled.table.2
  let ty := sigma lin lin B B
  let client := Expr.split (.var 0) ty (Expr.pack ty (.var 0) (.var 1))
  let xs : List Yuta.Admission.Item := [⟨mode,d.entry ty,none⟩]
  let src ← _root_.Tests.Witnesses.checked T.ready xs
  let start := (Yuta.Admission.Module.empty (D := d.fams)).checkpoint
  match hit : Machine.Direct.checked T.ready src.known (d.entry client) (d.entry ty) with
  | none => none
  | some q => do
    for i in [0,1] do
      let body := d.entry (Expr.pack ty (bit i) (bit (1-i)))
      match edit : start.revise T xs src.toPrepared [some body] with
      | none => failure
      | some l =>
        if w : l.out.items.all (·.body.isSome) then
          have ok := (revise_reuse_iff T start xs src.toPrepared hit edit).mpr
            (by intro j m bad; cases j <;> cases bad)
          let (some p,s) := runReused l.out (Yuta.Admission.along start.ren xs) q ok
            (List.all_eq_true.mp w) | none
          let .pair true true (some x) (some y) ← s[p]? | none
          let .node _ a [] ← s[x]? | none
          let .node _ b [] ← s[y]? | none
          guard (p == expected && s.size == expected+1 && a == 1-i && b == i)
        else failure
    return true

#guard refill lin 2 == some true
#guard refill many 3 == some true
end AutoRegion.Joint.Closure.IssuedRun.Tests
