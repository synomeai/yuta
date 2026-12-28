import Yuta.Kernel.Memory.Context

namespace Yuta.Memory.Tests
open UK2 OneContext
open YutaUsage (Mode)

private def checked (t a : Expr) : Bool :=
  @decide _ (termR (D := {sig := {}}) Param.Declared.nil.ready .empty t a)

private def U := Expr.univ 1
private def F := Expr.pi .once .index U U
private def pair := Expr.sigma linear linear U U
private def input := Expr.pack (.sigma .index linear U F) (.univ 0)
  (.lam .once .index U (.univ 0))
private def useF := Expr.app (.var 0) (.univ 0)
private def source (twice : Bool) := Expr.split input pair
  (.pack pair useF (if twice then useF else .univ 0))

-- Use the same lowering for both terms. The argument of the call is erased.
private def body (twice : Bool) : Frag :=
  let call := Frag.call (.var 0) []
  .make (.pack linear linear) [call,if twice then call else .imm]
private def image (twice : Bool) : Frag :=
  .split .index linear (.make (.pack .index linear) [.fn .index .imm]) (body twice)

#guard checked (source false) pair
#guard !checked (source true) pair
#guard match run 32 (init (image false).program) with
  | .done [none,none,some ⟨.pair,[⟨_,.unit⟩,⟨_,.unit⟩],none⟩] (.ptr 2) => true
  | _ => false
#guard match run 32 (init (image true).program) with
  | .failed (.freedRead 0) => true
  | _ => false

-- The duplicate is a valid erasure even though it has no usage derivation.
theorem emitted (twice : Bool) :
    Compiles {} (source twice) (image twice).program := by
  refine ⟨_,?_,rfl⟩
  have jf : Param.Types {} [] (.lam .once .index U (.univ 0)) F :=
    .lam .univ .univ
  have j : Param.Types {} [] input (.sigma .index linear U F) :=
    .pack (.sigma .univ (.pi .univ .univ)) (.refl _)
      (.cons (by simp [subst,U,mapVars]; exact .univ)
        (.cons (by simp [subst,F,U,mapVars]; exact jf) .nil))
  have c : Erase (Param.flat {}) [⟨linear,F⟩,⟨.index,U⟩] useF (.call (.var 0) []) :=
    .app (ty := F) (b := .index) (a := U) (t := U) (k := .once)
      (by simpa [Param.flatAct,lift,F,U,mapVars] using
        (Param.Types.var (d := (Param.flat {}).sig) (g := [⟨linear,F⟩,⟨.index,U⟩]) (i := 0) (b := ⟨linear,F⟩) rfl)) (.refl _) .var (.skip rfl .nil)
  refine .split (ty := .sigma .index linear U F) (a := U) (e := F) (by rw [Param.flatAct]; exact j) (.refl _)
    (.pack (l := U) (r := F) (by rw [Param.flatAct]; exact .refl _) (.skip rfl (.keep rfl (.lam .univ) .nil)))
    (.pack (l := U) (r := U) (by rw [Param.flatAct]; exact .refl _) (.keep rfl c (.keep rfl ?_ .nil)))
  cases twice
  · exact .univ
  · exact c

open Model

-- The accepted program also has a derivation with no heap premises.
theorem exampleTrace : Finishes (image false).program
    [(.fn .index 0,[]),(.pair,[⟨linear,.ptr 0⟩]),(.pair,[⟨linear,.unit⟩,⟨linear,.unit⟩])]
    (.ptr 2) := by
  unfold Finishes
  change Trace [[.unit]]
    ⟨[],[],[.closure .index 0 [],.pack .index linear,.split .index linear,.unit,
      .load 1,.app,.pack linear linear,.drop 1]⟩ _
  refine .cons (.new (args := []) (xs := []) .closure rfl (by simp)) ?_
  refine .cons (.new (args := [⟨linear,.ptr 0⟩]) (xs := []) .pack rfl (by simp; rfl)) ?_
  refine .cons (.openBox (k := .pair) (fs := [⟨linear,.ptr 0⟩]) rfl (.pair rfl)) ?_
  refine .cons .unit ?_
  refine .cons (.move (pre := [⟨linear,.unit⟩]) (xs := []) (v := .ptr 0)) ?_
  refine .cons (.openBox (k := .fn .index 0) (fs := []) (body := [.unit]) rfl (.erased rfl rfl)) ?_
  refine .cons .unit ?_
  refine .cons (.new (args := [⟨linear,.unit⟩,⟨linear,.unit⟩])
    (xs := [⟨.index,tomb (.ptr 0)⟩]) .pack rfl (by simp; rfl)) ?_
  exact .cons (.drop (pre := [⟨linear,.ptr 2⟩]) (xs := []) (v := tomb (.ptr 0)) (.inr rfl)) .nil

-- A recursive arm passes only the induction result. The base arm takes
-- the linear capture. The other branches must not keep another copy.
private def descend : Frag :=
  let leaf := Frag.make (.intro "N" 0 []) []
  let next := fun t => Frag.make (.intro "N" 1 [linear]) [t]
  let arms : List Frag.Arm := [⟨[],[],.var 0⟩,
    ⟨[linear],[true],.fn .index (.fn linear (.var 0))⟩]
  let tree := next (next leaf)
  .split .index linear (.make (.pack .index linear) [.fn .index .imm])
    (.call (.dispatch "N" tree arms) [])

#guard match run 128 (init descend.program) with
  | .done h .unit => h.length == 9 && h.all Option.isNone
  | _ => false

end Yuta.Memory.Tests
