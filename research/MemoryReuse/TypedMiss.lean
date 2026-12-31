import research.MemoryReuse.Detect
import research.MemoryReuse.AutoExamples

/-! A checked split followed by a dispatch. The outer pair can supply the
result slot even though the scanner stops at the nested elimination.
The inner slot also fits, so this distinguishes candidate enumeration
from the number of allocations avoided. It is outside straight-line
coverage: the alternative also retires the inner bit. -/
namespace Yuta.Memory.Sized.Miss
open Yuta.Term Yuta.Admission FundamentalLimits Tests
def P := Expr.sigma linear .index bit bit
def pair := Expr.pack P (.intro "Bit" 0 []) (.intro "Bit" 1 [])
def t := Expr.split pair bit (.elim "Bit" [[],[]] (.lam .many .index bit bit)
  [.intro "Bit" 1 [],.intro "Bit" 0 []] (.var 1))
def test : Bool :=
  match dataR (D := empty.fams) _root_.Yuta.Typing.Declared.nil decl [] with
  | .isFalse _ => false
  | .isTrue ok =>
    let d : Surface.Kernel := {
      fams := bits, log := .push .nil _ _ ok, module := .empty,
      needs := ({} : Std.HashMap String Surface.Needs).insert "Bit" {name := "Bit"} }
    d.accepts t bit && source d t == t
#guard test
def prog := (Frag.split linear .index (.make (.pack linear .index) [lit 0])
  (.dispatch "Bit" (.var 1) [⟨[],[],lit 1⟩,⟨[],[],lit 0⟩])).program
theorem generated : Compiles bits.sig t prog := by
  have found : bits.sig.find "Bit" = some decl := rfl
  have ty : _root_.Yuta.Typing.Types bits.sig [] pair P := by
    apply _root_.Yuta.Typing.Derivation.pack (b := linear) (c := .index) (a := bit) (e := bit)
      (.sigma (.fam found .nil) (.fam found .nil)) (.refl _)
    refine .cons ?_ (.cons ?_ .nil)
    · simp [bit,Yuta.Term.subst,mapVars]
      exact .intro found (j := 0) (row := ⟨[],[]⟩) rfl .nil
    · simp [bit,Yuta.Term.subst,mapVars]
      exact .intro found (j := 1) (row := ⟨[],[]⟩) rfl .nil
  refine ⟨_,.split (ty := P) (b := linear) (c := .index) (a := bit) (e := bit)
    (by rw [_root_.Yuta.Typing.flatAct]; exact ty) (.refl _) ?_ ?_,rfl⟩
  · refine .pack (l := bit) (r := bit) (by rw [_root_.Yuta.Typing.flatAct]; exact .refl _) ?_
    exact .keep rfl (.intro found (r := ⟨[],[]⟩) rfl .nil)
      (.skip rfl .nil)
  · exact .elim found rfl rfl .var (.cons (.intro found (r := ⟨[],[]⟩) rfl .nil)
      (.cons (.intro found (r := ⟨[],[]⟩) rfl .nil) .empty))

open Model
def start : Pool := (emptyPool.push ⟨.node "Bit" 0,[],none⟩).push ⟨.pair,[⟨linear,.ptr 0⟩],none⟩
def before : RState := .active ⟨prog.blocks,prog.entry.drop 2,[⟨linear,.ptr 1⟩],start,[]⟩
def alt := (start.set 0 none).renew 1 ⟨.node "Bit" 1,[],none⟩
def after : RState := .active ⟨prog.blocks,[.drop 1],[⟨linear,.ptr 2⟩,⟨.index,.moved (some 0)⟩],alt,[]⟩
theorem at_split : optimized (init prog) 2 = before := by
  rw [optimized,show detect (init prog) = none from rfl]
  simp only []
  rw [optimized,show detect (Sized.step (fun _ => false) (init prog)) = none from rfl]
  simp only []
  rw [optimized]
  rfl
theorem missed : detect before = none := rfl
theorem physical :
    start.bins = [⟨0,some (0,⟨.node "Bit" 0,[],none⟩)⟩,
                  ⟨1,some (1,⟨.pair,[⟨linear,.ptr 0⟩],none⟩)⟩] ∧
    alt.bins = [⟨0,none⟩,⟨1,some (2,⟨.node "Bit" 1,[],none⟩)⟩] := ⟨rfl,rfl⟩
theorem valid : run 6 (Yuta.Memory.init prog) = after.view := rfl
#guard hits prog 12 == [(4,2,0,0,0)]
theorem continuation (n : Nat) :
    run (6+n) (Yuta.Memory.init prog) = run n after.view := by
  rw [Model.run_add,valid]
#print axioms generated
#print axioms continuation
end Yuta.Memory.Sized.Miss
