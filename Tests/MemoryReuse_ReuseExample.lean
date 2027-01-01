import Yuta.Ownership_MemoryReuse_Overwrite
import Yuta.Ownership_MemoryReuse_FundamentalLimits
namespace Yuta.Memory.Recycling.Example
open Yuta.Term Yuta.Admission FundamentalLimits
def P := Expr.sigma linear linear bit bit
def pair := Expr.pack P (.intro "Bit" 0 []) (.intro "Bit" 1 [])
def flip := Expr.split pair P (.pack P (.var 0) (.var 1))
def test : Bool :=
  match dataR (D := empty.fams) _root_.Yuta.Typing.Declared.nil decl [] with
  | .isFalse _ => false
  | .isTrue ok =>
    let d : Surface.Kernel := {
      fams := bits, log := .push .nil _ _ ok, module := .empty,
      needs := ({} : Std.HashMap String Surface.Needs).insert "Bit" {name := "Bit"} }
    d.accepts flip P && source d flip == flip
#guard test

def lit (i : Nat) := Frag.make (.intro "Bit" i []) []
def prog := (Frag.split linear linear
  (.make (.pack linear linear) [lit 0,lit 1])
  (.make (.pack linear linear) [.var 0,.var 1])).program

theorem generated : Compiles bits.sig flip prog := by
  have found : bits.sig.find "Bit" = some decl := rfl
  have ty : _root_.Yuta.Typing.Types bits.sig [] pair P := by
    apply _root_.Yuta.Typing.Derivation.pack (b := linear) (c := linear) (a := bit) (e := bit)
      (.sigma (.fam found .nil) (.fam found .nil)) (.refl _)
    refine .cons ?_ (.cons ?_ .nil)
    · simp [bit,Yuta.Term.subst,mapVars]
      exact .intro found (j := 0) (row := ⟨[],[]⟩) rfl .nil
    · simp [bit,Yuta.Term.subst,mapVars]
      exact .intro found (j := 1) (row := ⟨[],[]⟩) rfl .nil
  refine ⟨_,.split (ty := P) (b := linear) (c := linear) (a := bit) (e := bit)
    (by rw [_root_.Yuta.Typing.flatAct]; exact ty) (.refl _) ?_ ?_,rfl⟩
  · refine .pack (l := bit) (r := bit) (by rw [_root_.Yuta.Typing.flatAct]; exact .refl _) ?_
    exact .keep rfl (.intro found (r := ⟨[],[]⟩) rfl .nil)
      (.keep rfl (.intro found (r := ⟨[],[]⟩) rfl .nil) .nil)
  · exact .pack (l := bit) (r := bit) (by rw [_root_.Yuta.Typing.flatAct]; exact .refl _)
      (.keep rfl .var (.keep rfl .var .nil))

def sizes (s : RState) : Nat × Nat :=
  match s with
  | .active f => (f.heap.val.next,f.heap.val.slots.length)
  | .done h _ => (h.val.next,h.val.slots.length)
  | .failed _ => (0,0)
#guard sizes (runPool prog 12).1 == (4,3)


def out : Heap :=
  [some ⟨.node "Bit" 1,[],none⟩,some ⟨.node "Bit" 0,[],none⟩,none,
    some (swapBox (.ptr 1) (.ptr 0))]
def exclusive (h : Heap) := h.all (fun o => o.all (fun b => b.refs.isNone))
theorem traceEq (n : Nat) (lt : n ≤ 12) :
    (runPool prog n).1.view = run n (Yuta.Memory.init prog) := by
  have check : ∀ k : Fin 12, exclusive (Model.heapOf (run k.val (Yuta.Memory.init prog))) = true := by
    decide
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold runPool at *
    rw [Pooled.runPool,Model.run_add]
    simp only [step_eq,ih (by omega)]
    apply fastStep_eq
    intro i b e _
    have all := check ⟨n,lt⟩
    rw [exclusive,List.all_eq_true] at all
    have hit := all (some b) (List.mem_of_getElem? (Model.getCell e))
    simpa using hit

theorem reversed :
    run 12 (Yuta.Memory.init prog) = .done out (.ptr 3) ∧
    (runPool prog 12).1.view = .done out (.ptr 3) ∧
    Reads out (.ptr 3) (.pair [.node "Bit" 1 [],.node "Bit" 0 []]) := by
  refine ⟨rfl,?_,?_⟩
  · rw [traceEq 12 (by decide)]; rfl
  exact .pair (b := swapBox (.ptr 1) (.ptr 0)) rfl rfl
    (.cons (.node (b := ⟨.node "Bit" 1,[],none⟩) rfl rfl .nil)
      (.cons (.node (b := ⟨.node "Bit" 0,[],none⟩) rfl rfl .nil) .nil))

#print axioms generated
#print axioms reversed

#guard (trySwap (optimized (init prog) 3)).isSome
#guard sizes (optimized (init prog) 12) == (4,3)
theorem fusedResult :
    (optimized (init prog) 12).view = .done out (.ptr 3) :=
  (optimized_eq _ _).trans reversed.1

/-- Repeat the emitted operation twice on the same slot. -/
def twice : Program := ⟨prog.entry.take 3 ++ swapCode (swapCode []),[]⟩
#guard (trySwap (optimized (init twice) 11)).isSome
#guard sizes (optimized (init twice) 20) == (5,3)
#guard match optimized (init twice) 20 with
  | .done h (.ptr 4) =>
    h.val.slots[2]? == some (some (4,swapBox (.ptr 0) (.ptr 1))) &&
    h.get 2 == some none && h.get 3 == some none
  | _ => false
#print axioms fusedResult
end Yuta.Memory.Recycling.Example
