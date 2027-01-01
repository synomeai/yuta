import Yuta.Ownership_Memory_Acceptance

/-! Two boundaries for a fundamental theorem. _root_.Yuta.Typing.Types does not
account for resources. Two fully checked programs of the same type
need not be observationally equivalent to one another. -/
namespace Yuta.Memory.FundamentalLimits
open Yuta.Term Yuta.Admission _root_.Yuta.Typing

def empty : Surface.Kernel := {log := .nil, module := .empty}
def U := Expr.univ 1
def X := Expr.univ 0
def F := Expr.pi .once linear U U
def good := Expr.lam .once linear U (.var 0)
def bad := Expr.lam .once linear U X
def client := Expr.lam .once linear F (.app (.var 0) X)
def clientTy := Expr.pi .once linear F U
def expose (fn : Expr) := Expr.app (.lam .once .index U fn) X
def test (f : Expr) := Expr.app (expose client) f
def source (d : Surface.Kernel) (t : Expr) := (scope d.module.items).at_ (d.entry t)

#guard empty.accepts client clientTy
#guard empty.accepts good F
#guard !empty.accepts bad F
#guard empty.accepts (test good) U
#guard !empty.accepts (test bad) U

theorem typeBad : Types empty.fams.sig [] bad F := .lam .univ .univ

theorem typeClient : Types empty.fams.sig [] client clientTy := by
  apply Derivation.lam (.pi .univ .univ)
  have f : Types empty.fams.sig [⟨linear,F⟩] (.var 0) F := by
    simpa [lift,F,U,mapVars] using (Derivation.var (conversion := true) (d := empty.fams.sig)
      (g := [⟨linear,F⟩]) (i := 0) (b := ⟨linear,F⟩) rfl)
  simpa [F,U,Yuta.Term.subst,mapVars] using
    (Derivation.app (conversion := true) (k := .once) (b := linear) (a := U) (e := U) (x := X) f (.refl _)
      (.cons (by rw [Yuta.Metatheory.runEmpty]; exact .univ) .nil))

theorem appTyped : Types empty.fams.sig [] (.app client bad) U := by
  simpa [U,Yuta.Term.subst,mapVars] using
    (Derivation.app (conversion := true) (k := .once) (b := linear) (a := F) (e := U) (x := bad) typeClient (.refl _)
      (.cons (by rw [Yuta.Metatheory.runEmpty]; exact typeBad) .nil))

def broken := (Frag.call (.fn linear (.call (.var 0) [.imm])) [.fn linear .imm]).program

theorem unsafeWithoutUsage :
    Types empty.fams.sig [] (source empty (test bad)) U ∧
    Compiles empty.fams.sig (source empty (test bad)) broken ∧
    run 30 (init broken) = .failed .badMode := by
  refine ⟨appTyped,?_,rfl⟩
  change Compiles _ (.app client bad) _
  refine ⟨_,.app (ty := clientTy) (k := .once) (b := linear) (a := F) (t := U)
    (by rw [flatAct]; exact typeClient) (.refl _)
    (.lam (.app (ty := F) (k := .once) (b := linear) (a := U) (t := U)
      ?_ (.refl _) .var (.keep rfl .univ .nil))) (.keep rfl (.lam .univ) .nil),rfl⟩
  rw [flatAct,flatAct]
  simpa [flat,lift,F,U,mapVars] using (Derivation.var (conversion := true) (d := empty.fams.sig)
    (g := [⟨linear,F⟩]) (i := 0) (b := ⟨linear,F⟩) rfl)

#print axioms unsafeWithoutUsage

def decl : _root_.Yuta.Typing.Decl := ⟨"Bit",0,some [],⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩⟩
def bits := empty.fams.push decl []
def bit := Expr.fam "Bit" []
def B := Expr.pi .once .index U bit
def constant (j : Nat) := Expr.lam .once .index U (.intro "Bit" j [])
def observe (j : Nat) := Expr.app (expose (constant j)) X
def code (j : Nat) := (Frag.call (.fn .index (.make (.intro "Bit" j []) [])) []).program
def checkBits : Bool :=
  match dataR (D := empty.fams) _root_.Yuta.Typing.Declared.nil decl [] with
  | .isFalse _ => false
  | .isTrue ok =>
    let d : Surface.Kernel := {
      fams := bits, log := .push .nil _ _ ok, module := .empty,
      needs := ({} : Std.HashMap String Surface.Needs).insert "Bit" {name := "Bit"} }
    [0,1].all fun j => d.accepts (constant j) B && d.accepts (observe j) bit &&
      source d (observe j) == Expr.app (constant j) X
#guard checkBits

def heap (j : Nat) : Heap := [none,some ⟨.node "Bit" j,[],none⟩]
theorem observed (j : Nat) (hj : j < 2) :
    Types bits.sig [] (constant j) B ∧
    Compiles bits.sig (.app (constant j) X) (code j) ∧
    run 8 (init (code j)) = .done (heap j) (.ptr 1) ∧
    Reads (heap j) (.ptr 1) (.node "Bit" j []) := by
  have found : bits.sig.find "Bit" = some decl := rfl
  have tag : decl.shape.rows[j]? = some ⟨[],[]⟩ := by
    match j with
    | 0 | 1 => rfl
    | _+2 => omega
  have ty : Types bits.sig [] (constant j) B :=
    .lam .univ (.intro found tag .nil)
  refine ⟨ty,?_,rfl,.node (b := ⟨.node "Bit" j,[],none⟩) rfl rfl .nil⟩
  exact ⟨_,.app (ty := B) (k := .once) (b := .index) (a := U) (t := bit)
    (by rw [flatAct]; exact ty) (.refl _)
    (.lam (.intro found tag .nil)) (.skip rfl .nil),rfl⟩

theorem unequal :
    ¬ ∃ d, Reads (heap 0) (.ptr 1) d ∧ Reads (heap 1) (.ptr 1) d := by
  rintro ⟨d,l,r⟩
  have e := ((observed 0 (by decide)).2.2.2.unique l).trans
    ((observed 1 (by decide)).2.2.2.unique r).symm
  cases e

#print axioms observed
#print axioms unequal
end Yuta.Memory.FundamentalLimits

namespace Yuta.Memory.FundamentalLimits
open Model

/-- A legitimate post-call ledger can still contain an old function record.
    Ledger alone does not constrain the contents of dead cells in history. -/
def old : History := [(.fn .index 0,[]),(.node "Bit" 0,[])]

theorem noReplay :
    run 8 (init (code 0)) = .done (heap 0) (.ptr 1) ∧
    old[0]? = some (.fn .index 0,[]) ∧ Ledger old (heap 0) [.ptr 1] ∧
    ∀ (a : History) (r : List Value), Value.ptr 0 ∈ r → ¬ Ledger a (heap 0) r := by
  refine ⟨rfl,rfl,⟨rfl,?_,?_⟩,?_⟩
  · intro i b e
    match i with
    | 0 => contradiction
    | 1 =>
      change some _ = some b at e
      cases e
      exact ⟨rfl,by decide,by simp [vals]⟩
    | _+2 => simp [cell,heap] at e
  · intro i
    match i with
    | 0 | 1 => rfl
    | n+2 => simp [rc,cell,heap,incoming,edges,fields,vals]
  · intro a r ptr l
    obtain ⟨b,h⟩ := l.live ptr
    contradiction

#print axioms noReplay
end Yuta.Memory.FundamentalLimits
