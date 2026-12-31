import research.Memory.Acceptance

/-! A linear argument transfers a use. Neither deallocation nor pointer
freshness is required. Copyable data may already have another owner. -/
namespace Yuta.Memory.TransferLimits
open Yuta.Term Yuta.Admission _root_.Yuta.Typing Model

def empty : Surface.Kernel := {log := .nil, module := .empty}
def U := Expr.univ 1
def X := Expr.univ 0
def F := Expr.pi .once linear U U
def token := Expr.lam .once linear U (.var 0)
def relay (A : Expr) := Expr.lam .once linear A (.var 0)
-- Expose the function through an erased argument so the outer application
-- survives surface expansion. Compiles below is proved on the actual entry.
def expose (fn : Expr) := Expr.app (.lam .once .index U fn) X
def source (t : Expr) := (scope empty.module.items).at_ (empty.entry t)
def forward := Expr.app (expose (relay F)) token
def idCode := Frag.fn linear (.var 0)
def p := (Frag.call idCode [idCode]).program

#guard empty.accepts forward F
#guard source forward == Expr.app (relay F) token

theorem relayTy {A : Expr} {l} (a : Types empty.fams.sig [] A (.univ l)) (e : lift 1 A = A) :
    Types empty.fams.sig [] (relay A) (.pi .once linear A A) := by
  apply Derivation.lam a
  have h := Derivation.var (conversion := true) (d := empty.fams.sig) (g := [⟨linear,A⟩]) (i := 0) (b := ⟨linear,A⟩) rfl
  change Types empty.fams.sig [⟨linear,A⟩] (.var 0) (lift 1 A) at h
  rw [e] at h
  exact h

def before : Frame :=
  ⟨p.blocks,[.app],[⟨linear,.ptr 1⟩,⟨linear,.ptr 0⟩],
    [some ⟨.fn linear 0,[],none⟩,some ⟨.fn linear 1,[],none⟩],[]⟩
def afterHeap : Heap := [some ⟨.fn linear 0,[],none⟩,none]

theorem returned :
    Compiles empty.fams.sig (source forward) p ∧
    run 2 (init p) = .active before ∧
    run 9 (init p) = .done afterHeap (.ptr 0) ∧
    incoming afterHeap [.ptr 0] 0 = 1 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  change Compiles _ (.app (relay F) token) _
  refine ⟨_,.app (ty := .pi .once linear F F) (k := .once) (b := linear) (a := F) (t := F)
    ?_ (.refl _) (.lam .var) (.keep rfl (.lam .var) .nil),rfl⟩
  rw [flatAct]
  exact relayTy (.pi .univ .univ) (by simp [F,U,lift,mapVars])

def G := Expr.pi .many linear U U
def shared := Expr.lam .many linear U (.var 0)
def client := Expr.lam .once reuse G (.app (relay G) (.var 0))
def rawClient := Expr.lam .once reuse G (.app (expose (relay G)) (.var 0))
def passShared := Expr.app (expose rawClient) shared
#guard source passShared == Expr.app client shared
#guard empty.accepts passShared G
def q := (Frag.call (.fn reuse (.call idCode [.var 0])) [idCode]).program

-- The first slot is the callee, the second is the linear argument.
-- The caller keeps a reusable third slot pointing to the very same box.
def sharedAtCall : Frame :=
  ⟨q.blocks,[.app,.drop 1],[⟨linear,.ptr 2⟩,⟨linear,.ptr 0⟩,⟨reuse,.ptr 0⟩],
    [some ⟨.fn linear 0,[],some 2⟩,none,some ⟨.fn linear 1,[],none⟩],[]⟩

theorem sharedAlias :
    Compiles empty.fams.sig (source passShared) q ∧
    run 5 (init q) = .active sharedAtCall ∧
    incoming sharedAtCall.heap (vals sharedAtCall.stack) 0 = 2 ∧
    run 16 (init q) = .done [some ⟨.fn linear 0,[],some 1⟩,none,none] (.ptr 0) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  change Compiles _ (.app client shared) _
  have inner : Types empty.fams.sig [⟨reuse,G⟩] (relay G) (.pi .once linear G G) := by
    apply Derivation.lam (.pi .univ .univ)
    simpa [G,U,lift,mapVars] using (Derivation.var (conversion := true) (d := empty.fams.sig)
      (g := [⟨linear,G⟩,⟨reuse,G⟩]) (i := 0) (b := ⟨linear,G⟩) rfl)
  have outer : Types empty.fams.sig [] client (.pi .once reuse G G) := by
    apply Derivation.lam (.pi .univ .univ)
    have v : Types empty.fams.sig [⟨reuse,G⟩] (.var 0) G := by
      simpa [G,U,lift,mapVars] using (Derivation.var (conversion := true) (d := empty.fams.sig)
        (g := [⟨reuse,G⟩]) (i := 0) (b := ⟨reuse,G⟩) rfl)
    simpa [G,U,Yuta.Term.subst,mapVars] using
      (Derivation.app (conversion := true) (k := .once) (b := linear) (a := G) (e := G) (x := .var 0) inner (.refl _)
        (.cons (by rw [Yuta.Metatheory.runEmpty]; exact v) .nil))
  refine ⟨_,.app (ty := .pi .once reuse G G) (k := .once) (b := reuse) (a := G) (t := G)
    (by rw [flatAct]; exact outer) (.refl _)
    (.lam (.app (ty := .pi .once linear G G) (k := .once) (b := linear) (a := G) (t := G)
      ?_ (.refl _) (.lam .var) (.keep rfl .var .nil))) (.keep rfl (.lam .var) .nil),rfl⟩
  rw [flatAct,flatAct]
  exact inner

#print axioms returned
#print axioms sharedAlias
end Yuta.Memory.TransferLimits
