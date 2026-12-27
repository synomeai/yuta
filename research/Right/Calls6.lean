import research.Right.Bridge5
import Yuta.Surface.Registration

namespace Right.Calls6
open Surface Surface.Reread Surface.Reread.Derivation UK2 UK3 OneContext.Moves
open Right.Kept3
open Right.Waiting3.Example (N A z nm mods)
open Right.Flip5 (env frame)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The split flag forces the value even though the first arm always
matches. This tests the reader directly on syntax, without a parser. -/
def arg : Surface.Param := .mk {} none "x" none
def rhs : Syn := .cases {} (nm "x") "" [(.wild {},nm "x"),(.ctor {} "Z" [],nm "Z")]
def saved := frame.register env {} [arg] rhs A

theorem registration :
    lambda 64 {} [arg] rhs A env before = .ok ((.global (waitName 0),A),saved) := by cbv

theorem call :
    goesOn 64 callZ env saved = .ok (some z,saved) := by cbv

theorem syntaxOK : BodySyntax [nameOf arg] rhs :=
  .inspect (.var (.head _)) (.var (.head _))

theorem expanded : ∃ R, Applied (equations env before) (equations env before)
    ⟨[],{},[arg],rhs,A⟩ z z R :=
  firstApplication rfl syntaxOK registration call

def marks : Marks := ⟨fun k i x => k = "N" ∧ i = 0 ∧ x = "Z",fun _ => False⟩
def zero := Meaning.Val.con "Z" []

theorem actZ : θ.act z = z := by cbv
theorem actN : θ.act N = N := by cbv

theorem zeroAt (K : Nat) : At s marks mods K zero (θ.act z) (θ.act N) := by
  rw [actZ,actN]
  exact At.con (k := "N") (j := 0) (g := n) (r := ⟨[],[]⟩) (as := []) (as' := [])
    (ix := []) (ys := []) ⟨rfl,rfl,rfl⟩ rfl rfl rfl .nil rfl

theorem zeroMember : Member s θ z N := by
  constructor
  · rw [actZ]; intro r; simp [z]
  · rw [actZ,actN]; exact zv

theorem result (K : Nat) : At s marks mods K zero (θ.act z) (θ.act N) := by
  have read : Derivation.Reading (equations env before) [("a",z,N)] (nm "a") z N := .var rfl
  have vars : Members s θ [("a",z,N)] :=
    Members.cons (Γ := []) (by intro x t a h; cases h) zeroMember "a"
  have js := firstApplicationRight (M := marks) (s := s) (θ := θ) (K := K)
    (all := mods) (home := "M") (ρ := []) (σ := [("a",zero)]) (N := 2) (N' := 1)
    (w := zero) (y := zero) (k := .many) (m := reuse) (B := N)
    rfl syntaxOK registration call (valid Flip5.valid) (by intro x t a h; cases h)
    .nil .refl read vars (.cons (zeroAt _) .nil) rfl (by cbv)
  rwa [show UK2.subst [z] N = N by cbv] at js

/-- The other example takes different branches for the two inputs. -/
theorem flipChain : Chain env Flip5.table callZ Flip5.table Flip5.yes :=
  reachedExtract Flip5.returnsYes
theorem flipChain' :
    Chain env Flip5.table (.app (.global (waitName 0)) Flip5.yes) Flip5.table z :=
  reachedExtract Flip5.returnsNo

/-- The counterexample to Ready is a valid local reading, even when
the two-way flip closure is kept by the retry. -/
theorem bridge :
    (∀ P, ¬ Ready s P live etaView before) ∧
    ∃ r, Derivation.Reading (equations etaView before) etaView.vars (nm "u") r A ∧
      Meets s (θ.act A) (θ.act (.global "u")) (θ.act r) := by
  obtain ⟨m,g,st,kt,ka,ty,_,no⟩ := Bridge5.noBridge
  have ok : everywhere 256 (sameBody {} "test" (nm "u") A (.global "u"))
      etaView (before.keep Flip5.table.waiting) = .ok ((),before.keep Flip5.table.waiting) := by cbv
  have keys : ∀ f ∈ Flip5.table.waiting, ∃ i, f.name = waitName i := by
    intro f mem
    cases List.mem_singleton.mp mem
    exact ⟨0,rfl⟩
  obtain ⟨r,j,eq⟩ := carried (.var (.head _)) ok st keys m
  have scope : Scoped live etaView.vars := fun _ _ _ l => (m.vars _ (lookupMem l)).1
  exact ⟨no,r,j,eq.sound rfl rfl m g kt (j.scoped scope) ka ty⟩

#print axioms bridge
#print axioms registration
#print axioms call
#print axioms expanded
#print axioms result
#print axioms flipChain
#print axioms flipChain'
end Right.Calls6
