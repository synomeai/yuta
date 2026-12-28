import Yuta.Surface.Reread
import Tests.SourceProof.CertifiedReading

namespace Surface.Reread
open Worlds
variable {ms : List Module} {all : List Module} {b : Built} {H : Tables}

/-- In a single world the executable comparison suffices given the
placement and resolution facts. The kernel log supplies both declaration
and closure. The table is arbitrary, even when build chose another one. -/
theorem answerOfEverything (H : Tables) {all : List Module} {b : Built}
    (single : b.parts = []) (written : b.world.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) :
    let ps := wholeOf ms b.world
    let pieces := ps.map Placing.piece
    let srcs := Placing.sources ms ps
    Prepared b.world.env.kernel.fams.sig (marksOf pieces) ms srcs b.world
      (placing ms b.world b.world.env.kernel {}).piece.map →
    ∀ {m x r p ts N val}, meant? pieces m x = some r →
      Meaning.evalAt srcs N m [] (.name p x ts) = some val →
      ∀ K, At b.world.env.kernel.fams.sig (marksOf pieces) srcs K val
        (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty) := by
  intro ps pieces srcs pre m x r p ts N val _ ev K
  have prog := pre.program (everythingSingle single written ok)
  obtain ⟨v,⟨piece,i,eq,_,mod,mem,name,tps,law,owner,rfl⟩,nm⟩ := r.property
  change piece ∈ [(placing ms b.world b.world.env.kernel {}).piece] at i
  obtain rfl := List.mem_singleton.mp i
  rw [eq]
  have log := b.world.env.kernel.log.tabled.table
  have j := prog.right log.1 log.2.closed
    (v := actualView ms b.world mod tps law owner) (m := m) (x := x) (f := r.val.2)
    ⟨rfl,rfl,mod,mem,name,tps,law,owner,rfl⟩ nm ev K
  rw [SigMap.act] at j
  exact j

#print axioms answerOfEverything
/-- The linked piece supplies the public name lookup. An occurrence in
a part uses the marks of all the actual placements. Neither the placement
nor the source of the answer depends on which keys were skipped. -/
def Preserves (ms : List Module) (b : Built) : Prop :=
  let src := sourceOf ms b.world
  ∀ {m x r p ts N val}, meant? [wholePiece ms b.world] m x = some r →
    Meaning.evalAt src N m [] (.name p x ts) = some val →
    ∀ K, At b.world.env.kernel.fams.sig (marksOf (pieces (sites ms b {}))) src K val
      (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty)

/-- All tables, including ones not produced by translation. The linked
kernel log supplies declaration and closedness after the whole-world check. -/
theorem acceptedWith (H : Tables) (written : b.world.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) (whole : Whole b.world) : Preserves ms b := by
  obtain ⟨done,h,ran⟩ := programOfEverything H written ok whole
  have prog := h.program ran
  unfold Preserves
  intro src m x r p ts N val _ ev K
  obtain ⟨v,⟨piece,i,eq,_,mod,mem,name,tps,law,owner,rfl⟩,nm⟩ := r.property
  obtain rfl := List.mem_singleton.mp i
  rw [eq]
  have log := b.world.env.kernel.log.tabled.table
  let root := site ms b.world b.world.env.kernel {} {done}
  have i : root ∈ sites ms b done := .head _
  have vw : actualViews ms b.world root.map root.map (startOf b.world) m
      (actualView ms b.world mod tps law owner) := ⟨rfl,rfl,mod,mem,name,tps,law,owner,rfl⟩
  have names : (x == "refl") = false ∧ isUpper x = false := by
    obtain ⟨_,_,_,_,own,_⟩ := nm
    obtain ⟨_,a,b,e⟩ := ownerMem own
    exact h.names root i _ (fnNamed a b e)
  have j := prog.byExport (θ := root.map) (f := r.val.2) (J := K) names
    (fun hb db => h.exported ran i vw nm hb db) (Nat.le_refl _) ev (by
      intro home d b θ' c' own a whole hs pos name u r K' _ _ vo H₀ Hu H ka kt q bound
      exact entered log.1 log.2.closed H₀ (K := K') (ρ := [])
        (fun I _ => prog.knows log.1 log.2.closed I vo) (.refl _ _) Hu H ka kt q .nil)
  rw [SigMap.act] at j
  exact j

#print axioms acceptedWith

end Surface.Reread
