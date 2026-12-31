import Tests.SourceProof.Extraction
import Yuta.Surface.Certificate
import Tests.SourceProof.Programs
import Yuta.Surface.Compared
import Yuta.Surface.LambdaVisit

/-! Connect the actual certificate to the body proof, independently of
how its caller obtained the list of candidates for each piece. -/
namespace Surface.Reread
open Yuta.Term Yuta.Metatheory Judgement
open _root_.Yuta.Typing (Sig Declared)

/-- This is a reduction to extraction. It does not establish extraction
for untyped worlds. -/
theorem rightOfExtraction {l : Kernel} {ps : List Placing} {srcs : List Spec}
    (H : Piece → Hints) (ok : (certifyWith H l ps srcs).isSome = true)
    (extract : ExtractsNamed l.fams.sig (marksOf (ps.map Placing.piece)) (fun _ _ _ => True))
    {θ c m v x f p ts N w}
    (view : Joined (ps.map Placing.piece) θ c m v) (nm : Names v x f)
    (ev : Meaning.evalAt srcs N m [] (.name p x ts) = some w) (K : Nat) :
    At l.fams.sig (marksOf (ps.map Placing.piece)) srcs K w
      (θ.act (.global f.key)) (θ.act f.ty) :=
  ((certifyWith H l ps srcs).get ok).proof.program.rightFromBodies
    extract.bodies view nm ev K

theorem rightOfVisits {l : Kernel} {ps : List Placing} {srcs : List Spec}
    (H : Piece → Hints) (ok : (certifyWith H l ps srcs).isSome = true)
    (visits : VisitsRead l.fams.sig (marksOf (ps.map Placing.piece)))
    {θ c m v x f p ts N w}
    (view : Joined (ps.map Placing.piece) θ c m v) (nm : Names v x f)
    (ev : Meaning.evalAt srcs N m [] (.name p x ts) = some w) (K : Nat) :
    At l.fams.sig (marksOf (ps.map Placing.piece)) srcs K w
      (θ.act (.global f.key)) (θ.act f.ty) := by
  have cert := ((certifyWith H l ps srcs).get ok).proof
  exact rightOfExtraction H ok (extractsOfVisits cert.declared cert.closed visits) view nm ev K

/-- Use the actual lookup, including the part's renaming of the selected
declaration. No hypothesis about the contents of H is needed. -/
theorem answerOfVisits {l : Kernel} {ps : List Placing} {srcs : List Spec}
    (H : Piece → Hints) (ok : (certifyWith H l ps srcs).isSome = true)
    (visits : VisitsRead l.fams.sig (marksOf (ps.map Placing.piece)))
    {m x p ts N w} (lookup : (meant? (ps.map Placing.piece) m x).isSome = true)
    (ev : Meaning.evalAt srcs N m [] (.name p x ts) = some w) (K : Nat) :
    let r := (meant? (ps.map Placing.piece) m x).get lookup
    At l.fams.sig (marksOf (ps.map Placing.piece)) srcs K w
      (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty) := by
  intro r
  obtain ⟨v,view,nm⟩ := r.property
  have j := rightOfVisits H ok visits view nm ev K
  rw [SigMap.act] at j
  exact j

#print axioms answerOfVisits
#print axioms rightOfVisits
#print axioms rightOfExtraction
/-- All successful certificates, regardless of which hints the caller
provided, validate the answer at the declaration selected by meant?. -/
theorem answerWith {l : Kernel} {ps : List Placing} {srcs : List Spec}
    (H : Piece → Hints) (ok : (certifyWith H l ps srcs).isSome = true)
    {m x p ts N w} (lookup : (meant? (ps.map Placing.piece) m x).isSome = true)
    (ev : Meaning.evalAt srcs N m [] (.name p x ts) = some w) (K : Nat) :
    let r := (meant? (ps.map Placing.piece) m x).get lookup
    At l.fams.sig (marksOf (ps.map Placing.piece)) srcs K w
      (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty) := by
  intro r
  obtain ⟨v,view,nm⟩ := r.property
  have cert := ((certifyWith H l ps srcs).get ok).proof
  have j := cert.program.right cert.declared cert.closed view nm ev K
  rw [SigMap.act] at j
  exact j

#print axioms answerWith
end Surface.Reread
