import Yuta.Surface.Speech
import Yuta.Surface.SpokenLambda

namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl)
open Yuta.Admission.Many (erase)
open Yuta.Admission.Moves (Even El Ty Vals Shut Ev Tells)

variable {hs : Hints} {s : Sig} {M : Marks} {all : List Spec} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case}
variable (D : Declared s) (full : s.holes = []) {n : Nat}

include D full in
theorem typedCheck {e a t} (H : Here s M L θ v c) (k : IsTy s (One θ) L a) (q : check hs n e a v c = .ok (t,d)) : Is s (One θ) L t a :=
  ValueIs.at ((reads D full hs n).check _ _ H.made (k.on toNow)) H k.live q
include D full in
theorem typedTerm {e want t a} (H : Here s M L θ v c) (w : Wants s (One θ) L want) (q : term hs n e want v c = .ok ((t,a),d)) : Is s (One θ) L t a :=
  TermIs.at ((reads D full hs n).term _ _ H.made (w.on toNow)) H q


end Surface.Reread
