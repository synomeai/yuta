import Yuta.Surface_Here
import Tests.SourceProof.Inputs

namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl)
open Yuta.Admission.Many (erase)
open Yuta.Admission.Moves (Even El Ty Vals Shut Ev Tells)
open Meaning (evalAt applyAt)

variable {s : Sig} {M : Marks} {all : List Spec} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case}

variable {hs : Hints}
/-- What every reader says of the values that the source gives, with the bound `n`. -/
structure Speaks (s : Sig) (M : Marks) (all : List Spec) (home : String) (hs : Hints) (n : Nat) : Prop where
  term : ∀ {L θ v c d e want t a}, Here s M L θ v c → Wants s (One θ) L want → term hs n e want v c = .ok ((t,a),d) →
    ∀ {N K ρ w}, Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ e = some w → At s M all K w (θ.act t) (θ.act a)
  check : ∀ {L θ v c d e a t}, Here s M L θ v c → IsTy s (One θ) L a → check hs n e a v c = .ok (t,d) →
    ∀ {N K ρ w}, Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ e = some w → At s M all K w (θ.act t) (θ.act a)
  apply : ∀ {L θ v c d p f a xs t b}, Here s M L θ v c → Is s (One θ) L f a → apply hs n p f a xs v c = .ok ((t,b),d) →
    ∀ {N m K ρ g ws w}, Sees s M all home (K+m*(cost m+1)+cost N) θ v ρ → At s M all (K+m*(cost m+1)) g (θ.act f) (θ.act a) →
      xs.mapM (evalAt all N home ρ) = some ws → applyAt all m g ws = some w → At s M all K w (θ.act t) (θ.act b)
  build : ∀ {L θ v c d p k xs want t a}, Here s M L θ v c → Wants s (One θ) L want → build hs n p k xs want v c = .ok ((t,a),d) →
    ∀ {N K ρ ws}, Sees s M all home (K+cost N) θ v ρ → xs.mapM (evalAt all N home ρ) = some ws → At s M all K (.con k ws) (θ.act t) (θ.act a)
  buildIn : ∀ {L θ v c d p k xs inst t a}, Here s M L θ v c → inst ∈ v.w.insts → buildIn hs n p k xs inst v c = .ok ((t,a),d) →
    ∀ {N K ρ ws}, Sees s M all home (K+cost N) θ v ρ → xs.mapM (evalAt all N home ρ) = some ws → At s M all K (.con k ws) (θ.act t) (θ.act a)
  fields : ∀ {L θ v c d k fs xs seen r}, Here s M L θ v c → fs.length = xs.length → IsTele s (One θ) L seen (fs.map (Field.binding k)) →
    fields hs n k fs xs seen v c = .ok (r,d) →
    ∀ {N K ρ ws}, Sees s M all home (K+cost N) θ v ρ → xs.mapM (evalAt all N home ρ) = some ws →
      ∃ more : List Expr, r = more.reverse ++ seen ∧ Ats s M all K ws (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (more.map θ.act)
  function : ∀ {L θ v c d p x ts xs want t a}, Here s M L θ v c → Wants s (One θ) L want → function hs n p x ts xs want v c = .ok ((t,a),d) →
    ∀ {N m K ρ p' g ws w}, Sees s M all home (K+m*(cost m+1)+cost N) θ v ρ → ((x == "refl") = false → evalAt all N home [] (.name p' x ts) = some g) →
      xs.mapM (evalAt all N home ρ) = some ws → applyAt all m g ws = some w → At s M all K w (θ.act t) (θ.act a)
  arms : ∀ {L θ v c d p same x a split want arms t b}, Here s M L θ v c → Vars s (One θ) L same → Is s (One θ) L x a → Wants s (One θ) L want →
    armsOf hs n p same x a split want arms v c = .ok ((t,b),d) →
    ∀ {N K ρ ρ' y more e w}, Sees s M all home (K+cost N) θ v ρ → Env s M all (K+cost N) θ ρ' same → At s M all (K+cost N) y (θ.act x) (θ.act a) →
      Meaning.choose arms y = some (more,e) → evalAt all N home (more ++ ρ' ++ ρ) e = some w → At s M all K w (θ.act t) (θ.act b)
  bindPat : ∀ {L θ v c d q x a r}, Here s M L θ v c → Is s (One θ) L x a → bindPat hs n q x a v c = .ok (r,d) →
    ∀ {K y}, At s M all K y (θ.act x) (θ.act a) →
      (r = none → Meaning.fits q y = none) ∧ ∀ vars, r = some vars → ∃ more, Meaning.fits q y = some more ∧ Env s M all K θ more vars
  bindAll : ∀ {L θ v c d k qs xs fs seen r}, Here s M L θ v c → IsTele s (One θ) L seen (fs.map (Field.binding k)) →
    AreVals s (One θ) L seen (fs.map (Field.binding k)) xs → qs.length = xs.length → bindAll hs n k qs xs fs seen v c = .ok (r,d) →
    ∀ {K ys}, Ats s M all K ys (seen.map θ.act) ((fs.map (Field.binding k)).map θ.binder) (xs.map θ.act) →
      (r = none → Meaning.fits.go qs ys = none) ∧ ∀ vars, r = some vars → ∃ more, Meaning.fits.go qs ys = some more ∧ Env s M all K θ more vars

theorem Speaks.zero : Speaks s M all home hs 0 := by
  exact {
    term _ _ q := by cases q
    check _ _ q := by cases q
    apply _ _ q := by cases q
    build _ _ q := by cases q
    buildIn _ _ q := by cases q
    fields _ _ _ q := by cases q
    function _ _ q := by cases q
    arms _ _ _ _ q := by unfold armsOf at q; cases q
    bindPat _ _ q := by cases q
    bindAll _ _ _ _ q := by cases q }


end Surface.Reread
