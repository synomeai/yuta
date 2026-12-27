import Yuta.Surface.Inputs
import Yuta.Surface.Typing
import Yuta.Surface.Keeps
import Yuta.Surface.Values
import Yuta.Surface.Branch

/-! Interpretations before and after a source reading. -/
namespace Surface.Reread
open UK2 UK2.Expr UK3
open _root_.Param (Sig Declared Decl)
open OneContext.Many (erase)
open OneContext.Moves (Even El Ty Vals Shut Ev Tells)
open Meaning (evalAt applyAt)

variable {s : Sig} {M : Marks} {all : List Module} {home : String} {L : String → Prop} {θ θ' : SigMap} {v : View} {c d : Case}

theorem Here.on (H : Here s M L θ v c) (l : Later c d) : Here s M L θ v d :=
  ⟨H.made.back l,H.good.back H.made l,l.fams ▸ H.marked⟩
theorem Here.closed (H : Here s M L θ v c) : Closes (One θ) := fun _ e => e ▸ H.good.right.names.closed
theorem toNow : Stays L (One θ) L (Now s (One θ) L v c) := .of (fun _ h => h) fun _ q => q.1
theorem Here.toOne (H : Here s M L θ v c) : Stays L (Now s (One θ) L v c) L (One θ) := .of (fun _ h => h) fun _ e => ⟨e,e ▸ H.good⟩
theorem Here.within {vars} (H : Here s M L θ v c) (k : Vars s (One θ) L vars) : Here s M L θ {v with vars := vars ++ v.vars} c :=
  have on := fun x (i : x ∈ vars ++ v.vars) => List.mem_append.mp i
  ⟨H.made.view rfl rfl fun x i => (on x i).elim (fun i => ⟨(k x i).live,(k x i).type⟩) (H.made.vars x),
    H.good.view rfl rfl fun x i => (on x i).elim (fun i => (k x i).mean θ rfl) (H.good.vars x),⟨H.marked.names,H.marked.same,H.marked.once,H.marked.eq,H.marked.data,H.marked.known⟩⟩
/-! ### What a run that ended says -/

/-- When a reading adds names, keep their interpretation and the enlarged
    set of live names together with the result. -/
theorem Says.extended {α} {x : R α} {A B r} (h : Says s (One θ) L v c x A B)
    (H : Here s M L θ v c) (q : x v c = .ok (r,d)) :
    ∃ K η, Grow L c K d ∧ Ext L θ η ∧ Here s M K η v d ∧ A K r ∧ B η r := by
  obtain ⟨K,gr,md,a,run⟩ := h.ok _ _ q
  obtain ⟨η,e,gd,b⟩ := run θ H.good rfl
  exact ⟨K,η,gr,e,⟨md,gd,by rw [gr.fams]; exact H.marked.on e.fam⟩,a,b⟩

theorem Says.at {α} {x : R α} {A B r} (h : Says s (One θ) L v c x A B) (H : Here s M L θ v c) (q : x v c = .ok (r,d)) :
    A L r ∧ ∃ η, Ext L θ η ∧ B η r := by
  obtain ⟨L',η,g,e,_,a,b⟩ := h.extended H q
  have : L' = L := funext fun k => propext ⟨g.back k,g.sub k⟩
  exact ⟨this ▸ a,η,e,b⟩
theorem TermIs.at {x : R (Expr × Expr)} {t a} (h : TermIs s (One θ) L v c x) (H : Here s M L θ v c) (q : x v c = .ok ((t,a),d)) : Is s (One θ) L t a := by
  obtain ⟨k,η,e,b⟩ := Says.at h H q
  exact ⟨k.1,k.2,fun _ e' => by cases e'; rw [← e.act k.1,← e.act k.2]; exact b⟩
theorem TypeIs.at {x : R Expr} {a} (h : TypeIs s (One θ) L v c x) (H : Here s M L θ v c) (q : x v c = .ok (a,d)) : IsTy s (One θ) L a := by
  obtain ⟨k,η,e,b⟩ := Says.at h H q
  exact ⟨k,fun _ e' => by cases e'; rw [← e.act k]; exact b⟩
theorem ValueIs.at {x : R Expr} {t a} (h : ValueIs s (One θ) L v c a x) (H : Here s M L θ v c) (ka : In L 0 a) (q : x v c = .ok (t,d)) : Is s (One θ) L t a := by
  obtain ⟨k,η,e,b⟩ := Says.at h H q
  exact ⟨k,ka,fun _ e' => by cases e'; rw [← e.act k,← e.act ka]; exact b⟩
theorem VarsIs.at {x : R (Option (List (String × Expr × Expr)))} {vars} (h : VarsIs s (One θ) L v c x) (H : Here s M L θ v c) (q : x v c = .ok (some vars,d)) :
    Vars s (One θ) L vars := by
  obtain ⟨k,η,e,b⟩ := Says.at h H q
  exact fun x i => ⟨(k _ rfl x i).1,(k _ rfl x i).2,fun _ e' => by cases e'; rw [← e.act (k _ rfl x i).1,← e.act (k _ rfl x i).2]; exact b _ rfl x i⟩
variable {hs : Hints}
theorem Here.pattern (D : Declared s) (full : s.holes = []) {n q x a vars}
    (H : Here s M L θ v c) (j : Is s (One θ) L x a)
    (run : bindPat hs n q x a v c = .ok (some vars,d)) :
    Vars s (One θ) L vars := by
  exact VarsIs.at ((readPatterns D full hs n).one H.made (j.on toNow)) H run
#print axioms Here.pattern

/-- A term that settled. -/
theorem Here.settles {t u} (H : Here s M L θ v c) (q : settle t v c = .ok (u,d)) (k : In L 0 t) : c = d ∧ In L 0 u ∧ Agree θ t u :=
  ⟨(H.made.settles q k).1.symm,(H.made.settles q k).2,H.good.settles q⟩
theorem IsTy.one {a b} (h : IsTy s (One θ) L a) (k : In L 0 b) (e : Agree θ a b) : IsTy s (One θ) L b := h.conv k fun _ q => q ▸ e
theorem Is.one {t a b} (h : Is s (One θ) L t a) (k : In L 0 b) (e : Agree θ a b) : Is s (One θ) L t b := h.conv k fun _ q => q ▸ e
/-- What every reader says of the values that the source gives, with the bound `n`. -/
structure Speaks (s : Sig) (M : Marks) (all : List Module) (home : String) (hs : Hints) (n : Nat) : Prop where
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

/-- A step that looks. -/
theorem looksAt {α β} {x : R α} {f : α → R β} {r A} (l : Quiet x A) (q : (x >>= f) v c = .ok (r,d)) : ∃ a, x v c = .ok (a,c) ∧ A v c a ∧ f a v c = .ok (r,d) := by
  obtain ⟨a,e,p,q'⟩ := runBind.mp q
  obtain ⟨rfl,w⟩ := (l v c).1 _ _ p
  exact ⟨a,p,w,q'⟩
theorem readAt {β} {f : View → R β} {r} (q : (read >>= f) v c = .ok r) : f v v c = .ok r := q
theorem getAt {β} {f : Case → R β} {r} (q : (get >>= f) v c = .ok r) : f c v c = .ok r := q
theorem settleAt_ {β} {f : Expr → R β} {t r} (H : Here s M L θ v c) (k : In L 0 t) (q : (settle t >>= f) v c = .ok (r,d)) :
    ∃ u, In L 0 u ∧ Agree θ t u ∧ f u v c = .ok (r,d) := by
  obtain ⟨u,p,_,q⟩ := looksAt (Quiet.settle t) q
  exact ⟨u,(H.settles p k).2.1,(H.settles p k).2.2,q⟩

theorem agreeEv {a b} : Agree θ a b = Ev (θ.act a) (θ.act b) := rfl
end Surface.Reread
