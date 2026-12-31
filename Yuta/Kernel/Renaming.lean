import Yuta.Kernel.Unfold
import Yuta.Kernel.Header
import Yuta.Kernel.ResourceSteps
import Yuta.Kernel.MorphismLaws
import Yuta.Kernel.SigAction
import Yuta.Kernel.Judgment

/-! Linking renames the constants and the families of a part. What the checker
accepted before stays accepted: the types move by `Links`, the account moves by
`carry`, and `price` turns both back into the checker's own answer. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr
open YutaUsage (Grant Fits)
open Yuta.Decision.Total (Rule yields found require fromSome viaPi_inv viaPair_inv actual StableForm stableOfSettled reaches nf)

/-! ## Evidence for copying -/

section
variable {d : Column}

theorem evidentOf {g l t u} (p : Allow d g l t u) :
    Evident (fun b => Yuta.Decision.Total.SharingEvidence
      (Yuta.Typing.copies d.sig (fun _ => false) · = true) (d.view.binder b)) t := by
  cases p with
  | useUniv => exact .univ
  | useVar => exact .var
  | useGlobal => exact .global
  | usePi m x y => exact .pi (MayShare.evidence m) (evidentOf x) (evidentOf y)
  | useSigma m n x y => exact .sigma (MayShare.evidence m) (MayShare.evidence n) (evidentOf x) (evidentOf y)
  | useLam m x y _ => exact .lam (MayShare.evidence m) (evidentOf x) (evidentOf y)
  | useApp _ _ x y _ => exact .app (evidentOf x) (evidentOf y)
  | usePack _ s x y _ _ => exact .pack (evidentOf s) (evidentOf x) (evidentOf y)
  | useSplit _ _ x m t _ => exact .split (evidentOf x) (evidentOf m) (evidentOf t)
  | useFam _ a _ =>
    exact .fam fun x mem => by obtain ⟨_,_,h⟩ := actual.each (Column.pass_iff.mp a) x mem; exact evidentOf h
  | useIntro _ _ a _ =>
    exact .intro fun x mem => by obtain ⟨_,_,h⟩ := actual.each (Column.pass_iff.mp a) x mem; exact evidentOf h
  | @useElim key f _ _ _ _ _ _ ps p bs _ _ lp lb m x br =>
    have a := (Column.bills_iff (qs := []) (m := .univ 0) (rs := f.shape.rows.zipIdx) (p := p) (bs := bs)
      (by simpa using lp) (by simpa using lb.1)).mpr ⟨ps,br,rfl⟩
    exact .elim (evidentOf m) (fun y mem => by obtain ⟨_,h⟩ := arms.each a y mem; exact evidentOf h) (evidentOf x)
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)
end

/-! ## Renaming -/

/-- `θ` renames the constants and the families of `d` to those of `e`, and `η` is
what the names stand for. A hidden type marked as data may only become a type
that is marked as well. -/
structure Renames (d e : Column) (θ η : SigMap) (abs : String → Bool) : Prop extends Moves d e θ η abs where
  names : ∀ k, ∃ k', θ.glob k = .global k'
  marks : ∀ k f S, d.sig.find k = some f → f.share = some S →
    ∃ f' S', e.sig.find (θ.fam k) = some f' ∧ f'.share = some S' ∧ ∀ i ∈ S', i ∈ S
  claims : ∀ k c, d.sig.hole? k = some c → c.share = none

theorem Renames.closed {d e θ η abs} (R : Renames d e θ η abs) : θ.Closed := by
  intro k s
  obtain ⟨k',h⟩ := R.names k
  rw [h]; exact runGlobal _ _

theorem unclaimed {d : Sig} (h : ∀ k c, d.hole? k = some c → c.share = none) : ∀ {t n}, claimed d n t = false := by
  intro t
  induction t using Expr.rec (motive_2 := fun _ => True) with
  | app _ _ ih _ => intro n; rw [claimed]; exact ih
  | global k =>
    intro n
    rw [claimed]
    split
    · rename_i c e; rw [h k c e]; rfl
    · rfl
  | nil | cons => trivial
  | _ => intro n; rfl

theorem starVar {i t} (h : Star (.var i) t) : t = .var i := (Compute.starSettled h (by rw [Compute.settled])).symm
theorem starUniv {i t} (h : Star (.univ i) t) : t = .univ i := (Compute.starSettled h (by rw [Compute.settled])).symm

theorem meetAt {xs ys : List Expr} (h : Meet xs ys) : ∀ {i : Nat} {x : Expr}, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ Join x y := by
  induction h with
  | nil => intro i x e; simp at e
  | cons a _ ih =>
    intro i x e
    cases i with
    | zero => simp at e; subst e; exact ⟨_,rfl,a⟩
    | succ i => simpa using ih (by simpa using e)

theorem Renames.copies {d e θ η abs} (R : Renames d e θ η abs) : ∀ {t free m}, copies d.sig free t = true →
    Join (η.act t) m → Compute.settled m = true → Yuta.Typing.copies e.sig free m = true := by
  suffices ∀ n t free m, sizeOf t ≤ n → Yuta.Typing.copies d.sig free t = true → Join (η.act t) m → Compute.settled m = true →
    Yuta.Typing.copies e.sig free m = true from fun {t free m} => this _ t free m (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro t _ _ le; cases t <;> simp at le
  | succ n ih =>
    intro t free m le h p st
    have p := starOf p st
    cases t with
    | univ => rw [SigMap.act] at p; rw [starUniv p,Yuta.Typing.copies]
    | var i => rw [SigMap.act] at p; rw [starVar p]; rw [Yuta.Typing.copies] at h ⊢; exact h
    | pi k b a t =>
      cases k with
      | many => rw [SigMap.act] at p; obtain ⟨_,_,rfl,_,_⟩ := p.pi; rw [Yuta.Typing.copies]
      | once => rw [Yuta.Typing.copies] at h <;> first | (simp [claimed] at h; done) | (intros; rename_i q; cases q)
    | sigma b c a t =>
      rw [SigMap.act] at p
      obtain ⟨_,_,rfl,x,y⟩ := p.sigma
      simp only [Expr.sigma.sizeOf_spec] at le
      simp only [Compute.settled,Bool.and_eq_true] at st
      rw [Yuta.Typing.copies] at h ⊢
      simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
      exact ⟨h.1.imp_right fun h => ih a _ _ (by omega) h x.join st.1,h.2.imp_right fun h => ih t _ _ (by omega) h y.join st.2⟩
    | fam k xs =>
      rw [SigMap.act] at p
      obtain ⟨ys,rfl,meet⟩ := starFam p
      rw [Yuta.Typing.copies] at h ⊢
      cases f : d.sig.find k with
      | none => rw [f] at h; simp at h
      | some f0 =>
        cases s : f0.share with
        | none => rw [f] at h; simp [s] at h
        | some S =>
          obtain ⟨f',S',found,mark,sub⟩ := R.marks k f0 S f s
          rw [f] at h
          simp only [Option.bind_some,s,List.all_eq_true] at h
          rw [← R.fam,found]
          simp only [Option.bind_some,mark,List.all_eq_true]
          intro i mem
          have z := h i (sub i mem)
          split at z
          · rename_i l
            obtain ⟨y,at_,j⟩ := meetAt meet (i := i) (x := η.act xs[i]) (by simp [l])
            obtain ⟨l',rfl⟩ := List.getElem?_eq_some_iff.mp at_
            rw [show (if h : i < ys.length then Yuta.Typing.copies e.sig free ys[i] else false) = Yuta.Typing.copies e.sig free ys[i] by simp [l']]
            refine ih xs[i] _ _ ?_ z j ?_
            · have := List.sizeOf_lt_of_mem (List.getElem_mem l)
              simp only [Expr.fam.sizeOf_spec] at le; omega
            · simp only [Compute.settled,List.all_eq_true,List.mem_map,id_eq,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂] at st
              exact st _ (List.getElem_mem l')
          · contradiction
    | _ => rw [Yuta.Typing.copies] at h <;> first | (simp [unclaimed R.claims] at h) | (intros; contradiction)

/-! ## The checker's own answer -/

/-- The names of a column are distinct, so a name stands for one position. -/
def Distinct (e : Column) : Prop := (e.slots.map fun a => a.name).Nodup

theorem position {α : Type} (name : α → String) {es : List α} {a i} (v : (es.map name).Nodup) :
    ∀ n, (a,i) ∈ es.zipIdx n → (es.zipIdx n).find? (fun z => name z.1 == name a) = some (a,i) := by
  induction es with
  | nil => intro _ h; simp at h
  | cons b es ih =>
    intro n h
    rw [List.map_cons,List.nodup_cons] at v
    rw [List.zipIdx_cons] at h ⊢
    rcases List.mem_cons.mp h with e|h
    · cases e; simp
    · have old : a ∈ es := (List.mem_zipIdx h).2.2 ▸ List.getElem_mem _
      have ne : name b ≠ name a := fun e => v.1 (e ▸ List.mem_map_of_mem (f := name) old)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih v.2 _ h

section
variable {e : Column} {h : Ctx}

/-- Argument pricing uses only inversion of the empty and nonempty accounts. -/
theorem _root_.Yuta.Metatheory.PricedBy.args
    {allow : Bool → Expr → Uses → Prop} {spends : Expr → Uses → Prop}
    {accounts : List Grant → List Expr → Uses → Prop} {ms : List Grant} {xs : List Expr}
    (len : xs.length = ms.length) (ih : ∀ x ∈ xs, PricedBy allow spends x)
    (empty : ∀ {u}, accounts [] [] u → u = zero)
    (split : ∀ {b bs x xs w}, accounts (b::bs) (x::xs) w →
      ∃ u v, (b.consumes = true → spends x u) ∧ accounts bs xs v ∧ w = plus (times b.weight u) v) :
    (∃ u, actual false ms xs (fun x _ b => allow b x) u) ∧
    ∀ {u}, accounts ms xs u → ∃ w, actual true ms xs (fun x _ b => allow b x) w ∧ Within w u := by
  induction ms generalizing xs with
  | nil =>
    cases xs <;> simp at len
    exact ⟨⟨_,rfl⟩,fun s => by rw [empty s]; exact ⟨_,rfl,Usage.self _⟩⟩
  | cons b bs rec =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have here := ih _ (List.mem_cons_self ..)
      have rest := rec (by simpa using len) fun y m => ih y (List.mem_cons_of_mem _ m)
      constructor
      · obtain ⟨_,p⟩ := here.1
        obtain ⟨_,q⟩ := rest.1
        exact ⟨_,_,p,_,q,rfl⟩
      · intro w s
        obtain ⟨_,_,pay,more,rfl⟩ := split s
        obtain ⟨_,p,k⟩ := here.arg b pay
        obtain ⟨_,q,l⟩ := rest.2 more
        exact ⟨_,⟨_,p,_,q,rfl⟩,Usage.add k l⟩

theorem priceArgs {ms xs} (len : xs.length = ms.length) (ih : ∀ x ∈ xs, PricedBy (Allow e h) (Spends e h) x) :
    (∃ u, actual false ms xs (fun x _ b => Allow e h b x) u) ∧
    ∀ {u}, Actuals e h ms xs u → ∃ w, actual true ms xs (fun x _ b => Allow e h b x) w ∧ Within w u := by
  apply PricedBy.args len ih
  · intro u s; cases s; rfl
  · intros _ _ _ _ _ s; cases s with | cons a b => exact ⟨_,_,a,b,rfl⟩

theorem priceArms {n Ps k ps ps' m m' rs p bs bs'} (ms : Arms e.sig h n Ps k ps m (rs.zip (p.zip bs')))
    (lp : p.length = rs.length) (lb : bs.length = rs.length) (lb' : bs'.length = rs.length)
    (ih : ∀ x ∈ bs, PricedBy (Allow e h) (Spends e h) x) :
    (∃ qs, Yuta.Typing.arms n k ps' m' false rs p bs (fun x _ b => Allow e h b x) qs) ∧
    ∀ {qs}, Alternatives e h n k (rs.zip (p.zip bs)) qs →
      ∃ us, Yuta.Typing.arms n k ps' m' true rs p bs (fun x _ b => Allow e h b x) us ∧ Usage.Lighter (bills us) qs := by
  induction rs generalizing p bs bs' with
  | nil =>
    cases p <;> simp at lp
    cases bs <;> simp at lb
    exact ⟨⟨_,rfl⟩,fun s => by cases s; exact ⟨_,rfl,.nil⟩⟩
  | cons r rs rec =>
    obtain ⟨r,j⟩ := r
    cases p <;> simp at lp
    cases bs <;> simp at lb
    cases bs' <;> simp at lb'
    cases ms with
    | branch sc _ hd tl =>
      obtain ⟨s',sc,_⟩ := scopeTransport (qs' := ps') (m' := m') sc
      have here := ih _ (List.mem_cons_self ..)
      have rest := rec tl lp lb lb' fun y m => ih y (List.mem_cons_of_mem _ m)
      constructor
      · obtain ⟨_,p⟩ := here.1
        obtain ⟨_,q⟩ := rest.1
        rw [Yuta.Typing.arms,sc]
        exact ⟨_,_,rfl,_,p,_,q,rfl⟩
      · intro qs s
        cases s with
        | branch other pay more =>
          obtain ⟨_,p,k⟩ := here.2 pay
          obtain ⟨_,q,l⟩ := rest.2 more
          rw [Yuta.Typing.arms,sc]
          refine ⟨_,⟨_,rfl,_,p,_,q,rfl⟩,?_⟩
          rw [Yuta.Metatheory.sameRec (scopeOK other).2.2 (scopeOK sc).2.2 rfl]
          exact .cons k l

theorem typeHead (ok : Ready e.sig) (w : Formed e.sig h) {t a} (j : Types e.sig h t a) (u : TypeOf e.sig h a) :
    ∃ n, Head (Types e.sig) h t n ∧ Join a n := by
  obtain ⟨p,z⟩ := reaches (typeSN ok w u)
  exact ⟨_,⟨w,j.conv p.join,stableOfSettled z⟩,p.join⟩

theorem termNormal (ok : Ready e.sig) (w : Formed e.sig h) {a} (u : TypeOf e.sig h a) :
    ∃ n, Normal (Types e.sig) h a n ∧ Compute.settled n = true := by
  obtain ⟨p,z⟩ := reaches (typeSN ok w u)
  exact ⟨_,⟨w,u,p,stableOfSettled z⟩,z⟩

theorem stablePi {n k b a t} (j : Join (.pi k b a t) n) (st : StableForm n) : ∃ x y, n = .pi k b x y := by
  obtain ⟨_,l,r⟩ := j
  obtain ⟨x,y,eq,_,_⟩ := l.pi
  exact ⟨x,y,(st r).trans eq⟩
theorem stableSigma {n b c a t} (j : Join (.sigma b c a t) n) (st : StableForm n) : ∃ x y, n = .sigma b c x y := by
  obtain ⟨_,l,r⟩ := j
  obtain ⟨x,y,eq,_,_⟩ := l.sigma
  exact ⟨x,y,(st r).trans eq⟩
theorem stableFam {n k ix} (j : Join (.fam k ix) n) (st : StableForm n) : ∃ iy, n = .fam k iy ∧ Meet ix iy := by
  obtain ⟨_,l,r⟩ := j
  obtain ⟨y,eq,m⟩ := starFam l
  exact ⟨y,(st r).trans eq,m⟩

/-- A typed term has a type that is one. -/
theorem hasType (v : e.Ready) (w : Formed e.sig h) {t} (j : Has e.sig h (e.view.act t)) :
    ∃ a, Types e.sig h (e.view.act t) a ∧ TypeOf e.sig h a := by
  have r := Column.check v w t
  cases q : r.ans with
  | no bad => exact absurd (r.eq ▸ j) bad
  | yes a k u => exact ⟨a,r.eq ▸ k,u⟩

theorem slotOf (v : e.Ready) {k a} (j : Types e.sig h (e.view.act (.global k)) a) : ∃ s i, (s,i) ∈ e.slots.zipIdx ∧ s.name = k := by
  cases f : e.slot? k with
  | none =>
    rw [SigMap.act] at j
    simp only [Column.view,f,Option.bind_none,Option.getD_none] at j
    obtain ⟨_,o,_⟩ := j.origin
    cases o with | global x => cases (v.rest k f).symm.trans x
  | some s =>
    obtain ⟨i,l⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some f)
    exact ⟨s,i,List.mem_zipIdx_iff_getElem?.mpr l,eq_of_beq (List.find?_some (p := fun a : Slot => a.name == k) f)⟩
end

section
variable {d e : Column} {θ η : SigMap} {abs : String → Bool}

theorem Renames.share (R : Renames d e θ η abs) (v : e.Ready) {h a b} (w : Formed e.sig h)
    (u : TypeOf e.sig h (e.view.act (θ.act a)))
    (s : Yuta.Decision.Total.SharingEvidence (Yuta.Typing.copies d.sig (fun _ => false) · = true)
      ⟨b,d.view.act a⟩) : MayShare (Types e.sig) (Yuta.Typing.copies e.sig (fun _ => false) · = true) h ⟨b,e.view.act (θ.act a)⟩ := by
  unfold MayShare
  split
  · rename_i on
    obtain ⟨n,r,_,c⟩ := s (beq_iff_eq.mp on)
    obtain ⟨m,z,st⟩ := termNormal v.sig w u
    refine ⟨m,z,R.copies c ?_ st⟩
    have := SigMap.join R.sends.closed r.join
    rw [← R.over] at this
    exact this.symm.trans z.2.2.1.join
  · trivial

end

end Yuta.Typing
