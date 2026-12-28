import Yuta.Kernel.Parameters.Unfold
import Yuta.Kernel.M1.FamilyAudit
import Yuta.Kernel.UK3.ResourceSteps
import Yuta.Kernel.UK3.MorphismUses
import Yuta.Kernel.UK3.SigAction
import Yuta.Kernel.UK3.Judgment

/-! Linking renames the constants and the families of a part. What the checker
accepted before stays accepted: the types move by `Links`, the account moves by
`carry`, and `price` turns both back into the checker's own answer. -/
namespace Param
open UK2 UK3 Expr
open YutaUsage (Mode Fits)
open M1.Total (Rule yields found require fromSome viaPi_inv viaPair_inv actual StableForm stableOfSettled reaches nf Plans captureOf)

/-! ## Evidence for copying -/

def Shares (d : Column) (a : Expr) (b : Mode) : Prop :=
  (b == .pass .reuse || b == .pass .ghostReuse) = true →
    ∃ n, Star (d.view.act a) n ∧ StableForm n ∧ copies d.sig (fun _ => false) n = true

/-- Every binder of a term that asks for it has evidence. -/
inductive Evident (d : Column) : Expr → Prop where
  | univ : Evident d (.univ l)
  | var : Evident d (.var i)
  | global : Evident d (.global k)
  | pi : Shares d a b → Evident d a → Evident d t → Evident d (.pi k b a t)
  | lam : Shares d a b → Evident d a → Evident d t → Evident d (.lam k b a t)
  | sigma : Shares d a b → Shares d t c → Evident d a → Evident d t → Evident d (.sigma b c a t)
  | app : Evident d f → Evident d x → Evident d (.app f x)
  | pack : Evident d s → Evident d x → Evident d y → Evident d (.pack s x y)
  | split : Evident d x → Evident d m → Evident d t → Evident d (.split x m t)
  | fam : (∀ x ∈ xs, Evident d x) → Evident d (.fam k xs)
  | intro : (∀ x ∈ xs, Evident d x) → Evident d (.intro k j xs)
  | elim : Evident d m → (∀ x ∈ bs, Evident d x) → Evident d x → Evident d (.elim k p m bs x)

theorem sharesOf {d : Column} {g b a} (p : MayShare d.sig g ⟨b,d.view.act a⟩) : Shares d a b := by
  intro on
  unfold MayShare at p
  rw [ite_eq_left on] at p
  obtain ⟨n,⟨_,_,r,s⟩,c⟩ := p
  exact ⟨n,r,s,c⟩

section
variable {d : Column} {g : Ctx}

theorem actualEach {l ms xs u} (p : actual l ms xs (fun x _ b => Allow d g b x) u) :
    ∀ x ∈ xs, ∃ l' v, Allow d g l' x v := by
  induction ms generalizing xs u with
  | nil => cases xs with | nil => simp | cons => exact False.elim p
  | cons b ms ih =>
    cases xs with
    | nil => exact False.elim p
    | cons x xs =>
      obtain ⟨_,h,_,t,_⟩ := p
      intro y mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨_,_,h⟩
      · exact ih t y mem

theorem armsEach {n k ps m l rs p xs qs} (q : arms n k ps m l rs p xs (fun x _ b => Allow d g b x) qs) :
    ∀ x ∈ xs, ∃ l' v, Allow d g l' x v := by
  induction rs generalizing p xs qs with
  | nil => cases p <;> cases xs <;> first | exact False.elim q | simp
  | cons z rs ih =>
    obtain ⟨r,i⟩ := z
    cases p <;> cases xs <;> try exact False.elim q
    rw [arms] at q
    obtain ⟨_,_,_,h,_,t,_⟩ := q
    intro y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,_,h⟩
    · exact ih t y mem

theorem evidentOf {g l t u} (p : Allow d g l t u) : Evident d t := by
  cases t <;> rw [Allow] at p
  case univ => exact .univ
  case var => exact .var
  case global => exact .global
  case pi => obtain ⟨m,_,x,_,y,_⟩ := p; exact .pi (sharesOf m) (evidentOf x) (evidentOf y)
  case sigma =>
    obtain ⟨m,n,_,x,_,y,_⟩ := p
    exact .sigma (sharesOf m) (sharesOf n) (evidentOf x) (evidentOf y)
  case lam => obtain ⟨m,_,x,_,y,_⟩ := p; exact .lam (sharesOf m) (evidentOf x) (evidentOf y)
  case app => obtain ⟨_,_,_,_,_,_,x,_,y,_⟩ := viaPi_inv p; exact .app (evidentOf x) (evidentOf y)
  case pack =>
    obtain ⟨_,_,_,_,_,_,s,_,x,_,y,_⟩ := viaPair_inv p
    exact .pack (evidentOf s) (evidentOf x) (evidentOf y)
  case split =>
    obtain ⟨_,_,_,_,_,_,x,_,m,_,t,_⟩ := viaPair_inv p
    exact .split (evidentOf x) (evidentOf m) (evidentOf t)
  case fam =>
    obtain ⟨_,_,_,a,_⟩ := p
    exact .fam fun x mem => by obtain ⟨_,_,h⟩ := actualEach a x mem; exact evidentOf h
  case intro =>
    obtain ⟨_,_,_,_,a⟩ := p
    exact .intro fun x mem => by obtain ⟨_,_,h⟩ := actualEach a x mem; exact evidentOf h
  case elim =>
    obtain ⟨_,_,_,p⟩ := p
    obtain ⟨_,_,_,_,m,_,x,_,a,_⟩ := viaFam_inv p
    exact .elim (evidentOf m) (fun y mem => by obtain ⟨_,_,h⟩ := armsEach a y mem; exact evidentOf h) (evidentOf x)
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

theorem starVar {i t} (h : Star (.var i) t) : t = .var i := (Star.stable (allowGlobals := true) h (by rw [UK2.normal])).symm
theorem starUniv {i t} (h : Star (.univ i) t) : t = .univ i := (Star.stable (allowGlobals := true) h (by rw [UK2.normal])).symm

theorem starOf {a m} (j : Join a m) (s : UK2.normal true m = true) : Star a m := by
  obtain ⟨_,p,q⟩ := j
  exact Star.stable q s ▸ p

theorem meetAt {xs ys : List Expr} (h : Meet xs ys) : ∀ {i : Nat} {x : Expr}, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ Join x y := by
  induction h with
  | nil => intro i x e; simp at e
  | cons a _ ih =>
    intro i x e
    cases i with
    | zero => simp at e; subst e; exact ⟨_,rfl,a⟩
    | succ i => simpa using ih (by simpa using e)

theorem Renames.copies {d e θ η abs} (R : Renames d e θ η abs) : ∀ {t free m}, copies d.sig free t = true →
    Join (η.act t) m → UK2.normal true m = true → Param.copies e.sig free m = true := by
  suffices ∀ n t free m, sizeOf t ≤ n → Param.copies d.sig free t = true → Join (η.act t) m → UK2.normal true m = true →
    Param.copies e.sig free m = true from fun {t free m} => this _ t free m (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro t _ _ le; cases t <;> simp at le
  | succ n ih =>
    intro t free m le h p st
    have p := starOf p st
    cases t with
    | univ => rw [SigMap.act] at p; rw [starUniv p,Param.copies]
    | var i => rw [SigMap.act] at p; rw [starVar p]; rw [Param.copies] at h ⊢; exact h
    | pi k b a t =>
      cases k with
      | many => rw [SigMap.act] at p; obtain ⟨_,_,rfl,_,_⟩ := p.pi; rw [Param.copies]
      | once => rw [Param.copies] at h <;> first | (simp [claimed] at h; done) | (intros; rename_i q; cases q)
    | sigma b c a t =>
      rw [SigMap.act] at p
      obtain ⟨_,_,rfl,x,y⟩ := p.sigma
      simp only [Expr.sigma.sizeOf_spec] at le
      simp only [UK2.normal,Bool.and_eq_true] at st
      rw [Param.copies] at h ⊢
      simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
      exact ⟨h.1.imp_right fun h => ih a _ _ (by omega) h x.join st.1,h.2.imp_right fun h => ih t _ _ (by omega) h y.join st.2⟩
    | fam k xs =>
      rw [SigMap.act] at p
      obtain ⟨ys,rfl,meet⟩ := starFam p
      rw [Param.copies] at h ⊢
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
            rw [show (if h : i < ys.length then Param.copies e.sig free ys[i] else false) = Param.copies e.sig free ys[i] by simp [l']]
            refine ih xs[i] _ _ ?_ z j ?_
            · have := List.sizeOf_lt_of_mem (List.getElem_mem l)
              simp only [Expr.fam.sizeOf_spec] at le; omega
            · simp only [UK2.normal,List.all_eq_true,List.mem_map,id_eq,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂] at st
              exact st _ (List.getElem_mem l')
          · contradiction
    | _ => rw [Param.copies] at h <;> first | (simp [unclaimed R.claims] at h) | (intros; contradiction)

/-! ## The checker's own answer -/

/-- The names of a column are distinct, so a name stands for one position. -/
def Distinct (e : Column) : Prop := (e.slots.map fun a => a.name).Nodup

theorem position {es : List Slot} {a i} (v : (es.map fun a => a.name).Nodup) :
    ∀ n, (a,i) ∈ es.zipIdx n → (es.zipIdx n).find? (fun z => z.1.name == a.name) = some (a,i) := by
  induction es with
  | nil => intro _ h; simp at h
  | cons b es ih =>
    intro n h
    rw [List.map_cons,List.nodup_cons] at v
    rw [List.zipIdx_cons] at h ⊢
    rcases List.mem_cons.mp h with e|h
    · cases e; simp
    · have old : a ∈ es := (List.mem_zipIdx h).2.2 ▸ List.getElem_mem _
      have ne : b.name ≠ a.name := fun e => v.1 (e ▸ List.mem_map_of_mem (f := fun a : Slot => a.name) old)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih v.2 _ h

/-- The checker's own bill exists, and lies below every account. -/
def Priced (e : Column) (h : Ctx) (t : Expr) :=
  (∃ u, Allow e h false t u) ∧ ∀ {u}, Spends e h t u → ∃ w, Allow e h true t w ∧ Within w u

section
variable {e : Column} {h : Ctx}

theorem Priced.free {t} (all : ∀ live, Allow e h live t zero) (only : ∀ {u}, Spends e h t u → u = zero) : Priced e h t :=
  ⟨⟨_,all _⟩,fun s => by rw [only s]; exact ⟨_,all _,Usage.self _⟩⟩

theorem Priced.arg {x : Expr} {u} (p : Priced e h x) (b : Mode) (pay : b.consumes = true → Spends e h x u) :
    ∃ v, Allow e h (true && b.consumes) x v ∧ Within (times b.weight v) (times b.weight u) := by
  cases b with
  | index | copied =>
    obtain ⟨v,a⟩ := p.1
    refine ⟨v,a,?_⟩
    have z : ∀ w, times 0 w = zero := fun w => funext fun _ => YutaUsage.Rig.zm _
    change Within (times 0 _) (times 0 _)
    rw [z,z]; exact Usage.self _
  | pass =>
    obtain ⟨v,a,k⟩ := p.2 (pay rfl)
    exact ⟨v,a,Usage.scale _ k⟩

theorem Priced.args {ms xs} (len : xs.length = ms.length) (ih : ∀ x ∈ xs, Priced e h x) :
    (∃ u, actual false ms xs (fun x _ b => Allow e h b x) u) ∧
    ∀ {u}, Actuals e h ms xs u → ∃ w, actual true ms xs (fun x _ b => Allow e h b x) w ∧ Within w u := by
  induction ms generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨⟨_,rfl⟩,fun s => by cases s; exact ⟨_,rfl,Usage.self _⟩⟩
    | cons => simp at len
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
      · intro u s
        cases s with
        | cons pay more =>
          obtain ⟨_,p,k⟩ := here.arg b pay
          obtain ⟨_,q,l⟩ := rest.2 more
          exact ⟨_,⟨_,p,_,q,rfl⟩,Usage.add k l⟩

/-- Whether a branch can be laid out does not depend on the parameters or the motive. -/
theorem laidOut {key m m' fs bits} : ∀ {s s' t : Branch}, grow key m s fs bits = .ok t → ∃ t', grow key m' s' fs bits = .ok t' := by
  induction fs generalizing bits with
  | nil =>
    intro s s' t a
    cases bits with
    | nil => exact ⟨_,by rw [grow]⟩
    | cons => simp [grow,throw] at a
  | cons f fs ih =>
    intro s s' t a
    cases bits with
    | nil => simp [grow,throw] at a
    | cons z zs =>
      cases z with
      | false => rw [grow] at a ⊢; exact ih a
      | true =>
        cases f with
        | stored => rw [grow] at a; contradiction
        | child => rw [grow] at a ⊢; exact ih a

theorem scopeAny {n k ps ps' row bits m m' s} (a : branchScope n k ps row bits m = .ok s) :
    ∃ s', branchScope n k ps' row bits m' = .ok s' := by
  obtain ⟨x,y,z⟩ := scopeOK a
  obtain ⟨t,z⟩ := laidOut (s' := {originals := ps'.reverse}) (m' := m') z
  exact ⟨t,scopeOf x y z⟩

theorem Priced.arms {n Ps k ps ps' m m' rs p bs bs'} (ms : Arms e.sig h n Ps k ps m (rs.zip (p.zip bs')))
    (lp : p.length = rs.length) (lb : bs.length = rs.length) (lb' : bs'.length = rs.length) (ih : ∀ x ∈ bs, Priced e h x) :
    (∃ qs, Param.arms n k ps' m' false rs p bs (fun x _ b => Allow e h b x) qs) ∧
    ∀ {qs}, Alternatives e h n k (rs.zip (p.zip bs)) qs →
      ∃ us, Param.arms n k ps' m' true rs p bs (fun x _ b => Allow e h b x) us ∧ Usage.Lighter (bills us) qs := by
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
      obtain ⟨s',sc⟩ := scopeAny (ps' := ps') (m' := m') sc
      have here := ih _ (List.mem_cons_self ..)
      have rest := rec tl lp lb lb' fun y m => ih y (List.mem_cons_of_mem _ m)
      constructor
      · obtain ⟨_,p⟩ := here.1
        obtain ⟨_,q⟩ := rest.1
        rw [Param.arms,sc]
        exact ⟨_,_,rfl,_,p,_,q,rfl⟩
      · intro qs s
        cases s with
        | branch other pay more =>
          obtain ⟨_,p,k⟩ := here.2 pay
          obtain ⟨_,q,l⟩ := rest.2 more
          rw [Param.arms,sc]
          refine ⟨_,⟨_,rfl,_,p,_,q,rfl⟩,?_⟩
          rw [UK3.sameRec (scopeOK other).2.2 (scopeOK sc).2.2 rfl]
          exact .cons k l

theorem typeHead (ok : Ready e.sig) (w : Formed e.sig h) {t a} (j : Types e.sig h t a) (u : TypeOf e.sig h a) :
    ∃ n, Head e.sig h t n ∧ Join a n := by
  obtain ⟨p,z⟩ := reaches (typeSN ok w u)
  exact ⟨_,⟨w,j.conv p.join,stableOfSettled z⟩,p.join⟩

theorem termNormal (ok : Ready e.sig) (w : Formed e.sig h) {a} (u : TypeOf e.sig h a) :
    ∃ n, Normal e.sig h a n ∧ UK2.normal true n = true := by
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
theorem hasType (ok : Ready e.sig) (v : e.Ready) (w : Formed e.sig h) {t} (j : Has e.sig h (e.view.act t)) :
    ∃ a, Types e.sig h (e.view.act t) a ∧ TypeOf e.sig h a := by
  have r := walk v w t
  cases q : r.ans with
  | no bad => exact absurd (r.eq ▸ j) bad
  | yes a k u => exact ⟨a,r.eq ▸ k,u⟩

theorem slotOf (v : e.Ready) {k a} (j : Types e.sig h (e.view.act (.global k)) a) : ∃ s i, (s,i) ∈ e.slots.zipIdx ∧ s.name = k := by
  cases f : e.slot? k with
  | none =>
    rw [SigMap.act] at j
    simp only [Column.view,f,Option.bind_none,Option.getD_none] at j
    obtain ⟨_,x⟩ := declNeeds ⟨_,j⟩
    rw [v.rest k f] at x; contradiction
  | some s =>
    obtain ⟨i,l⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some f)
    exact ⟨s,i,List.mem_zipIdx_iff_getElem?.mpr l,eq_of_beq (List.find?_some (p := fun a : Slot => a.name == k) f)⟩
end

section
variable {d e : Column} {θ η : SigMap} {abs : String → Bool}

theorem Renames.share (R : Renames d e θ η abs) (v : e.Ready) {h a b} (w : Formed e.sig h)
    (u : TypeOf e.sig h (e.view.act (θ.act a))) (s : Shares d a b) : MayShare e.sig h ⟨b,e.view.act (θ.act a)⟩ := by
  unfold MayShare
  split
  · rename_i on
    obtain ⟨n,r,_,c⟩ := s on
    obtain ⟨m,z,st⟩ := termNormal v.sig w u
    refine ⟨m,z,R.copies c ?_ st⟩
    have := SigMap.join R.sends.closed r.join
    rw [← R.over] at this
    exact this.symm.trans z.2.2.1.join
  · trivial

end

end Param
