import research.Parameters.Eliminate

/-! Every typed term lies in the meaning of its type, so it terminates. -/
namespace Param
open UK2 UK3 Expr

def Valid (T : Table) (H : Hole) (s : Sub) (g : Ctx) := ∀ (i : Nat) (b : Binder), g[i]? = some b →
  ∃ P, Means T H (run s (lift (i+1) b.ty)) P ∧ P (s i)

theorem Valid.snoc {T H s g a b x P} (v : Valid T H s g) (h : Means T H (run s a) P) (m : P x) :
    Valid T H (UK3.snoc s x) (⟨b,a⟩::g) := by
  intro i c e
  cases i with
  | zero => cases e; exact ⟨P,by rw [Nat.zero_add,snocLift]; exact h,m⟩
  | succ i =>
    obtain ⟨Q,q,n⟩ := v i c e
    refine ⟨Q,?_,n⟩
    rw [show lift (i+1+1) c.ty = lift 1 (lift (i+1) c.ty) from (lift_add _ _ _).symm,snocLift]
    exact q

/-- Whatever the parameters of a declared family are, its fields have meanings.
The type of a constant has a meaning, and a constant is in every meaning. -/
structure Adequate (d : Sig) (T : Table) : Prop where
  consts : ∀ key c, d.hole? key = some c → fixedAt 0 c.binding.ty = true ∧ ∃ P, Means T {} c.binding.ty P
  fams : ∀ key f, d.find key = some f → T.find key = some f ∧ key ≠ self ∧
  uniform f.params f.shape = true ∧ familyScoped key f.shape = true ∧
  ∀ H, Hole.Good H → ∀ ps, Args (Means T H) [] ((f.shape.indices.take f.params).map Binder.index) ps →
    Frame f.params (Small T) key f.shape ps

section
variable {T : Table} {H : Hole} (good : H.Good)
include good

theorem Level.open {l a P} (h : Level T l a) (p : Means T H a P) :
    SN a ∧ Candidate P ∧ ∀ m, l ≤ m → Interp T {} (Level T) (· < m) a P := by
  obtain ⟨s,Q,q,z⟩ := h.means (H := H)
  cases p.unique good q
  exact ⟨s,q.candidate good,z⟩

theorem Args.lower {I : Rel} (h : ∀ {A P}, I A P → Means T H A P)
    {seen bs xs} (a : Args (Means T H) seen bs xs) (t : TelOK I seen bs) : Args I seen bs xs := by
  induction a with
  | nil => exact .nil
  | cons a b _ ih =>
    obtain ⟨⟨Q,q⟩,t⟩ := t
    cases a.unique good (h q)
    exact .cons q b (ih (t _ _ q b))

theorem Args.fields {key : String} {f : Decl} {ps} (found : T.find key = some f) (ne : key ≠ self)
    (F : Frame f.params (Small T) key f.shape ps) {seen fs xs r}
    (a : Args (Means T H) seen (fs.map (Field.binding key)) xs)
    (t : RowOK (Small T) (Data f.params (Small T) key f.shape) (Fine f.params (Small T) f.shape ps) r seen fs) :
    Fields (Small T) (Data f.params (Small T) key f.shape) seen fs xs ∧
      Fine f.params (Small T) f.shape ps (r.map (UK2.subst (xs.reverse ++ seen))) := by
  induction fs generalizing seen xs with
  | nil => cases a; exact ⟨.nil,t⟩
  | cons x fs ih =>
    cases a with
    | cons a b c =>
      cases x with
      | stored v =>
        obtain ⟨⟨Q,q⟩,t⟩ := t
        cases a.unique good (Small.lift q)
        obtain ⟨l,m⟩ := ih c (t _ _ q b)
        exact ⟨.stored q b l,by simpa using m⟩
      | child m ix =>
        rename_i Q _ _
        have a' : Means T H (.fam key (ix.map (UK2.subst seen))) Q := by
          simpa only [Field.binding,UK2.subst,mapVars] using a
        cases a'.unique good (Shape.means good found ne smallTame (fun _ _ h => h.lift) ⟨ps,F,t.1⟩)
        obtain ⟨l,m⟩ := ih c (t.2 _ b)
        exact ⟨.child b l,by simpa using m⟩

theorem fundamental {d g t a} (ad : Adequate d T) (j : Types d g t a) :
    ∀ s, Valid T H s g → ∃ P, Means T H (run s a) P ∧ P (run s t) := by
  induction j using Types.rec
    (motive_2 := fun g seen bs xs _ => ∀ s, Valid T H s g →
      Args (Means T H) (seen.map (run s)) (tel (raises s seen.length) bs) (xs.map (run s)))
    (motive_3 := fun g _ Ps _ t b _ => ∀ s, Valid T H s g → Wrapped Ps.length (run s t) (run s b))
    (motive_4 := fun g n Ps key ps m cs _ => ps.length = n → Ps.length = n → (∀ z ∈ cs, scopedTel 0 (z.1.1.fields.map (Field.binding key)) = true ∧
        rowClosed z.1.1 = true ∧ n ≤ z.1.1.fields.length) → ∀ s, Valid T H s g →
      ∀ z ∈ cs, ∃ sc P b₀, branchScope n key (ps.map (run s)) z.1.1 z.2.1 (run s m) = .ok sc ∧
        Means T H (sc.expected key z.1.2 z.1.1 (run s m)) P ∧ P b₀ ∧ Wrapped n (run s z.2.2) b₀) with
  | var e => intro s v; rw [runVar]; exact v _ _ e
  | global e =>
    intro s _
    obtain ⟨fix,P,p⟩ := ad.consts _ _ e
    rw [show run s _ = _ from fixedRun fix s,runGlobal]
    exact ⟨P,p.mono (fun _ _ => ⟨trivial,rfl⟩) noneValid,(p.candidate noHole).expand rfl fun _ r => nomatch r⟩
  | univ =>
    rename_i l
    intro s _
    simp only [runUniv]
    exact ⟨_,.univ trivial,levelIff.mpr ⟨.intro _ fun _ r => (nomatch r),_,.univ (Nat.lt_succ_self l)⟩⟩
  | pi _ _ l r =>
    rename_i i _ u j _ _ _
    intro s v
    simp only [runUniv,runPi]
    obtain ⟨_,p,m⟩ := l s v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨sa,P,hP,up'⟩ := m.means
    have body : ∀ x, P x → Level T j (UK2.subst [x] (run (up s) u)) := by
      intro x hx
      obtain ⟨_,q,m⟩ := r (snoc s x) (v.snoc hP hx)
      rw [runUniv] at q
      cases q.ofUniv.1
      rw [snocUp]; exact m
    refine ⟨_,.univ trivial,levelIff.mpr ⟨SN.binder (.pi _ _) sa
      (reflectPlug (levelIff.mp (body _ ((hP.candidate good).var 0))).1) ?_,?_⟩⟩
    · intro _ _ _ r; cases r with
      | piL r => exact .inl ⟨_,rfl,r⟩
      | piR r => exact .inr ⟨_,rfl,r⟩
    · refine ⟨_,.pi (fun x Q => P x ∧ Interp T {} (Level T) (· < max i j) (UK2.subst [x] (run (up s) u)) Q)
        (up' _ (Nat.le_max_left _ _)) ?_ fun _ _ h => h.2⟩
      intro x hx
      obtain ⟨_,Q,_,z⟩ := (body x hx).means (H := H)
      exact ⟨Q,hx,z _ (Nat.le_max_right _ _)⟩
  | sigma _ _ l r =>
    rename_i i _ u j _ _ _
    intro s v
    simp only [runUniv,runSigma]
    obtain ⟨_,p,m⟩ := l s v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨sa,P,hP,up'⟩ := m.means
    have body : ∀ x, P x → Level T j (UK2.subst [x] (run (up s) u)) := by
      intro x hx
      obtain ⟨_,q,m⟩ := r (snoc s x) (v.snoc hP hx)
      rw [runUniv] at q
      cases q.ofUniv.1
      rw [snocUp]; exact m
    refine ⟨_,.univ trivial,levelIff.mpr ⟨SN.binder (.sigma _ _) sa
      (reflectPlug (levelIff.mp (body _ ((hP.candidate good).var 0))).1) ?_,?_⟩⟩
    · intro _ _ _ r; cases r with
      | sigmaL r => exact .inl ⟨_,rfl,r⟩
      | sigmaR r => exact .inr ⟨_,rfl,r⟩
    · refine ⟨_,.sigma (fun x Q => P x ∧ Interp T {} (Level T) (· < max i j) (UK2.subst [x] (run (up s) u)) Q)
        (up' _ (Nat.le_max_left _ _)) ?_ fun _ _ h => h.2⟩
      intro x hx
      obtain ⟨_,Q,_,z⟩ := (body x hx).means (H := H)
      exact ⟨Q,hx,z _ (Nat.le_max_right _ _)⟩
  | lam _ _ l r =>
    rename_i e u _ _ _
    intro s v
    simp only [runPi,runLam]
    obtain ⟨_,p,m⟩ := l s v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨sa,P,hP,_⟩ := m.means
    have body : ∀ x, P x → ∃ Q, Means T H (UK2.subst [x] (run (up s) u)) Q ∧
        Q (UK2.subst [x] (run (up s) e)) := by
      intro x hx
      obtain ⟨Q,q,m⟩ := r (snoc s x) (v.snoc hP hx)
      rw [snocUp,snocUp]; exact ⟨Q,q,m⟩
    refine ⟨_,.pi (fun x Q => P x ∧ Means T H (UK2.subst [x] (run (up s) u)) Q) hP
      (fun x hx => (body x hx).imp fun _ h => ⟨hx,h.1⟩) fun _ _ h => h.2,?_⟩
    rintro x hx Q ⟨_,q⟩
    obtain ⟨Q',q',n⟩ := body x hx
    cases q.unique good q'
    obtain ⟨_,q₀,n₀⟩ := body _ ((hP.candidate good).var 0)
    exact (q.candidate good).beta sa (reflectPlug ((q₀.candidate good).strong n₀))
      ((hP.candidate good).strong hx) n
  | app _ w _ l r =>
    intro s v
    obtain ⟨P,p,m⟩ := l s v
    have p' := p.join good (w.runBoth s)
    rw [runPi] at p'
    obtain ⟨P',R,a,t,q,rfl⟩ := p'.ofPi
    cases r s v with
    | cons x n _ =>
      simp only [List.map_nil,runEmpty,id_eq,onBinder,raises,List.length_nil] at x
      cases a.unique good x
      obtain ⟨Q,hQ⟩ := t _ n
      refine ⟨Q,?_,by rw [runApp]; exact m _ n _ hQ⟩
      rw [runSub]
      exact q _ _ hQ
  | pack _ w _ l r =>
    rename_i body _ _ _ _
    intro s v
    obtain ⟨_,p,m⟩ := l s v
    rw [runUniv] at p
    cases p.ofUniv.1
    obtain ⟨ss,P,hP,_⟩ := m.means
    refine ⟨P,hP,?_⟩
    have j := w.runBoth s
    have p' := hP.join good j
    rw [runSigma] at p' j
    obtain ⟨P',R,a,t,q,rfl⟩ := p'.ofSigma
    cases r s v with
    | cons x n rest =>
      cases rest with
      | cons y k _ =>
        simp only [List.map_nil,runEmpty,id_eq,onBinder,raises,List.length_nil] at x y
        cases a.unique good x
        rw [runPack]
        refine ⟨ss.triple ((x.candidate good).strong n) ((y.candidate good).strong k),?_⟩
        intro s' x' y' red
        obtain ⟨rs,rx,ry⟩ := red.packParts
        refine ⟨rs.star.join.symm.trans j,(x.candidate good).many n rx,fun Q hQ => ?_⟩
        have e : Join (UK2.subst [_] (run (up s) body)) (UK2.subst [x'] (run (up s) body)) :=
          rx.star.join.map (fun z => UK2.subst [z] (run (up s) body)) (fun h => (Par.same _).inst (.cons h .nil))
        cases y.agree good (q _ _ hQ) e
        exact (y.candidate good).many k ry
  | split _ w _ _ l r z =>
    rename_i x ty b c a u m lv e _ _ _
    intro s v
    obtain ⟨P,p,hx⟩ := l s v
    have motive : ∀ y, P y → Level T lv (UK2.subst [y] (run (up s) m)) := by
      intro y hy
      obtain ⟨_,q,n⟩ := r (snoc s y) (v.snoc p hy)
      rw [runUniv] at q
      cases q.ofUniv.1
      rw [snocUp]; exact n
    obtain ⟨_,Q,hQ,_⟩ := (motive _ hx).means
    refine ⟨Q,by rw [runSub]; exact hQ,?_⟩
    have p' := p.join good (w.runBoth s)
    rw [runSigma] at p'
    obtain ⟨P',R,ha,t,q,rfl⟩ := p'.ofSigma
    replace ha : Means T H _ P' := ha
    replace q : ∀ y Q, R y Q → Means T H _ Q := q
    have body : ∀ y z' Q, P' y → R y Q → Q z' → ∃ B,
        Means T H (UK2.subst [.pack (run s ty) y z'] (run (up s) m)) B ∧
          B (UK2.subst [z',y] (run (up (up s)) e)) := by
      intro y z' Q hy hQ hz
      have second := q _ _ hQ
      rw [snocUp] at second
      obtain ⟨B,hB,n⟩ := z (snoc (snoc s y) z') ((v.snoc ha hy).snoc second hz)
      rw [← snocTwo] at hB n
      rw [runExpose,unpack_expose] at hB
      exact ⟨B,hB,n⟩
    have cx := p.candidate good
    have v0 := (ha.candidate good).var 0
    obtain ⟨Q0,hQ0⟩ := t _ v0
    obtain ⟨B0,hB0,n0⟩ := body _ _ _ v0 hQ0 (((q _ _ hQ0).candidate good).var 0)
    rw [runSplit]
    refine (hQ.candidate good).split (cx.strong hx) (reflectPlug (levelIff.mp (motive _ (cx.var 0))).1)
      (reflectPlug ((hB0.candidate good).strong n0)) ?_
    intro s' y z' red
    obtain ⟨js,hy,hz⟩ := hx.2 _ _ _ red
    obtain ⟨Q1,hQ1⟩ := t _ hy
    obtain ⟨B,hB,n⟩ := body y z' Q1 hy hQ1 (hz _ hQ1)
    have jt : Join (run s ty) s' := by
      have := w.runBoth s
      rw [runSigma] at this
      exact this.trans js.symm
    have e1 : Join (.pack (run s ty) y z') (run s x) :=
      (jt.map (fun w => .pack w y z') (fun h => .pack h (.same _) (.same _))).trans red.star.join.symm
    have e2 := e1.map (fun w => UK2.subst [w] (run (up s) m)) (fun h => (Par.same _).inst (.cons h .nil))
    cases hB.agree good hQ e2
    exact n
  | fam found _ ih =>
    rename_i key f _ xs _
    intro s v
    obtain ⟨tf,ne,un,sc,ad⟩ := ad.fams _ _ found
    have h := ih s v
    simp only [familyScoped,Bool.and_eq_true] at sc
    have still : tel s (f.shape.indices.map Binder.index) = _ := fixedTel sc.1.2 s
    simp only [List.map_nil,List.length_nil,raises,still] at h
    have le := uniformLength un
    have whole := h
    rw [← List.take_append_drop f.params f.shape.indices,List.map_append] at h
    obtain ⟨a,b⟩ := Args.split h
    simp only [List.length_map,List.length_take,Nat.min_eq_left le,List.append_nil] at a b
    have F := ad H good _ a
    have i : Shape f.params (Small T) key f.shape (xs.map (run s)) :=
      ⟨_,F,.refl _,Args.lower good Small.lift b F.2.1⟩
    simp only [runUniv,runFam]
    exact ⟨_,.univ trivial,levelIff.mpr ⟨.family (whole.strong fun _ _ h => h.candidate good) _,_,(famSmall tf ne i).at 0⟩⟩
  | intro found tag args ih =>
    rename_i key f j row g xs
    intro s v
    obtain ⟨tf,ne,un,sc,ad⟩ := ad.fams _ _ found
    have mem := List.mem_of_getElem? tag
    have kept := uniformRow un mem
    have le := uniformLength un
    have h := ih s v
    simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at sc
    obtain ⟨closed,fieldTel⟩ := sc.2 row mem
    have still : tel s (row.fields.map (Field.binding key)) = _ := fixedTel fieldTel s
    simp only [List.map_nil,List.length_nil,raises,still] at h
    have whole := h
    have len : (xs.map (run s)).length = row.fields.length := by simpa using h.length
    rw [← List.take_append_drop f.params row.fields,List.map_append,kept.fields,List.map_map,
      show Field.binding key ∘ (fun a => Field.stored (Binder.index a)) = Binder.index from rfl] at h
    obtain ⟨a,b⟩ := Args.split h
    simp only [List.length_map,List.length_take,Nat.min_eq_left le,List.append_nil] at a b
    have F := ad H good _ a
    obtain ⟨fields,i⟩ := Args.fields good tf ne F b (F.2.2 row mem)
    rw [show ((xs.map (run s)).drop f.params).reverse ++ ((xs.map (run s)).take f.params).reverse = (xs.map (run s)).reverse by
      rw [← List.reverse_append,List.take_append_drop]] at i
    have eq : (row.result.map (UK2.subst xs.reverse)).map (run s) =
        row.result.map (UK2.subst (xs.map (run s)).reverse) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      rw [Function.comp_apply,runSub,List.length_reverse,show xs.length = row.fields.length by simpa using len,
        fixedRun (List.all_eq_true.mp closed _ ha),List.map_reverse]
    rw [runFam,runIntro,eq]
    refine ⟨_,Shape.means good tf ne smallTame (fun _ _ h => h.lift) ⟨_,F,i⟩,?_⟩
    refine Data.intro smallTame tag ?_ fields (.constructor (whole.strong fun _ _ h => h.candidate good) _ _)
    intro ys m
    have ly : ys.length = row.fields.length := by
      have : ∀ {xs ys}, Meet xs ys → xs.length = ys.length := by
        intro xs ys h; induction h <;> simp_all
      rw [← this m,len]
    rw [← List.map_take,kept.result,← ly,paramValues (by rw [ly]; exact kept.length le)]
    exact .refl _
  | elim found routes arms _ w len _ _ _ r wr l z =>
    rename_i key f g x ty ix m m₀ lv p bs _ _ _ _
    intro s v
    obtain ⟨tf,_,un,sc,_⟩ := ad.fams _ _ found
    have le := uniformLength un
    obtain ⟨P,px,hx⟩ := r s v
    have px' := px.join good (w.runBoth s)
    rw [runFam] at px'
    have ne : key ≠ self := (ad.fams _ _ found).2.1
    obtain ⟨f',I,ys,tf',tame,sub,near,⟨ps,F,fine⟩,rfl⟩ := px'.ofFam ne
    cases tf.symm.trans tf'
    have lps : (f.shape.indices.take f.params).length = f.params := by simp [le]
    have wm := wr s v
    rw [lps] at wm
    obtain ⟨Pm,tm,hm⟩ := l s v
    have fixed := motiveFixed sc le s lv
    rw [runSub,List.length_reverse,len,fixed,List.map_reverse,List.map_take] at tm
    have at_ : Meet ((ix.map (run s)).take f.params) ps := (near.take _).trans fine.1
    have hx' : Data f.params I key f.shape ys (run s x) := by rw [← dataStable near]; exact hx
    have mot := fun ix x (a : Fine f.params I f.shape ps ix) b =>
      motiveAt good tf ne tame sub F at_.symm wm le tm hm (ix := ix) (x := x) a b
    have sc' := sc
    simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at sc'
    have cs := z len lps (fun z hz => by
      have hr := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.of_mem_zip hz).1)
      exact ⟨(sc'.2 _ hr).2,(sc'.2 _ hr).1,(uniformRow un hr).length le⟩) s v
    have pick : ∀ j row b bits, f.shape.rows[j]? = some row → bs[j]? = some b → p[j]? = some bits →
        ((row,j),bits,b) ∈ f.shape.rows.zipIdx.zip (p.zip bs) := fun j row b bits h k n =>
      List.mem_of_getElem? (zipAt (i := j) (by simp [h]) (zipAt n k))
    obtain ⟨Q,q⟩ := mot _ _ fine hx'
    have q' : Means T H (apps (run s m) (ix.map (run s) ++ [run s x])) Q :=
      q.join good ((near.symm.append (.refl _)).apps _)
    rw [runApps,List.map_append,runElim]
    refine ⟨Q,q',?_⟩
    refine eliminate good tf ne tame sub F at_.symm mot le (wm.strong ((tm.candidate good).strong hm)) ?_ ?_
      (fun row m => uniformRow un m) ?_ hx' fine.1 Q q
    · intro b hb
      obtain ⟨b,inside,rfl⟩ := List.mem_map.mp hb
      obtain ⟨j,lt,e⟩ := List.getElem_of_mem inside
      have hj : j < f.shape.rows.length := by omega
      obtain ⟨_,_,_,_,q,n,w⟩ := cs _ (pick j _ b _ (List.getElem?_eq_getElem hj)
        (by rw [List.getElem?_eq_getElem lt,e]) (List.getElem?_eq_getElem (by omega : j < p.length)))
      exact w.strong ((q.candidate good).strong n)
    · intro j row b bits h k n
      rw [List.getElem?_map] at k
      obtain ⟨b,found,rfl⟩ := Option.map_eq_some_iff.mp k
      rw [← List.map_take]
      exact cs _ (pick j row b bits h found n)
    · intro row mem
      have := scopedDrop f.params 0 (sc'.2 row mem).2 (by simpa using (uniformRow un mem).length le)
      rw [Nat.zero_add,← List.map_drop] at this
      exact ⟨fieldsLocal this,(sc'.2 row mem).1⟩
  | conv _ c ih =>
    intro s v
    obtain ⟨P,p,m⟩ := ih s v
    exact ⟨P,p.join good (c.runBoth s),m⟩
  | nil => exact .nil
  | cons _ _ i k =>
    rename_i s v
    obtain ⟨P,p,m⟩ := i s v
    rw [runSub] at p
    exact .cons p m (k s v)
  | bare => exact .bare
  | under _ _ _ i k =>
    rename_i s v
    obtain ⟨P,p,m⟩ := i s v
    rw [runUniv] at p
    cases p.ofUniv.1
    rw [runLam,show UK3.run (up s) (lift 1 _) = _ from runLift s 1 _]
    exact .under (levelIff.mp m).1 (k s v)
  | empty => rename_i h; cases h
  | branch scope _ _ _ w i k =>
    rename_i len lps loc s v z h
    cases h with
    | head =>
      obtain ⟨a,b,c⟩ := loc _ (List.mem_cons_self ..)
      obtain ⟨sc,ok,eq⟩ := scopeRun a b len c scope s _
      obtain ⟨P,p,m⟩ := i s v
      rw [eq] at p
      exact ⟨sc,P,_,ok,p,m,lps ▸ w s v⟩
    | tail _ h => exact k len lps (fun x hx => loc x (List.mem_cons_of_mem _ hx)) s v z h
end
end Param
