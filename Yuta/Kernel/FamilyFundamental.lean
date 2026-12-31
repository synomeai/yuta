import Yuta.Kernel.Induction
import Yuta.Kernel.EliminationCandidate

/-! Every typed term lies in the meaning of its type, so it terminates. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

abbrev Valid (T : Table) (H : Hole) := Logical.Unary (Means T H)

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

theorem Args.lower {I : ReadingOf Expr} (h : ∀ {A P}, I A P → Means T H A P)
    {seen bs xs} (a : Args (Means T H) seen bs xs) (t : TelOK I seen bs) : Args I seen bs xs :=
  Telescope.Args.lower a t (fun p q => Interp.unique good p (h q))

theorem Args.fields {key : String} {f : Decl} {ps} (found : T.find key = some f) (ne : key ≠ self)
    (F : Frame f.params (Small T) key f.shape ps) {seen fs xs r}
    (a : Args (Means T H) seen (fs.map (Field.binding key)) xs)
    (t : RowOK (Small T) (Data f.params (Small T) key f.shape) (Fine f.params (Small T) f.shape ps) r seen fs) :
    Fields (Small T) (Data f.params (Small T) key f.shape) seen fs xs ∧
      Fine f.params (Small T) f.shape ps (r.map (Yuta.Term.subst (xs.reverse ++ seen))) := by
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
        have a' : Means T H (.fam key (ix.map (Yuta.Term.subst seen))) Q := by
          simpa only [Field.binding,Yuta.Term.subst,mapVars] using a
        cases a'.unique good (Shape.means found ne smallTame (fun _ _ h => h.lift) ⟨ps,F,t.1⟩)
        obtain ⟨l,m⟩ := ih c (t.2 _ b)
        exact ⟨.child b l,by simpa using m⟩

theorem fundamentalMany {ι : Type} {d g t a} (ad : Adequate d T) (j : Types d g t a) :
    Logical.Preserves (ι := ι) (Logical.product (Means T H)) g t a := by
  apply Logical.componentwise
  induction j using Types.induct
    (motive_2 := fun g seen bs xs _ => ∀ s, Valid T H s g →
      Args (Means T H) (seen.map (run s)) (tel (raises s seen.length) bs) (xs.map (run s)))
    (motive_3 := fun g n Ps key ps m cs _ => ps.length = n → Ps.length = n → (∀ z ∈ cs, scopedTel 0 (z.1.1.fields.map (Field.binding key)) = true ∧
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
    intro s v
    rw [runUniv,runPi]
    exact ⟨_,.univ trivial,(Logical.formation (Level.means (T := T) (H := H)) (Means.candidate good) l r v).1 _⟩
  | sigma _ _ l r =>
    intro s v
    rw [runUniv,runSigma]
    exact ⟨_,.univ trivial,(Logical.formation (Level.means (T := T) (H := H)) (Means.candidate good) l r v).2 _⟩
  | lam _ _ l r => exact Logical.abstraction (Level.means (T := T) (H := H)) (meansTame good) l r
  | app _ w _ l r => exact Logical.application (meansTame good) w l r
  | pack _ w _ l r => exact Logical.pair (Level.means (T := T) (H := H)) (meansTame good) w l r
  | split _ w _ _ l r z => exact Logical.unpack (Level.means (T := T) (H := H)) (meansTame good) w l r z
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
    have eq : (row.result.map (Yuta.Term.subst xs.reverse)).map (run s) =
        row.result.map (Yuta.Term.subst (xs.map (run s)).reverse) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      rw [Function.comp_apply,runSub,List.length_reverse,show xs.length = row.fields.length by simpa using len,
        fixedRun (List.all_eq_true.mp closed _ ha),List.map_reverse]
    rw [runFam,runIntro,eq]
    refine ⟨_,Shape.means tf ne smallTame (fun _ _ h => h.lift) ⟨_,F,i⟩,?_⟩
    refine Data.intro smallTame tag ?_ fields (.constructor (whole.strong fun _ _ h => h.candidate good) _ _)
    intro ys m
    have ly : ys.length = row.fields.length := m.size.symm.trans len
    rw [← List.map_take,kept.result,← ly,paramValues (by rw [ly]; exact kept.length le)]
    exact .refl _
  | elim found routes arms _ w len i _ _ r l z =>
    rename_i key f g x ty ix m lv p bs _ _ _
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
    obtain ⟨Pm,tm,hm⟩ := l s v
    rw [runGiven] at tm
    obtain ⟨m₀,Pm,tm,hm,wm⟩ := unveil good (by rw [typesLength,lps]) (by simpa using len) (i.run s) tm hm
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
    obtain ⟨Q,q⟩ := mot _ _ fine hx'
    have q' : Means T H (apps (run s m) (ix.map (run s) ++ [run s x])) Q :=
      q.join good ((near.symm.append (.refl _)).apps _)
    rw [runApps,List.map_append,runElim]
    refine ⟨Q,q',?_⟩
    refine eliminate good tf ne tame sub F at_.symm mot le (wm.strong ((tm.candidate good).strong hm)) ?_ ?_
      (fun row m => uniformRow un m) ?_ hx' fine.1 Q q
    · intro b hb
      obtain ⟨b,inside,rfl⟩ := List.mem_map.mp hb
      obtain ⟨c,hc,rfl⟩ := caseOfArm routes arms inside
      obtain ⟨_,_,_,_,q,n,w⟩ := cs c hc
      exact w.strong ((q.candidate good).strong n)
    · intro j row b bits h k n
      rw [List.getElem?_map] at k
      obtain ⟨b,found,rfl⟩ := Option.map_eq_some_iff.mp k
      rw [← List.map_take]
      exact cs _ (caseMember h found n)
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
  | empty => rename_i h; cases h
  | branch scope w _ _ i k =>
    rename_i len lps loc s v z h
    cases h with
    | head =>
      obtain ⟨a,b,c⟩ := loc _ (List.mem_cons_self ..)
      obtain ⟨sc,ok,eq⟩ := scopeRun a b len c scope s _
      obtain ⟨P,p,m⟩ := i s v
      rw [runGiven,eq] at p
      obtain ⟨b₀,Q,q,h,w⟩ := unveil good (by rw [typesLength,lps]) (by simpa using len) (w.run s) p m
      exact ⟨sc,Q,b₀,ok,q,h,w⟩
    | tail _ h => exact k len lps (fun x hx => loc x (List.mem_cons_of_mem _ hx)) s v z h

theorem fundamental {d g t a} (ad : Adequate d T) (j : Types d g t a) :
    ∀ s, Valid T H s g → ∃ P, Means T H (run s a) P ∧ P (run s t) :=
  Logical.atUnit (fundamentalMany good ad j)
end
end Yuta.Typing
