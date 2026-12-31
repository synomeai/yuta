import Yuta.Surface.Facts

/-! What the tables of declarations give to the second reading: the binders of
families and constructors, their members, and the equality families. -/
namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open _root_.Yuta.Typing (Sig Declared Decl)
open Yuta.Admission.Moves (SameTypes Even El Ty Vals Shut Ev Tells First indicesFrom indicesFromTell indicesAt fieldsAt resultAt indicesTell fieldsTell)

theorem AreVals.append {s : Sig} {Q : SigMap → Prop} {L : String → Prop} {seen bs cs xs ys} (h : AreVals s Q L seen bs xs) (k : AreVals s Q L (xs.reverse ++ seen) cs ys) :
    AreVals s Q L seen (bs ++ cs) (xs ++ ys) :=
  ⟨h.live.append k.live,fun θ q => by
    rw [List.map_append,List.map_append]
    exact (h.mean θ q).append (by simpa using k.mean θ q)⟩
theorem AreVals.length {s : Sig} {Q : SigMap → Prop} {L : String → Prop} {seen bs xs θ} (h : AreVals s Q L seen bs xs) (q : Q θ) : xs.length = bs.length := by
  simpa using (h.mean θ q).length

variable {s : Sig} (D : Declared s) (full : s.holes = []) {P : SigMap → Prop} {L : String → Prop} {v : View} {c : Case} (m : Made L v c)
variable {k : String} {b : Bool} {f : Family} (at_ : c.env.families.lookup k = some (b,f))

theorem actFam (θ : SigMap) (k ix) : θ.act (.fam k ix) = .fam (θ.fam k).name ((θ.fam k).args ++ ix.map θ.act) := by rw [SigMap.act]
theorem actIntro (θ : SigMap) (k j ix) : θ.act (.intro k j ix) = .intro (θ.fam k).name j ((θ.fam k).args ++ ix.map θ.act) := by rw [SigMap.act]

include D full m at_
theorem famTele : IsTele s (Now s P L v c) L [] (f.indices.map Binder.index) := by
  refine ⟨trivial,(m.known.tables k b f at_).1.mono m.plain,fun θ q => ?_⟩
  obtain ⟨g,S⟩ := q.2.right.tables k b f at_
  exact (indicesFromTell D full S.found S.front).retype S.indices
omit m in
theorem famIs {ix} (h : AreVals s (Now s P L v c) L [] (f.indices.map Binder.index) ix) : IsTy s (Now s P L v c) L (.fam k ix) := by
  refine ⟨h.live,fun θ q => ?_⟩
  obtain ⟨g,S⟩ := q.2.right.tables k b f at_
  rw [actFam]
  exact Ty.famFrom D full S.found S.front ((h.mean θ q).retype S.indices.symm)
omit m in
theorem famOf {ix} (h : IsTy s (Now s P L v c) L (.fam k ix)) : AreVals s (Now s P L v c) L [] (f.indices.map Binder.index) ix := by
  refine ⟨h.live,fun θ q => ?_⟩
  obtain ⟨g,S⟩ := q.2.right.tables k b f at_
  exact (Ty.ofFamFrom D full S.found S.front (actFam θ k ix ▸ h.mean θ q)).retype S.indices

section
variable (shown : ¬ Hidden v k) {j : Nat} {row : Row} (tag : f.rows[j]? = some row)
include shown tag
theorem rowTele : IsTele s (Now s P L v c) L [] (row.fields.map (Field.binding k)) := by
  refine ⟨trivial,((m.known.tables k b f at_).2 row (List.mem_of_getElem? tag)).1.mono m.plain,fun θ q => ?_⟩
  obtain ⟨g,S⟩ := q.2.right.tables k b f at_
  obtain ⟨r,tag,fe,_⟩ := S.tag shown tag
  exact (fieldsTell D full S.found (S.first shown) tag).retype fe
theorem rowIs {xs} (h : AreVals s (Now s P L v c) L [] (row.fields.map (Field.binding k)) xs) (size : xs.length = row.fields.length) :
    Is s (Now s P L v c) L (.intro k j xs) (.fam k (row.result.map (Yuta.Term.subst xs.reverse))) := by
  refine ⟨h.live,.of fun t i => ?_,fun θ q => ?_⟩
  · obtain ⟨t,i',rfl⟩ := List.mem_map.mp i
    refine liveSub ?_ h.live.reverse
    rw [List.length_reverse,size]
    exact (((m.known.tables k b f at_).2 row (List.mem_of_getElem? tag)).2.mem i').mono m.plain
  · obtain ⟨g,S⟩ := q.2.right.tables k b f at_
    obtain ⟨r,tag,fe,re⟩ := S.tag shown tag
    have := El.introAt D full S.found (S.first shown) tag ((h.mean θ q).retype fe.symm)
    have this := this.conv (.results re _)
    have e : (row.result.map (Yuta.Term.subst xs.reverse)).map θ.act = (row.result.map θ.act).map (Yuta.Term.subst (xs.map θ.act).reverse) := by
      simp only [List.map_map]
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply,SigMap.actSub (Now.closes θ q).steady,List.map_reverse]
    rw [actIntro,actFam,e]; exact this
omit m in
theorem fieldsOf {k' ix xs} (h : Is s (Now s P L v c) L (.intro k' j xs) (.fam k ix)) : AreVals s (Now s P L v c) L [] (row.fields.map (Field.binding k)) xs := by
  refine ⟨h.live,fun θ q => ?_⟩
  obtain ⟨g,S⟩ := q.2.right.tables k b f at_
  have each : ∀ {xs : List Expr}, Ins L 0 xs → ∀ x ∈ xs.map θ.act, Shut x := fun l x i => by
    obtain ⟨x,i',rfl⟩ := List.mem_map.mp i; exact q.2.shut (l.mem i')
  obtain ⟨r,tag₁,fe,_⟩ := S.tag shown tag
  have h' := h.mean θ q
  rw [actIntro,actFam] at h'
  have shut_ := q.2.shut (t := .intro k' j xs) h.live
  rw [actIntro] at shut_
  have front : (θ.fam k').name = (θ.fam k).name := by
    obtain ⟨_,_,_,_,_,e,_⟩ := h'.dataAt D full S.found (S.first shown) shut_ (each h.type)
    simp only [Ev,Yuta.Admission.Many.erase] at e
    exact e.ofIntro.1
  obtain ⟨_,r',tag₂,w⟩ := El.fieldsAt D full S.found (S.first shown) h' ((Now.closes θ q).alike _ _ front) shut_ (each h.type)
  cases tag₁.symm.trans tag₂
  exact w.retype fe
end

omit D full at_ in
/-- A type with a known constructor is not hidden. -/
theorem instShown {i : Inst} (h : i ∈ v.w.insts) (some_ : i.ctors ≠ []) : ¬ Hidden v i.family := by
  rintro ⟨j,mj,e,o⟩
  exact some_ (m.known.hidden i h ((m.known.hidden j mj o).2 i h e.symm)).1

omit at_ in
/-- What is fixed of an instance, and the indices that are left. -/
theorem instVals {i : Inst} (h : i ∈ v.w.insts) (at_ : c.env.families.lookup i.family = some (b,f)) :
    AreVals s (Now s P L v c) L [] ((f.indices.take i.sort.length).map Binder.index) i.sort ∧
      IsTele s (Now s P L v c) L i.sort.reverse ((f.indices.drop i.sort.length).map Binder.index) := by
  obtain ⟨live,len⟩ := m.known.insts i h b f at_
  have vals : AreVals s (Now s P L v c) L [] ((f.indices.take i.sort.length).map Binder.index) i.sort := by
    refine ⟨live.mono m.plain,fun θ q => ?_⟩
    have := q.2.right.insts i h b f at_
    rwa [List.map_map]
  have whole := famTele D full (P := P) m at_
  refine ⟨vals,vals.live.reverse,?_,fun θ q => ?_⟩
  · have : ∀ {bs cs n}, Tele L n (bs ++ cs) → Tele L (n+bs.length) cs := by
      intro bs
      induction bs with
      | nil => exact fun h => h
      | cons b bs ih => intro cs n h; have := ih h.2; rwa [List.length_cons,show n+(bs.length+1) = n+1+bs.length by omega]
    have := this (bs := (f.indices.take i.sort.length).map Binder.index) (cs := (f.indices.drop i.sort.length).map Binder.index) (n := 0)
      (by rw [← List.map_append,List.take_append_drop]; exact whole.tele)
    simpa [Nat.min_eq_left len] using this
  · have h1 := whole.mean θ q
    rw [← List.take_append_drop i.sort.length f.indices,List.map_append,List.map_append] at h1
    have := h1.rest (vals.mean θ q)
    simpa using this

/-! ### Equality -/

omit D full in
theorem eqShown (e : isEq k = true) : ¬ Hidden v k := fun ⟨i,mi,e',_⟩ => (m.known.equal k b _ at_ e).1 i mi e'
omit D full in
/-- An equality family is known to the kernel as what it is. -/
theorem eqAt (e : isEq k = true) : ∃ types last, ∀ θ, Now s P L v c θ → ∃ g, Stands θ s v k (equalityShape (types ++ [last]) last) g := by
  obtain ⟨_,types,ne,h⟩ := m.known.equal k b f at_ e
  obtain ⟨types,last,rfl⟩ : ∃ xs x, types = xs ++ [x] := by
    rcases List.eq_nil_or_concat types with rfl | ⟨xs,x,rfl⟩
    · exact (ne rfl).elim
    · exact ⟨xs,x,by simp⟩
  have h : f = equalityShape (types ++ [last]) last := by simpa using h
  subst h
  exact ⟨types,last,fun θ q => q.2.right.tables k b _ at_⟩

theorem eqRefl (e : isEq k = true) {ix x} (h : IsTy s (Now s P L v c) L (.fam k (ix ++ [x,x]))) :
    Is s (Now s P L v c) L (.intro k 0 (ix ++ [x])) (.fam k (ix ++ [x,x])) := by
  have l := insAll.mp h.live
  refine ⟨.of fun y i => l y (by simp at i ⊢; exact i),h.live,fun θ q => ?_⟩
  obtain ⟨types,last,w⟩ := eqAt (s := s) (P := P) m at_ e
  obtain ⟨g,S⟩ := w θ q
  have j := h.mean θ q
  rw [actFam,List.map_append] at j ⊢
  rw [actIntro,List.map_append]
  exact equalRefl D full (eqShown m at_ e) S j

theorem eqSays (e : isEq k = true) {ix x y t} (h : Is s (Now s P L v c) L t (.fam k (ix ++ [x,y]))) : ∀ θ, Now s P L v c θ → Agree θ x y := by
  intro θ q
  obtain ⟨types,last,w⟩ := eqAt (s := s) (P := P) m at_ e
  obtain ⟨g,S⟩ := w θ q
  have j := h.mean θ q
  rw [actFam,List.map_append] at j
  refine equalSays D full (eqShown m at_ e) S j (q.2.shut h.live) fun z i => ?_
  have i : z ∈ (ix ++ [x,y]).map θ.act := by simpa using i
  obtain ⟨z,i',rfl⟩ := List.mem_map.mp i
  exact q.2.shut (Ins.mem h.type i')

omit at_ in
/-- What `equalityAt` finds: at two members of `a` it is a type. -/
theorem equalityIs {p : Pos} {a : Expr} (h : IsTy s (Now s P L v c) L a) : ∀ {r d}, equalityAt p a v c = .ok (r,d) → d = c ∧ isEq r.1 = true ∧
    (∃ p, c.env.families.lookup r.1 = some p) ∧ ∀ x y, Is s (Now s P L v c) L x a → Is s (Now s P L v c) L y a → IsTy s (Now s P L v c) L (.fam r.1 (r.2 ++ [x,y])) := by
  intro r d q
  unfold equalityAt at q
  obtain ⟨⟨ix,types⟩,c',p₂,q⟩ := runBind.mp q
  have found : c' = c ∧ ∃ ts last, types = ts ++ [last] ∧ Ins L 0 ix ∧ ∀ θ, Now s P L v c θ → Vals s.fams [] ((ts.map Binder.index).map θ.binder) (ix.map θ.act) ∧
      Yuta.Term.subst (ix.map θ.act).reverse (θ.act last) = θ.act a := by
    have single : ∃ ts last, [a] = ts ++ [last] ∧ Ins L 0 [] ∧ ∀ θ, Now s P L v c θ → Vals s.fams [] ((ts.map Binder.index).map θ.binder) (([] : List Expr).map θ.act) ∧
      Yuta.Term.subst (([] : List Expr).map θ.act).reverse (θ.act last) = θ.act a := ⟨[],a,rfl,trivial,fun θ _ => ⟨trivial,congrFun Yuta.Metatheory.runEmpty _⟩⟩
    unfold rowOf at p₂
    split at p₂
    · rename_i k ix'
      split at p₂
      · cases p₂; exact ⟨rfl,single⟩
      · obtain ⟨_,_,p₄,p₅⟩ := runBind.mp p₂; cases p₄
        obtain ⟨f,_,p₃,p₆⟩ := runBind.mp p₅
        obtain ⟨p₃,rfl⟩ := runOfE p₃
        cases p₆
        obtain ⟨b,at_⟩ := familyOf p₃
        have w := famOf D full at_ h
        refine ⟨rfl,_,_,rfl,h.live,fun θ q => ⟨w.mean θ q,?_⟩⟩
        rw [actFam,actFam,← runPlug,runFam,List.map_append,(Now.closes θ q).argsRun,List.map_map]
        congr 2
        refine List.ext_getElem (by simp) fun i a b => ?_
        simp only [List.getElem_map,List.getElem_reverse,List.getElem_range,List.length_range,Function.comp_apply,SigMap.act,List.length_map,runVar]
        simp only [List.length_map] at b
        simp only [plug,List.length_map,List.length_reverse]
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp only [Option.getD_some,List.getElem_reverse,List.getElem_map,List.length_map]
        congr 2; omega
    · cases p₂; exact ⟨rfl,single⟩
  obtain ⟨rfl,ts,last,rfl,li,w⟩ := found
  dsimp only at q
  obtain ⟨_,_,p₁,q⟩ := runBind.mp q; cases p₁
  generalize e : List.find? _ _ = r' at q
  rcases r' with _ | ⟨k,b,g⟩
  · cases q
  · cases q
    have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some e)
    have e := List.find?_some e
    simp only [Bool.and_eq_true,List.getLast?_concat,Option.getD_some] at e
    have at_ := m.known.once _ mem
    refine ⟨rfl,e.1,⟨_,at_⟩,fun x y ix iy => ⟨li.append ⟨ix.live,iy.live,trivial⟩,fun θ q => ?_⟩⟩
    obtain ⟨g',S⟩ := q.2.right.tables k b g at_
    rw [eq_of_beq e.2] at S
    have := equalForm D full (Now.closes θ q) S (w θ q).1 (w θ q).2 (ix.mean θ q) (iy.mean θ q)
    rw [actFam,List.map_append]; exact this
end Surface.Reread
