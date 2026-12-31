import Yuta.Kernel.FamilyFundamental
import Yuta.Kernel.Registered

/-! Declared families have meanings at every choice of parameters, and types of
constants have one, so typed terms terminate over any column, also when it
still has constants without a body. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

theorem Table.findCons {d : Table} {f : Decl} {k g} (h : Table.find (f::d) k = some g) :
    (f.name = k ∧ g = f) ∨ (f.name ≠ k ∧ d.find k = some g) := by
  unfold Table.find at h
  rw [List.find?_cons] at h
  split at h
  · rename_i e; exact .inl ⟨eq_of_beq e,(Option.some.inj h).symm⟩
  · rename_i e; exact .inr ⟨fun x => by simp [x] at e,h⟩

section
variable {d : Sig} {T : Table} {H : Hole} (good : H.Good) (ad : Adequate d T)
include good ad

theorem smallOf {g a seen} (j : Types d g a (.univ 0)) (v : Valid T H (plug seen) g) :
    ∃ Q, Small T (Yuta.Term.subst seen a) Q := by
  obtain ⟨_,p,m⟩ := fundamental good ad j _ v
  rw [runUniv] at p
  cases p.ofUniv.1
  obtain ⟨_,Q,q⟩ := levelIff.mp m
  rw [runPlug] at q
  exact ⟨Q,q⟩

theorem indexOK {as g seen} (t : IndexTypes d g as) (v : Valid T H (plug seen) g) :
    TelOK (Small T) seen (as.map Binder.index) := by
  induction as generalizing g seen with
  | nil => trivial
  | cons a as ih =>
    refine ⟨smallOf good ad t.1 v,fun Q x q hx => ih t.2 ?_⟩
    rw [← plugSnoc]
    exact v.snoc (by rw [runPlug]; exact q.lift) hx

theorem instArgs {g seen bs xs} (j : Insts d g seen bs xs) (s : Sub) (v : Valid T H s g) :
    Args (Means T H) (seen.map (run s)) (tel (raises s seen.length) bs) (xs.map (run s)) := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons b bs ih =>
    cases j with
    | cons a k =>
      obtain ⟨P,p,m⟩ := fundamental good ad a s v
      rw [runSub] at p
      exact .cons p m (ih k)

/-- The parameters of a family are values of the types it declares. -/
theorem paramContext {as g seen xs} (t : ParamTypes d g as) (v : Valid T H (plug seen) g)
    {K : Hole} (gk : K.Good) (a : Args (Means T K) seen (as.map Binder.index) xs) :
    Valid T H (plug (xs.reverse ++ seen)) ((as.map Binder.index).reverse ++ g) := by
  induction as generalizing g seen xs with
  | nil => cases a; exact v
  | cons a as ih =>
    cases a with
    | @cons _ _ Q x _ xs q hx r =>
      obtain ⟨⟨l,ty⟩,t⟩ := t
      obtain ⟨_,p,m⟩ := fundamental good ad ty _ v
      rw [runUniv] at p
      cases p.ofUniv.1
      -- A declared type never speaks of the hole, so both readings are one.
      obtain ⟨_,P,q₁,q₂⟩ := levelIff.mp m |>.2.elim fun P h =>
        (⟨trivial,P,h.mono (K := H) (fun _ _ => ⟨trivial,rfl⟩) noneValid,h.mono (K := K) (fun _ _ => ⟨trivial,rfl⟩) noneValid⟩ :
          ∃ _ : True, ∃ P, Means T H _ P ∧ Means T K _ P)
      rw [runPlug] at q₂
      cases q.unique gk q₂
      have next := v.snoc (b := .index) q₁ hx
      rw [plugSnoc] at next
      have := ih t next r
      simpa using this
end

/-- The family being declared, as its own fields see it. -/
def childHole (T : Table) (f : Decl) (ps : List Expr) : Hole :=
  ⟨Fine f.params (Small T) f.shape ps,Data f.params (Small T) f.name f.shape⟩

theorem childGood (T f ps) : (childHole T f ps).Good :=
  ⟨fun _ => dataCandidate _,dataStable,fun h p => h.move smallTame (.refl _) p⟩

theorem uniformChildren {n k : Nat} {fs : List Field} (h : uniformFields n k fs = true) : ∀ i m ix, fs[i]? = some (.child m ix) →
    ix.take n = paramVars n (k+i) := by
  induction fs generalizing k with
  | nil => simp
  | cons x fs ih =>
    intro i m ix e
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at e
      subst e
      simp only [uniformFields,Bool.and_eq_true,beq_iff_eq] at h
      exact h.1
    | succ i =>
      have h' : uniformFields n (k+1) fs = true := by
        cases x <;> simp only [uniformFields,Bool.and_eq_true] at h
        · exact h
        · exact h.2
      rw [ih h' i m ix (by simpa using e),show k+1+i = k+(i+1) by omega]

section
variable {d : Sig} {T : Table} (ad : Adequate d T) {f : Decl} {ps : List Expr}
  (len : ps.length = f.params) (le : f.params ≤ f.shape.indices.length)
  (closed : scopedTel 0 (f.shape.indices.map Binder.index) = true)
  (tele : TelOK (Small T) ps.reverse ((f.shape.indices.drop f.params).map Binder.index))
include ad len le closed tele

/-- Typed index lists whose parameters are untouched are good index lists. -/
theorem fineOf {g own zs} (j : Insts d g [] (f.shape.indices.map Binder.index) zs)
    (v : Valid T (childHole T f ps) (plug (own ++ ps.reverse)) g) (keep : zs.take f.params = paramVars f.params own.length) :
    Fine f.params (Small T) f.shape ps (zs.map (Yuta.Term.subst (own ++ ps.reverse))) := by
  have a := instArgs (childGood T f ps) ad j _ v
  have still : tel (plug (own ++ ps.reverse)) (f.shape.indices.map Binder.index) = _ := fixedTel closed _
  simp only [List.map_nil,List.length_nil,raises,still,runPlug] at a
  rw [← List.take_append_drop f.params f.shape.indices,List.map_append] at a
  have b := (Args.split a).2
  simp only [List.length_map,List.length_take,Nat.min_eq_left le,List.append_nil] at b
  have here : (zs.map (Yuta.Term.subst (own ++ ps.reverse))).take f.params = ps := by
    rw [← List.map_take,keep]
    have := paramValues (n := f.params) (xs := ps ++ own.reverse) (by simp; omega)
    simp only [List.length_append,List.length_reverse,len,List.reverse_append,List.reverse_reverse,Nat.add_sub_cancel_left] at this
    rw [this,← len,List.take_left]
  rw [here] at b
  exact ⟨by rw [here]; exact .refl _,Args.lower (childGood T f ps) Small.lift b tele⟩

theorem rowsOK {res} : ∀ {fs g own}, RowTypes d f.shape.indices res g fs → uniformFields f.params own.length fs = true →
    res.take f.params = paramVars f.params (own.length+fs.length) →
    Valid T (childHole T f ps) (plug (own ++ ps.reverse)) g →
    RowOK (Small T) (Data f.params (Small T) f.name f.shape) (Fine f.params (Small T) f.shape ps) res (own ++ ps.reverse) fs := by
  intro fs
  induction fs with
  | nil => intro g own t _ r v; exact fineOf ad len le closed tele t v (by simpa using r)
  | cons x fs ih =>
    intro g own t u r v
    cases x with
    | stored b =>
      refine ⟨smallOf (childGood T f ps) ad t.1 v,fun Q x q hx => ?_⟩
      refine ih (own := x::own) t.2 (by simpa [uniformFields] using u) (by rw [r]; congr 1; simp; omega) ?_
      rw [List.cons_append,← plugSnoc]
      exact v.snoc (by rw [runPlug]; exact q.lift) hx
    | child m ix =>
      simp only [uniformFields,Bool.and_eq_true,beq_iff_eq] at u
      have i := fineOf ad len le closed tele t.1 v u.1
      refine ⟨i,fun x hx => ih (own := x::own) t.2 (by simpa using u.2) (by rw [r]; congr 1; simp; omega) ?_⟩
      rw [List.cons_append,← plugSnoc]
      exact v.snoc (by rw [runFam,runPlug]; exact .hole i) hx
end

/-- The frame is already available over the preceding declarations. -/
theorem frameOf {d : Sig} {T : Table} {f' : Decl} (ad : Adequate d T)
    (un : uniform f'.params f'.shape = true) (sc : familyScoped f'.name f'.shape = true)
    (params : ParamTypes d [] (f'.shape.indices.take f'.params))
    (indices : IndexTypes d (context f'.params f'.shape) (f'.shape.indices.drop f'.params))
    (rows : ∀ row ∈ f'.shape.rows, RowTypes d f'.shape.indices row.result
      (context f'.params f'.shape) (row.fields.drop f'.params))
    {K : Hole} (gk : K.Good) {ps} (a : Args (Means T K) [] ((f'.shape.indices.take f'.params).map Binder.index) ps) :
    Frame f'.params (Small T) f'.name f'.shape ps := by
  have le := uniformLength un
  have len : ps.length = f'.params := by have := a.length; simp at this; omega
  have closed : scopedTel 0 (f'.shape.indices.map Binder.index) = true := by
    have := sc; simp only [familyScoped,Bool.and_eq_true] at this; exact this.1.2
  have v : ∀ {H : Hole}, H.Good → Valid T H (plug ps.reverse) (context f'.params f'.shape) := by
    intro H gh
    have := paramContext gh ad (g := []) (seen := []) params (fun _ _ h => by simp at h) gk a
    simpa [context] using this
  have tele := indexOK noHole ad indices (v noHole)
  refine ⟨len,tele,fun row mem => ?_⟩
  have kept := uniformRow un mem
  have := rowsOK ad len le closed tele (own := []) (rows row mem) kept.children
    (by rw [kept.result]; simp) (by simpa using v (childGood T f' ps))
  simpa using this

theorem adequate {d : Sig} (h : Declared d) : ∀ {T : Table}, (∀ k f, d.find k = some f → T.find k = some f) → Adequate d T := by
  induction h with
  | nil => intro T _; exact ⟨fun _ _ h => by simp [Sig.hole?] at h,fun _ _ h => by simp [Sig.find,Table.find] at h⟩
  | @const d c l _ fresh fix ty ih =>
    intro T sub
    have ad := ih sub
    refine ⟨fun k e h => ?_,ad.fams⟩
    unfold Sig.hole? Sig.const at h
    rw [List.find?_cons] at h
    split at h
    · cases h
      obtain ⟨_,p,m⟩ := fundamental noHole ad ty (plug []) fun _ _ e => by simp at e
      rw [runUniv] at p
      cases p.ofUniv.1
      rw [runPlug,runEmpty] at m
      obtain ⟨_,P,p,_⟩ := m.means (H := {})
      exact ⟨fix,P,p⟩
    · exact ad.consts k e h
  | @data d f _ fresh un sc params indices rows ih =>
    intro T sub
    have old : ∀ k g, d.find k = some g → T.find k = some g := by
      intro k g h
      refine sub k g ?_
      have : f.name ≠ k := by rintro rfl; rw [fresh.2.1] at h; cases h
      unfold Sig.find Table.find Sig.data at *
      rw [List.find?_cons,show (f.name == k) = false by simpa using this]; exact h
    have ad := ih old
    refine ⟨ad.consts,fun key f' found => ?_⟩
    rcases Table.findCons found with ⟨rfl,rfl⟩ | ⟨_,h⟩
    · refine ⟨sub _ _ found,fresh.1,un,sc,fun K gk ps a => ?_⟩
      exact frameOf (f' := f') ad un sc params indices rows gk a
    · exact ad.fams key f' h

/-- Every variable belongs to the meaning of its type, wherever the context stands. -/
theorem Formed.valid {d : Sig} {T : Table} (ad : Adequate d T) {g} (w : Formed d g) :
    ∀ k, Valid T {} (fun i => .var (i+k)) g := by
  have under : ∀ k t, run (fun i => .var (i+k)) (lift 1 t) = run (fun i => .var (i+(k+1))) t := by
    intro k t
    rw [← runShift,runRun]
    congr 1; funext i
    simp only [Function.comp_apply,runVar]
    congr 1; omega
  induction w with
  | nil => intro _ _ _ e; simp at e
  | @cons g b l _ j ih =>
    intro k i c e
    cases i with
    | zero =>
      cases e
      obtain ⟨_,p,m⟩ := fundamental noHole ad j _ (ih (k+1))
      rw [runUniv] at p
      cases p.ofUniv.1
      obtain ⟨_,P,p,_⟩ := m.means (H := {})
      exact ⟨P,by dsimp only; rw [under]; exact p,(p.candidate noHole).var _⟩
    | succ i =>
      obtain ⟨P,p,_⟩ := ih (k+1) i c e
      refine ⟨P,?_,(p.candidate noHole).var _⟩
      dsimp only
      rw [show lift (i+1+1) c.ty = lift 1 (lift (i+1) c.ty) from (lift_add _ _ _).symm,under]
      exact p

/-- Simultaneous normalization for any family of valid substitutions,
including substitutions into open terms with bodyless constants. -/
theorem strongMany {ι : Type} {d : Sig} {T : Table} {H : Hole} (good : H.Good)
    (ad : Adequate d T) {g t a} (j : Types d g t a) (s : ι → Sub)
    (v : Logical.Valid (Logical.Member (Logical.product (Means T H))) s g) :
    ∀ k, SN (run (s k) t) := by
  obtain ⟨_,p,m⟩ := fundamentalMany good ad j s v
  exact (Logical.product_candidate (Means.candidate good) p).strong m

theorem strong {d : Sig} (h : Declared d) {g t a} (w : Formed d g) (j : Types d g t a) : SN t := by
  have ad := adequate h (T := d.fams) fun _ _ x => x
  have sn := strongMany noHole ad j (fun _ : Unit => Expr.var)
    (Logical.valid_iff.mpr fun _ => w.valid ad 0) ()
  simpa only [idRun,id_eq] using sn

/-- No closed term of a family without constructors computes to a constructor.
That a closed normal term is a constructor needs preservation of types, which
is not shown here. -/
theorem noConstructor {d : Sig} (h : Declared d) {key f xs t} (found : d.find key = some f) (none : f.shape.rows = [])
    (j : Types d [] t (.fam key xs)) : ∀ i ys, ¬ Reds t (.intro key i ys) := by
  intro i ys r
  have ad := adequate h (T := d.fams) fun _ _ x => x
  obtain ⟨P,p,m⟩ := fundamental noHole ad j (plug []) fun _ _ e => by simp at e
  rw [runPlug,runEmpty] at m p
  obtain ⟨f',I,_,found',_,_,_,_,rfl⟩ := p.ofFam (ad.fams _ _ found).2.1
  cases found.symm.trans found'
  obtain ⟨row,tag,_⟩ := m.unfold.2 i ys r
  rw [none] at tag
  simp at tag

#print axioms strong
#print axioms noConstructor
end Yuta.Typing
