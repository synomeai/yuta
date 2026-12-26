import Yuta.Kernel.OneContext.Data

/-! What the evidence is for. When the type of a constructor's value can be
copied, so can the type of every field that the value pays for. So copying a
value never copies something whose type does not allow it. -/
namespace OneContext
open UK2 UK3 Expr Param
open YutaUsage (Mode Fits Calls)
open UK3.Compute (settled)

/-- More families known and more variables marked. -/
theorem copiesMore {d d' : Sig} (w : ∀ k s, (d.find k).bind Decl.share = some s → (d'.find k).bind Decl.share = some s) (t : Expr) :
    ∀ {free free' : Nat → Bool}, (∀ i, free i = true → free' i = true) → copies d free t = true → copies d' free' t = true := by
  have up : ∀ {m} {free free' : Nat → Bool}, (∀ i, free i = true → free' i = true) → ∀ i, under m free i = true → under m free' i = true := by
    intro m f f' h i e; cases i with
    | zero => exact e
    | succ i => exact h i e
  induction t using Expr.rec (motive_2 := fun xs => ∀ x ∈ xs, ∀ {free free' : Nat → Bool}, (∀ i, free i = true → free' i = true) →
      copies d free x = true → copies d' free' x = true) with
  | univ => intro _ _ _ _; rw [copies]
  | var i => intro _ _ m h; rw [copies] at h ⊢; exact m i h
  | pi k => intro _ _ _ h; cases k with
    | many => rw [copies]
    | once => rw [copies] at h <;> first | contradiction | (intros; rename_i q; cases q)
  | lam _ _ _ _ _ ih => intro _ _ m h; rw [copies] at h ⊢; exact ih (up m) h
  | app _ _ ih _ => intro _ _ m h; rw [copies] at h ⊢; exact ih m h
  | sigma b c a e x y =>
    intro _ _ m h; rw [copies] at h ⊢
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp_right (x m),h.2.imp_right (y (up m))⟩
  | fam k xs ih =>
    intro _ _ m h; rw [copies] at h ⊢
    split at h
    · rename_i s e
      rw [w k s e]
      simp only [List.all_eq_true] at h ⊢
      intro i mem
      have z := h i mem
      split at z
      · rename_i l; rw [dite_eq_left l]; exact ih _ (List.getElem_mem l) m z
      · contradiction
    · contradiction
  | nil => rename_i m _ _ _ _; cases m
  | cons x xs a b =>
    rename_i y m _ _ n h
    rcases List.mem_cons.mp m with rfl | m
    · exact a n h
    · exact b y m n h
  | _ => intro _ _ _ h; rw [copies] at h <;> first | contradiction | (intros; contradiction)

theorem Copyable.more {d d' : Sig} {free free' a} (w : ∀ k s, (d.find k).bind Decl.share = some s → (d'.find k).bind Decl.share = some s)
    (m : ∀ i, free i = true → free' i = true) (h : Copyable d free a) : Copyable d' free' a := by
  obtain ⟨n,p,s,c⟩ := h; exact ⟨n,p,s,copiesMore w n m c⟩

/-- What the type of field `q` may assume of the older ones. -/
def assumed (S need : List Nat) (ms : List Mode) (q v : Nat) : Bool :=
  decide (v < q) && (S.contains (q-1-v) || need.contains (q-1-v) || ms[q-1-v]? == some .copied)

/-- The fields of a family that may be copied can be copied. -/
def Pure (D : Fams) := ∀ k f S, D.sig.find k = some f → f.share = some S → ∀ r ∈ f.shape.rows, ∀ q b,
  (r.fields.map (Field.binding k))[q]? = some b → b.mode.consumes = true →
  Copyable D.sig (assumed S (D.need k) ((r.fields.map (Field.binding k)).map Binder.mode) q) b.ty

/-- The marks of a context, by position. -/
def Marked (need : List Nat) (ms : List Mode) (i : Nat) (g : Ctx) :=
  ∀ v, marks g v = true → v < i ∧ (need.contains (i-1-v) = true ∨ ms[i-1-v]? = some .copied)

theorem Marked.cons {need ms i g} (h : Marked need ms i g) {m a} (e : m = Mode.copied → need.contains i = true ∨ ms[i]? = some .copied) :
    Marked need ms (i+1) (⟨m,a⟩::g) := by
  intro v x
  rw [marksCons] at x
  cases v with
  | zero => exact ⟨by omega,by simpa using e (eq_of_beq x)⟩
  | succ v =>
    obtain ⟨l,y⟩ := h v x
    exact ⟨by omega,by rw [show i+1-1-(v+1) = i-1-v by omega]; exact y⟩

theorem paramMarked {need ms} : ∀ {i g as}, Marked need ms i g → Marked need ms (i+as.length) (paramCtx need i g as)
  | _,_,[],h => h
  | i,g,a::as,h => by
    have := paramMarked (as := as) (h.cons (m := pmode need i) (a := still a) (fun e => .inl (by
      unfold pmode at e; split at e
      · simpa using ‹_›
      · cases e)))
    rw [paramCtx,List.length_cons,show i+(as.length+1) = i+1+as.length by omega]; exact this

theorem stillBinding (k : String) (a : Field) : (Field.still a).binding k = ⟨(a.binding k).mode,still (a.binding k).ty⟩ := by
  cases a with
  | stored => rfl
  | child m ix => simp only [Field.still,Field.binding]; unfold still; rw [place,placeMap]

theorem rowPure {O : Fams} {f : Decl} {S need res ms} (share : f.share = some S) : ∀ {i g fs}, RowW O f res i g fs → Marked need ms i g →
    (∀ q b, ((fs.map Field.still).map (Field.binding f.name))[q]? = some b → ms[i+q]? = some b.mode) →
    ∀ q b, ((fs.map Field.still).map (Field.binding f.name))[q]? = some b → b.mode.consumes = true → Copyable O.sig (assumed S need ms (i+q)) b.ty
  | i,g,[],_,_,_,q,b,e,_ => by simp at e
  | i,g,a::fs,r,m,at_,q,b,e,c => by
    cases q with
    | zero =>
      simp only [List.map_cons,List.getElem?_cons_zero,Option.some.injEq,stillBinding] at e
      subst e
      refine (r.2.2.1.2 (by rw [share]; rfl) c).more (fun _ _ h => h) fun v h => ?_
      unfold allowed granted at h
      unfold assumed
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,share,Option.getD_some,beq_iff_eq,Nat.add_zero] at h ⊢
      rcases h with ⟨⟨l,_⟩,s⟩ | h
      · exact ⟨l,.inl (.inl s)⟩
      · obtain ⟨l,y⟩ := m v h
        exact ⟨l,y.elim (fun y => .inl (.inr y)) .inr⟩
    | succ q =>
      have m' : Marked need ms (i+1) (⟨(a.binding f.name).mode,still (a.binding f.name).ty⟩::g) := m.cons fun e => .inr (by
        have := at_ 0 _ rfl
        rw [stillBinding] at this
        simpa [e] using this)
      have := rowPure share r.2.2.2 m' (fun q b h => by
        have := at_ (q+1) b (by simpa using h)
        rwa [show i+1+q = i+(q+1) by omega]) q b (by simpa using e) c
      rwa [show i+(q+1) = i+1+q by omega]

theorem DataOK.pure {D : Fams} {f need} (P : Pure D) (h : DataOK D f need) : Pure (D.push f need) := by
  have old : ∀ k, k ≠ f.name → (D.push f need).sig.find k = D.sig.find k := fun k n => by
    simp [Fams.push,Sig.find,Table.find,Sig.data,declStill,Ne.symm n]
  have here : (D.push f need).sig.find f.name = some (declStill f) := by
    simp [Fams.push,Sig.find,Table.find,Sig.data,declStill]
  intro k g S e share r mem q b at_ c
  by_cases n : k = f.name
  · subst n
    cases here.symm.trans e
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp mem
    have kept := uniformRow h.1.2.1 mem
    have le := uniformLength h.1.2.1
    have len := kept.length le
    have split := List.take_append_drop f.params (rowStill r).fields
    have need' : (D.push f need).need f.name = need := ite_eq_left rfl
    rw [need']
    by_cases l : q < f.params
    · have : (rowStill r).fields[q]? = ((rowStill r).fields.take f.params)[q]? := by rw [List.getElem?_take_of_lt l]
      have kf : (rowStill r).fields.take f.params = _ := kept.fields
      rw [List.getElem?_map,this,kf,List.getElem?_map] at at_
      cases z : ((declStill f).shape.indices.take f.params)[q]? with
      | none => rw [z] at at_; simp at at_
      | some a => rw [z] at at_; simp [Field.binding] at at_; subst at_; cases c
    · have drops : ((r.fields.drop f.params).map Field.still).map (Field.binding f.name) =
          ((rowStill r).fields.map (Field.binding f.name)).drop f.params := by simp [rowStill,List.map_drop]
      have get : ∀ p, (((r.fields.drop f.params).map Field.still).map (Field.binding f.name))[p]? =
          ((rowStill r).fields.map (Field.binding f.name))[f.params+p]? := fun p => by rw [drops,List.getElem?_drop]
      have size : (f.shape.indices.take f.params).length = f.params := by
        rw [List.length_take]; simp [declStill] at le; omega
      have m := paramMarked (need := need) (ms := ((rowStill r).fields.map (Field.binding f.name)).map Binder.mode)
        (as := f.shape.indices.take f.params) (i := 0) (g := []) (fun v x => by simp [marks] at x)
      rw [size,Nat.zero_add] at m
      have := rowPure (f := f) (S := S) share (h.2 r rm) m (fun p b x => by rw [get] at x; rw [List.getElem?_map,x]; rfl)
        (q-f.params) b (by rw [get,show f.params+(q-f.params) = q by omega]; exact at_) c
      rw [show f.params+(q-f.params) = q by omega] at this
      refine this.more (fun k s x => ?_) (fun _ h => h)
      simp only [Fams.opened,Fams.push,Sig.find,Table.find,Sig.data,List.find?_cons,Decl.header] at x ⊢
      split at x <;> exact x
  · rw [old k n] at e
    have := P k g S e share r mem q b at_ c
    rw [show (D.push f need).need k = D.need k from ite_eq_right n]
    refine this.more (fun k' s x => ?_) (fun _ h => h)
    by_cases n' : k' = f.name
    · subst n'; rw [h.1.1.2.1] at x; cases x
    · rw [old k' n']; exact x

theorem Tabled.pure {D : Fams} (h : Tabled D) : Pure D := by
  induction h with
  | nil => intro k f S e; simp [Sig.find,Table.find] at e
  | push h ok ih => exact ok.pure ih

/-- The parameters that decide are parameters. -/
theorem Tabled.bounded {D : Fams} (h : Tabled D) : ∀ k f S, D.sig.find k = some f → f.share = some S → ∀ i ∈ S, i < f.params := by
  induction h with
  | nil => intro k f S e; simp [Sig.find,Table.find] at e
  | @push D f need _ ok ih =>
    intro k g S e share
    by_cases n : (declStill f).name = k
    · have : declStill f = g := by simpa [Fams.push,Sig.find,Table.find,Sig.data,n] using e
      subst this
      exact ok.1.2.2.2.1 S share
    · refine ih k g S ?_ share
      simpa [Fams.push,Sig.find,Table.find,Sig.data,List.find?_cons,n] using e

/-! ## At the values -/

theorem Given.at {d : Sig} {g : Ctx} {ms xs} (h : Given d g ms xs) : ∀ {i : Nat} {m x}, ms[i]? = some m → xs[i]? = some x → Gives d g m x := by
  induction h with
  | nil => intro i _ _ e; simp at e
  | cons a _ ih => intro i m x e e'; cases i with
    | zero => cases e; cases e'; exact a
    | succ i => exact ih e e'

theorem telescopeAt {d : Sig} {g : Ctx} {seen bs xs} (t : Telescope d g seen bs) (i : Insts d g seen bs xs) :
    ∀ {q b}, bs[q]? = some b → TypeOf d g (UK2.subst ((xs.take q).reverse ++ seen) b.ty) := by
  induction bs generalizing seen xs with
  | nil => intro q b e; simp at e
  | cons c bs ih =>
    intro q b e
    cases i with
    | @cons _ x _ _ _ _ j r =>
      cases q with
      | zero => cases e; simpa using t.1
      | succ q => simpa using ih (t.2 x j) r (q := q) (by simpa using e)

/-- When a constructor's value shows its evidence and its type can be copied,
the type of every field that it pays for can be copied. -/
theorem Tabled.fields {D : Fams} (h : Tabled D) {g : Ctx} (w : Formed D.sig g) {k i xs ix} (x : Shown D g (.intro k i xs))
    (j : Types D.sig g (.intro k i xs) (.fam k ix)) (c : Copyable D.sig (marks g) (.fam k ix)) :
    ∃ f r, D.sig.find k = some f ∧ f.shape.rows[i]? = some r ∧ ∀ q b, (r.fields.map (Field.binding k))[q]? = some b →
      b.mode.consumes = true → Copyable D.sig (marks g) (UK2.subst (xs.take q).reverse b.ty) := by
  obtain ⟨K,T⟩ := h.table
  have sig := T.ready.tidy
  obtain ⟨f,row,found,tag,args,lands⟩ := j.form
  refine ⟨f,row,found,tag,fun q b e m => ?_⟩
  have mem := List.mem_of_getElem? tag
  have un := (sig.fams _ _ found).1
  have kept := uniformRow un mem
  have le := kept.length (uniformLength un)
  have size := instLength args
  rw [List.length_map] at size
  -- The family says which parameters decide.
  obtain ⟨n,p,s,cn⟩ := c
  obtain ⟨ys,rfl,near⟩ := Param.starFam p
  rw [copies,found] at cn
  cases share : f.share with
  | none => simp [share] at cn
  | some S =>
  simp only [Option.bind_some,share,List.all_eq_true] at cn
  have front : Meet (xs.take f.params) (ys.take f.params) := by
    have := ((Meet.of lands).2.trans near).take f.params
    rw [← List.map_take,kept.result,← size,paramValues (by omega)] at this
    exact this
  have ql : q < xs.length := by rw [size]; simpa using (List.getElem?_eq_some_iff.mp e).choose
  have ty := telescopeAt (T.ready.schema.fields g k f found row mem) args e
  rw [List.append_nil,← runPlug] at ty
  have pure := h.pure k f S found share row mem q b e m
  rw [← runPlug]
  refine pure.sub (fun v a => ?_) (typeSN T.ready w ty)
  unfold assumed at a
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  obtain ⟨l,a⟩ := a
  have at_ : (xs.take q).reverse[v]? = some xs[q-1-v] := by
    rw [List.getElem?_reverse (by simp; omega),List.getElem?_take_of_lt (by simp; omega)]
    simp only [List.length_take]
    rw [show min q xs.length - 1 - v = q-1-v by omega,List.getElem?_eq_getElem (by omega)]
  have here : plug (xs.take q).reverse v = xs[q-1-v] := by simp only [plug]; rw [at_]; rfl
  rw [here]
  have get : xs[q-1-v]? = some xs[q-1-v] := List.getElem?_eq_getElem _
  cases x with
  | intro found' tag' _ fill give =>
    rw [found] at found'; cases found'
    rw [tag] at tag'; cases tag'
    rcases a with (a | a) | a
    · have a : q-1-v ∈ S := by simpa using a
      have lp := h.bounded k f S found share _ a
      have z := cn _ a
      split at z
      · rename_i ly
        obtain ⟨y,ey,jy⟩ := Param.meetAt front (i := q-1-v) (by rw [List.getElem?_take_of_lt lp]; exact get)
        rw [List.getElem?_take_of_lt lp,List.getElem?_eq_getElem ly] at ey; cases ey
        exact Copyable.join ⟨_,.refl,listSettled (by simpa only [settled] using s) _ (List.getElem_mem ly),z⟩ jy.symm
      · contradiction
    · exact fill _ (by simpa using a) _ get
    · exact give.at a get rfl

#print axioms Tabled.pure
#print axioms Tabled.fields
end OneContext
