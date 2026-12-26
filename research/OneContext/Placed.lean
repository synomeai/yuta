import research.OneContext.Members

/-! Members of a family whose first arguments are given. The kernel shares one
family between types that differ only in these arguments: `=0` is the equality
of every type. `as` are such arguments. What is left of the indices and the
fields then stands over nothing else (`indicesAt`, `fieldsAt`), and the facts
about members are those of a family without first arguments. -/
namespace OneContext.Moves
open UK2 UK3 Expr
open Param (Table Decl Sig Types Declared self)
open Many
attribute [-instance] Many.byComputing
attribute [local instance] byClosing
variable {T : Table}

theorem Vals.append : ∀ {bs seen xs cs ys}, Vals T seen bs xs → Vals T (xs.reverse ++ seen) cs ys → Vals T seen (bs ++ cs) (xs ++ ys)
  | [],_,[],_,_,_,k => by simpa using k
  | _::_,_,_::_,_,_,⟨m,r⟩,k => ⟨m,r.append (by simpa using k)⟩
  | [],_,_::_,_,_,h,_ => h.elim
  | _::_,_,[],_,_,h,_ => h.elim
theorem Vals.split : ∀ {bs seen xs cs ys}, xs.length = bs.length → Vals T seen (bs ++ cs) (xs ++ ys) → Vals T seen bs xs ∧ Vals T (xs.reverse ++ seen) cs ys
  | [],_,[],_,_,_,h => ⟨trivial,by simpa using h⟩
  | _::_,_,_::_,_,_,l,⟨m,r⟩ => by
    obtain ⟨a,b⟩ := Vals.split (Nat.succ.inj l) r
    exact ⟨⟨m,a⟩,by simpa using b⟩
  | [],_,_::_,_,_,l,_ => by cases l
  | _::_,_,[],_,_,l,_ => by cases l

/-! ### Binders below given values -/

theorem raisesPlug (xs as : List Expr) (t : Expr) : UK2.subst xs (run (raises (plug as) xs.length) t) = UK2.subst (xs ++ as) t := by
  have key : ∀ (xs : List Expr) i, run (plug xs) (raises (plug as) xs.length i) = plug (xs ++ as) i := by
    intro xs
    induction xs with
    | nil => intro i; rw [runPlug,List.nil_append]; exact OneContext.Many.runEmptyId _
    | cons x xs ih =>
      intro i
      cases i with
      | zero => show run _ (.var 0) = _; rw [runVar]; rfl
      | succ i =>
        show run (plug (x::xs)) (lift 1 (raises (plug as) xs.length i)) = _
        rw [← plugSnoc,snocLift,ih]
        simp [plug]
  rw [← runPlug,runRun,← runPlug]
  exact congrArg (run · t) (funext (key xs))

theorem valsBelow {as : List Expr} : ∀ {bs xs ys}, Vals T xs (tel (raises (plug as) xs.length) bs) ys ↔ Vals T (xs ++ as) bs ys
  | [],_,[] => .rfl
  | [],_,_::_ => .rfl
  | _::_,_,[] => .rfl
  | b::bs,xs,y::ys => by
    show (El T y (UK2.subst xs (run _ b.ty)) ∧ Vals T (y::xs) (tel (raises (plug as) (y::xs).length) bs) ys) ↔ _
    rw [raisesPlug,valsBelow]; exact .rfl

/-! ### A family at its first arguments -/

/-- The indices that are left. -/
def indicesAt (g : Decl) (as : List Expr) : Ctx := tel (plug as.reverse) ((g.shape.indices.drop g.params).map Binder.index)
/-- The fields that are left. -/
def fieldsAt (g : Decl) (key : String) (as : List Expr) (r : Row) : Ctx := tel (plug as.reverse) ((r.fields.drop g.params).map (Field.binding key))
/-- What a constructor says of the indices that are left. -/
def resultAt (g : Decl) (as : List Expr) (r : Row) : List Expr :=
  (r.result.drop g.params).map (run (raises (plug as.reverse) (r.fields.length-g.params)))

/-- `as` can be the first arguments of `g`. -/
structure First (T : Table) (g : Decl) (as : List Expr) : Prop where
  size : as.length = g.params
  vals : Vals T [] ((g.shape.indices.take g.params).map Binder.index) as
  shut : ∀ a ∈ as, Shut a

theorem First.none {g} (h : g.params = 0) : First T g [] := ⟨h.symm,by rw [h]; trivial,fun _ h => by cases h⟩

theorem meetsCut {as ix ys : List Expr} (h : Many.Meets (const (as ++ ix)) (const ys)) :
    Many.Meets (const as) (const (ys.take as.length)) ∧ Many.Meets (const ix) (const (ys.drop as.length)) := by
  refine ⟨fun i => ?_,fun i => ?_⟩
  · have := (h i).take as.length
    simpa only [rowConst,← List.map_take,List.take_left] using this
  · have := (h i).drop as.length
    simpa only [rowConst,← List.map_drop,List.drop_left] using this

variable {d : Sig} (D : Declared d) (shut : d.holes = []) {key : String} {g : Decl} (found : d.find key = some g) {as : List Expr} (F : First d.fams g as)
include D shut found F

theorem Ty.famAt {ix} (h : Vals d.fams [] (indicesAt g as) ix) : Ty d.fams (.fam key (as ++ ix)) := by
  refine Ty.fam D shut found ?_
  rw [Param.indicesCut]
  refine F.vals.append ?_
  have := (valsBelow (xs := [])).mp h
  simpa using this

omit shut F in
theorem rowCut {r : Row} {j : Nat} (tag : g.shape.rows[j]? = some r) : r.fields.map (Field.binding key) =
    (g.shape.indices.take g.params).map Binder.index ++ (r.fields.drop g.params).map (Field.binding key) := by
  have kept := Param.uniformRow (D.ready.tidy.fams _ _ found).1 (List.mem_of_getElem? tag)
  conv => lhs; rw [← List.take_append_drop g.params r.fields,List.map_append,kept.fields,List.map_map]
  rfl

omit shut in
theorem resultCut {r : Row} {j : Nat} {ys : List Expr} (tag : g.shape.rows[j]? = some r) (size : ys.length = r.fields.length - g.params) :
    r.result.map (UK2.subst (as ++ ys).reverse) = as ++ (resultAt g as r).map (UK2.subst ys.reverse) := by
  have un := (D.ready.tidy.fams _ _ found).1
  have kept := Param.uniformRow un (List.mem_of_getElem? tag)
  have le := kept.length (Param.uniformLength un)
  have all : (as ++ ys).length = r.fields.length := by rw [List.length_append,F.size,size]; omega
  conv => lhs; rw [← List.take_append_drop g.params r.result,List.map_append,kept.result,← all,Param.paramValues (by rw [all]; exact le)]
  congr 1
  · rw [← F.size]; simp
  · rw [resultAt,List.map_map,List.reverse_append]
    refine List.map_congr_left fun t _ => ?_
    rw [Function.comp_apply,← size,← List.length_reverse (as := ys),raisesPlug]

theorem El.introAt {j r ys} (tag : g.shape.rows[j]? = some r) (h : Vals d.fams [] (fieldsAt g key as r) ys) :
    El d.fams (.intro key j (as ++ ys)) (.fam key (as ++ (resultAt g as r).map (UK2.subst ys.reverse))) := by
  have v := (valsBelow (xs := [])).mp h
  have := El.intro D shut (j := j) (ys := as ++ ys) found tag (by
    rw [rowCut D found tag]; exact F.vals.append (by simpa using v))
  rwa [resultCut D found F tag (by simpa using v.length)] at this

/-- **A closed member is a constructor**, with the same first arguments. -/
theorem El.dataAt {t ix} (h : El d.fams t (.fam key (as ++ ix))) (c : Shut t) (ci : ∀ x ∈ ix, Shut x) :
    ∃ j r ys, g.shape.rows[j]? = some r ∧ (∀ y ∈ ys, Shut y) ∧ Ev t (.intro key j (as ++ ys)) ∧
      Vals d.fams [] (fieldsAt g key as r) ys ∧ Each Ev ix ((resultAt g as r).map (UK2.subst ys.reverse)) := by
  obtain ⟨P,p,m⟩ := h
  obtain ⟨tf,ne,_⟩ := covers D shut _ _ found rfl
  obtain ⟨g',I,ys,tf',tame,sub,near,⟨ps,F',fine⟩,rfl⟩ := p.ofFam nothingGood ne (key := key) (xs := const (as ++ ix)) (.eq fun i => by rw [rowConst])
  cases tf.symm.trans tf'
  obtain ⟨j,r,zs,tag,st,pre,land,fs⟩ := m.unfold
  have back : ∀ xs : List (Tup One), ∃ ys, xs = const ys := fun xs => ⟨xs.map (· ()),by rw [const,List.map_map]; exact (List.map_id _).symm⟩
  obtain ⟨zs,rfl⟩ := back zs
  obtain ⟨ps,rfl⟩ := back ps
  have un := (D.ready.tidy.fams _ _ found).1
  have kept := Param.uniformRow un (List.mem_of_getElem? tag)
  have le := kept.length (Param.uniformLength un)
  have cut : (const (as ++ ix)).take g.params = const as := by rw [← List.map_take,← F.size,List.take_left]
  rw [cut] at pre
  -- The first arguments, as the meaning of the type has them.
  have toPs : Many.Meets (const as) (const ps) := by
    have := near.take g.params
    rw [cut] at this; exact this.trans fine.1
  have ok := F'.2.2 r (List.mem_of_getElem? tag)
  have rev : ∀ xs : List Expr, (const xs).reverse = const xs.reverse := fun xs => by rw [const,const,List.map_reverse]
  have fs := fs.move tame (fun m h => dataStable m ▸ h) ((pre.trans toPs).reverse.near base)
  rw [rev] at fs ok
  rw [← List.map_drop] at fs
  have v := Vals.fields sub tf ne tame F' fs ok
  rw [show (const (zs.drop g.params)).map (· ()) = zs.drop g.params from rowConst _ ()] at v
  have v := (v.move (seen' := as.reverse) (by rw [← rev,← rev]; exact toPs.symm.reverse) (.refl _)).close
  have asShut : as.reverse.map (run closing) = as.reverse := (List.map_congr_left fun a m => F.shut a (by simpa using m) closing).trans (List.map_id _)
  rw [asShut] at v
  have size : (zs.drop g.params).length = r.fields.length - g.params := by simpa using v.length
  have sc := (D.ready.tidy.fams _ _ found).2
  simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at sc
  have cl := (sc.2 r (List.mem_of_getElem? tag)).1
  have sh : ∀ y ∈ (zs.drop g.params).map (run closing), Shut y := by
    intro y m; obtain ⟨z,_,rfl⟩ := List.mem_map.mp m; exact shutClose z
  have shAll : ∀ y ∈ as ++ (zs.drop g.params).map (run closing), Shut y := fun y m => (List.mem_append.mp m).elim (F.shut y) (sh y)
  have zsSame : Many.Meets (const zs) (const (as ++ (zs.drop g.params).map (run closing))) := by
    have a : Many.Meets (const (zs.take g.params)) (const as) := by rw [const,List.map_take]; exact pre
    have b := closeAll (zs.drop g.params)
    intro i
    have := (a i).append (b i)
    simpa [row,const] using this
  have allSize : (as ++ (zs.drop g.params).map (run closing)).length = r.fields.length := by simp [F.size]; simp at size; omega
  refine ⟨j,r,(zs.drop g.params).map (run closing),tag,sh,Shut.ev c (fun s => ?_) (st.trans ((zsSame.intro key j).trans (.eq fun i => ?_))),(valsBelow (xs := [])).mpr (by simpa using v),?_⟩
  · rw [runIntro]; congr 1
    exact (List.map_congr_left fun x m => shAll x m s).trans (List.map_id _)
  · rw [rowConst]
  · have e := resultCut D found F tag (ys := (zs.drop g.params).map (run closing)) (by simpa using size)
    have w : Many.Meets (const (as ++ ix)) (const (as ++ (resultAt g as r).map (UK2.subst ((zs.drop g.params).map (run closing)).reverse))) := by
      rw [← e]
      refine land.trans (((zsSame.reverse.near base).insts r.result).trans fun i => ?_)
      rw [rowImage,rowConst,rev,rowConst]; exact .refl Conv.refl _
    have w : Many.Meets (const ix) (const ((resultAt g as r).map (UK2.subst ((zs.drop g.params).map (run closing)).reverse))) := by
      simpa only [List.drop_left] using (meetsCut w).2
    refine Shut.each ci (fun y m => ?_) w
    have m : y ∈ r.result.map (UK2.subst (as ++ (zs.drop g.params).map (run closing)).reverse) := by rw [e]; exact List.mem_append.mpr (.inr m)
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact shutSubst (fixedRun (by rw [List.length_reverse,allSize]; exact List.all_eq_true.mp cl t mt)) (fun x m => shAll x (List.mem_reverse.mp m))

/-- The fields of a constructor are values of their types, however its first
arguments are written. -/
theorem El.fieldsAt {ix k j as' ys} (h : El d.fams (.intro k j (as' ++ ys)) (.fam key (as ++ ix))) (same : as'.length = as.length)
    (c : Shut (.intro k j (as' ++ ys))) (ci : ∀ x ∈ ix, Shut x) : k = key ∧ ∃ r, g.shape.rows[j]? = some r ∧ Vals d.fams [] (fieldsAt g key as r) ys := by
  obtain ⟨j',r,zs,tag,_,e,v,_⟩ := h.dataAt D shut found F c ci
  simp only [Ev,erase] at e
  obtain ⟨rfl,rfl,m⟩ := e.ofIntro
  refine ⟨rfl,r,tag,v.move (.refl _) (constMeets ?_)⟩
  have := (mapEach (E := Even) (f := erase) m).drop as.length
  rw [List.drop_left,← same,List.drop_left] at this
  exact this.symm Even.symm

theorem Ty.ofFamAt {ix} (h : Ty d.fams (.fam key (as ++ ix))) : Vals d.fams [] (indicesAt g as) ix := by
  obtain ⟨P,p⟩ := h
  obtain ⟨tf,ne,_⟩ := covers D shut _ _ found rfl
  obtain ⟨g',I,ys,tf',tame,sub,near,⟨ps,_,fine⟩,rfl⟩ := p.ofFam nothingGood ne (key := key) (xs := const (as ++ ix)) (.eq fun i => by rw [rowConst])
  cases tf.symm.trans tf'
  have back : ∀ xs : List (Tup One), ∃ ys, xs = const ys := fun xs => ⟨xs.map (· ()),by rw [const,List.map_map]; exact (List.map_id _).symm⟩
  obtain ⟨ys,rfl⟩ := back ys
  obtain ⟨ps,rfl⟩ := back ps
  have rev : ∀ xs : List Expr, (const xs).reverse = const xs.reverse := fun xs => by rw [const,const,List.map_reverse]
  have a := fine.2.map sub
  rw [rev,← List.map_drop] at a
  have a := Args.vals a
  rw [show (const (ys.drop g.params)).map (· ()) = ys.drop g.params from rowConst _ ()] at a
  refine (valsBelow (xs := [])).mpr ?_
  rw [List.nil_append]
  refine a.move ?_ fun i => ?_
  · have : Many.Meets (const as) (const ps) := (meetsCut near).1.trans (by rw [F.size,const,List.map_take]; exact fine.1)
    rw [← rev,← rev]; exact this.symm.reverse
  · have := (meetsCut near).2
    rw [F.size] at this; exact this.symm i

omit D shut found F in
/-- The binders that are left are types whatever the earlier values are. -/
theorem tellsBelow {as : List Expr} : ∀ {bs xs}, Tells d.fams (xs ++ as) bs → Tells d.fams xs (tel (raises (plug as) xs.length) bs)
  | [],_,_ => trivial
  | b::bs,xs,⟨h,k⟩ => by
    refine ⟨?_,fun x j => ?_⟩
    · show Ty _ (UK2.subst xs (run _ b.ty)); rwa [raisesPlug]
    · exact tellsBelow (xs := x::xs) (k x (by have : El _ x (UK2.subst xs (run _ b.ty)) := j; rwa [raisesPlug] at this))

theorem indicesTell : Tells d.fams [] (indicesAt g as) := by
  have := Tells.of D shut (seen := []) (D.known.indices _ g found) .nil (fun _ _ e => by simp at e)
  rw [Param.indicesCut] at this
  exact tellsBelow (xs := []) (by simpa using this.rest F.vals)
theorem fieldsTell {r : Row} {j : Nat} (tag : g.shape.rows[j]? = some r) : Tells d.fams [] (fieldsAt g key as r) := by
  have := Tells.of D shut (seen := []) (D.known.rows _ g found r (List.mem_of_getElem? tag)).1 .nil (fun _ _ e => by simp at e)
  rw [rowCut D found tag] at this
  exact tellsBelow (xs := []) (by simpa using this.rest F.vals)
end OneContext.Moves
