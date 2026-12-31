import Yuta.Kernel.Abstraction

/-! Every declared family keeps the relations given for the hidden types. While
its fields are checked, the family itself is a name whose relation is given. -/
namespace Yuta.Admission.Many
open Yuta.Term Yuta.Metatheory Expr
open Yuta.Typing (Decl Meet self Sig Types Insts Formed TypeOf Declared Keeps Links nothing Tidy Fresh)

/-! ### The family under another name -/

theorem telAct {ρ : SigMap} (cl : ρ.Closed) : ∀ {bs n}, scopedTel n bs = true → scopedTel n (bs.map ρ.binder) = true
  | [],_,_ => rfl
  | b::bs,n,h => by
    simp only [scopedTel,Bool.and_eq_true,List.map_cons] at h ⊢
    exact ⟨Yuta.Typing.fixedAct cl h.1,telAct cl h.2⟩

theorem scopedAct {ρ : SigMap} (cl : ρ.Closed) {key f} (h : familyScoped key f = true) :
    familyScoped (ρ.fam key) ⟨f.indices.map ρ.act,f.rows.map ρ.row⟩ = true := by
  simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at h ⊢
  obtain ⟨⟨a,b⟩,c⟩ := h
  refine ⟨⟨?_,?_⟩,?_⟩
  · have := Yuta.Typing.fixedAct cl a
    rwa [Yuta.Metatheory.SigMap.onMotive (f' := ⟨f.indices.map ρ.act,f.rows.map ρ.row⟩) rfl] at this
  · have := telAct cl b
    simpa [List.map_map,Function.comp_def,SigMap.binder,Binder.index] using this
  · intro r' m'
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp m'
    obtain ⟨x,y⟩ := c r m
    refine ⟨?_,?_⟩
    · unfold rowClosed at *
      rw [List.all_eq_true] at *
      intro t' n'
      obtain ⟨t,n,rfl⟩ := List.mem_map.mp n'
      have := Yuta.Typing.fixedAct cl (n := r.fields.length) (x t n)
      simpa [SigMap.row,fixedAt] using this
    · have := telAct cl y
      simpa [SigMap.row,List.map_map,Function.comp_def,← SigMap.fieldBinding] using this

/-- Two names change places. -/
def swap (k l : String) : SigMap := ⟨fun x => if x = k then l else if x = l then k else x,.global⟩

theorem swapClosed (k l) : (swap k l).Closed := fun _ _ => runGlobal ..

theorem swapFam {k l : String} (x : String) : (swap k l).fam ((swap k l).fam x) = x := by
  simp only [swap]; split <;> (repeat' split) <;> simp_all

theorem swapTwice {k l : String} (t : Expr) : (swap k l).act ((swap k l).act t) = t := by
  rw [← SigMap.actComp]
  have : (swap k l).comp (swap k l) = {} := by
    simp only [SigMap.comp]
    congr 1
    · funext x; exact swapFam x
    · funext x; simp [swap,SigMap.act]
  rw [this,SigMap.actId]

theorem Regular.swapped {d e : Sig} {k l} (R : Regular e) (t : Tidy d) (w : Links nothing d e (swap k l)) (v : Links nothing e d (swap k l)) : Regular d := by
  refine ⟨t,fun {g u a} f j => ?_⟩
  have form : ∀ {g}, Formed d g → Formed e (g.map (swap k l).binder) := by
    intro g f
    induction f with
    | nil => exact .nil
    | cons _ j ih => exact .cons ih (by simpa only [SigMap.act,SigMap.binder] using w.typed R.tidy j)
  obtain ⟨b,p,_,j⟩ := R.type (form f) (w.typed R.tidy j)
  have back : (g.map (swap k l).binder).map (swap k l).binder = g := by
    rw [List.map_map]
    refine (List.map_congr_left fun b _ => ?_).trans (List.map_id g)
    simp only [Function.comp_apply,SigMap.binder,swapTwice,id]
  have := v.typed t j
  rw [back] at this
  simp only [SigMap.act] at this
  refine ⟨_,?_,_,this⟩
  have := SigMap.join (swapClosed k l) p
  rwa [swapTwice] at this

/-- `d` with the family `f` under the name `self`. -/
def anon (d : Sig) (f : Decl) : Sig := d.data {f with name := self}

section
variable {d : Sig} {f : Decl} (h : Declared d) (shut : d.holes = []) (fresh : Fresh d f.name) (un : Yuta.Typing.uniform f.params f.shape = true)
  (sc : familyScoped f.name f.shape = true) (ps : Yuta.Typing.ParamTypes d [] (f.shape.indices.take f.params))
  (is : Yuta.Typing.IndexTypes d (Yuta.Typing.context f.params f.shape) (f.shape.indices.drop f.params))
  (rows : ∀ row ∈ f.shape.rows, Yuta.Typing.RowTypes d f.shape.indices row.result (Yuta.Typing.context f.params f.shape) (row.fields.drop f.params))
include h

theorem noSelf {k g} (e : d.find k = some g) : k ≠ self := (Yuta.Typing.adequate h (T := d.fams) (fun _ _ h => h) |>.fams k g e).2.1

include fresh in
theorem swapKeeps : Keeps d (swap self f.name) := by
  refine ⟨rfl,fun k g e => ?_⟩
  have a := noSelf h e
  have b : k ≠ f.name := by rintro rfl; rw [fresh.2.1] at e; cases e
  simp [swap,a,b]

omit h in
theorem anonOld {k} (ne : k ≠ self) : (anon d f).find k = d.find k := by
  unfold anon Sig.find Yuta.Typing.Table.find Sig.data
  rw [List.find?_cons,show (self == k) = false by simpa using Ne.symm ne]

omit h in
theorem dataOld {k} (ne : k ≠ f.name) : (d.data f).find k = d.find k := by
  unfold Sig.find Yuta.Typing.Table.find Sig.data
  rw [List.find?_cons,show (f.name == k) = false by simpa using Ne.symm ne]

omit h in
theorem teleKept {θ} (k : Keeps d θ) : ∀ {as : List Expr} {g}, Yuta.Typing.Tele d g (as.map Binder.index) → as.map θ.act = as
  | [],_,_ => rfl
  | a::as,_,⟨⟨_,j⟩,r⟩ => by rw [List.map_cons,show θ.act a = a from j.kept k,teleKept k r]

omit h in
theorem fieldsKept {θ all res} (k : Keeps d θ) : ∀ {fs g}, Yuta.Typing.RowTypes d all res g fs → fs.map θ.field = fs ∧ res.map θ.act = res
  | [],_,j => ⟨rfl,Insts.kept k j⟩
  | .stored b::fs,_,⟨j,r⟩ => by
    obtain ⟨a,b⟩ := fieldsKept k r
    exact ⟨by simp only [List.map_cons,SigMap.field,SigMap.binder,j.kept k,a],b⟩
  | .child m ix::fs,_,⟨j,r⟩ => by
    obtain ⟨a,b⟩ := fieldsKept k r
    exact ⟨by simp only [List.map_cons,SigMap.field,Insts.kept k j,a],b⟩

include fresh un ps is rows

theorem declKept : f.shape.indices.map (swap self f.name).act = f.shape.indices ∧
    f.shape.rows.map (swap self f.name).row = f.shape.rows := by
  have k := swapKeeps h fresh
  have p := teleKept k (Yuta.Typing.paramTele ps)
  have i := teleKept k (Yuta.Typing.indexTele is)
  refine ⟨by rw [← List.take_append_drop f.params f.shape.indices,List.map_append,p,i],
    (List.map_congr_left fun row mem => ?_).trans (List.map_id _)⟩
  obtain ⟨a,b⟩ := fieldsKept k (rows row mem)
  have q := (Yuta.Typing.uniformRow un mem).fields
  have : row.fields.map (swap self f.name).field = row.fields := by
    rw [← List.take_append_drop f.params row.fields,List.map_append,a,q,List.map_map]
    congr 1
    conv => rhs; rw [← p]
    rw [List.map_map]
    rfl
  cases row
  simp only [SigMap.row,id,Row.mk.injEq] at *
  exact ⟨this,b⟩

include sc
theorem anonTidy : Tidy (anon d f) := by
  refine ⟨h.tidy.consts,fun k g e => ?_⟩
  by_cases ne : k = self
  · subst ne
    have : g = {f with name := self} := by simpa [anon,Sig.find,Yuta.Typing.Table.find,Sig.data] using e.symm
    subst this
    refine ⟨un,?_⟩
    have := scopedAct (swapClosed self f.name) sc
    obtain ⟨a,b⟩ := declKept h fresh un ps is rows
    rw [a,b] at this
    simpa [swap,fresh.1] using this
  · rw [anonOld ne] at e; exact h.tidy.fams k g e

theorem anonRegular (shut : d.holes = []) : Regular (anon d f) := by
  have E := Declared.data h fresh un sc ps is rows
  obtain ⟨a,b⟩ := declKept h fresh un ps is rows
  have ne := fresh.1
  have old : ∀ k g, d.find k = some g → k ≠ self ∧ k ≠ f.name := fun k g e =>
    ⟨noSelf h e,by rintro rfl; rw [fresh.2.1] at e; cases e⟩
  have w := h.known.sends (e := d) (swapKeeps h fresh) (fun _ _ h => h) fun _ _ h => h
  have none : ∀ k c, d.hole? k = some c → False := by simp [Sig.hole?,shut]
  refine (Regular.of E.ready).swapped (k := self) (l := f.name) (anonTidy h fresh un sc ps is rows)
    ⟨swapClosed _ _,fun k c e => (none k c e).elim,fun k g e => ?_⟩ ⟨swapClosed _ _,fun k c e => (none k c e).elim,fun k g e => ?_⟩
  · by_cases s : k = self
    · subst s
      have : g = {f with name := self} := by simpa [anon,Sig.find,Yuta.Typing.Table.find,Sig.data] using e.symm
      subst this
      exact ⟨f,by simp [swap,Sig.find,Yuta.Typing.Table.find,Sig.data],rfl,a.symm,b.symm⟩
    · rw [anonOld s] at e
      obtain ⟨g',x,y⟩ := w.families k g e
      rw [(swapKeeps h fresh).fams k g e] at x ⊢
      exact ⟨g',by rw [dataOld (old k g e).2]; exact x,y⟩
  · by_cases s : k = f.name
    · subst s
      have : g = f := by simpa [Sig.find,Yuta.Typing.Table.find,Sig.data] using e.symm
      subst this
      exact ⟨{g with name := self},by simp [swap,ne,anon,Sig.find,Yuta.Typing.Table.find,Sig.data],rfl,a.symm,b.symm⟩
    · rw [dataOld s] at e
      obtain ⟨g',x,y⟩ := w.families k g e
      rw [(swapKeeps h fresh).fams k g e] at x ⊢
      exact ⟨g',by rw [anonOld (old k g e).1]; exact x,y⟩
end

/-! ### The fields of a declaration -/

variable {ι : Type} [Conv]

/-- What is given for the hidden types is not the type of a declared family. -/
structure Hides (G : Reading ι) : Prop extends Given G where
  bare : ∀ {A P B h}, G A P → Same A B → (∀ i, Canonical.head (B i) = some h) → False

/-- The family being declared, as its own fields see it. -/
def childReading (T : Yuta.Typing.Table) (G : Reading ι) (f : Decl) (ps : List (Tup ι)) : Reading ι := fun A P => G A P ∨
  ∃ ix : List (Tup ι), (A = fun i => .fam self (row i ix)) ∧ Fine f.params (Small T G) f.shape ps ix ∧ P = Data f.params (Small T G) f.name f.shape ix

theorem childGiven [Inhabited ι] {T : Yuta.Typing.Table} {G : Reading ι} (gg : Hides G) (f ps) : Given (childReading T G f ps) := by
  refine ⟨?_,?_,?_⟩
  · rintro A B P Q (a | ⟨ix,rfl,_,rfl⟩) (b | ⟨iy,rfl,_,rfl⟩) j
    · exact gg.agree a b j
    · exact (gg.bare a j fun _ => rfl).elim
    · exact (gg.bare b j.symm fun _ => rfl).elim
    · exact dataStable (Meets.of j).2
  · rintro A P (a | ⟨ix,rfl,_,rfl⟩)
    · exact gg.closed a
    · exact dataClosed _
  · rintro A P B k (a | ⟨ix,rfl,_,rfl⟩) j e
    · exact (gg.bare a j e).elim
    · exact (Same.head j rfl (e default)).symm

section
variable [Inhabited ι] {T : Yuta.Typing.Table} {G : Reading ι} (gg : Hides G) {d : Sig} {f : Decl} (h : Declared d) (shut : d.holes = [])
  (fresh : Fresh d f.name) (un : Yuta.Typing.uniform f.params f.shape = true)
  (sc : familyScoped f.name f.shape = true) (pt : Yuta.Typing.ParamTypes d [] (f.shape.indices.take f.params))
  (is : Yuta.Typing.IndexTypes d (Yuta.Typing.context f.params f.shape) (f.shape.indices.drop f.params))
  (rows : ∀ row ∈ f.shape.rows, Yuta.Typing.RowTypes d f.shape.indices row.result (Yuta.Typing.context f.params f.shape) (row.fields.drop f.params))
  (ad : Adequate d T {} G)
include gg h shut fresh un sc pt is rows ad

omit gg shut ad in
theorem toAnon {g t a} (j : Types d g t a) : Types (anon d f) g t a := by
  have w := h.known.sends (e := anon d f) (θ := {}) ⟨rfl,fun _ _ _ => rfl⟩ (fun k g e => by rw [anonOld (noSelf h e)]; exact e) fun _ _ h => h
  simpa [SigMap.actId,SigMap.binderUnit] using w.typed (anonTidy h fresh un sc pt is rows) j

omit gg h shut sc pt is rows un [Inhabited ι] in
theorem anonAdequate : Adequate (anon d f) T (swap self f.name) G := by
  intro key g e s
  have ne : key ≠ self := by rintro rfl; simp [swap] at s; exact fresh.1 s
  rw [anonOld ne] at e
  exact ad key g e rfl

/-- The fundamental theorem for what the fields of `f` say. -/
theorem known {H : Reading ι} (good : Given H) (low : ∀ A P, G A P → H A P) {g t a} (j : Types d g t a) (w : Formed (anon d f) g)
    (s : Env ι) (v : Valid T G H s g) : ∃ P, Means T G H (image s a) P ∧ P (image s t) :=
  fundamental gg.toGiven good low (anonRegular h fresh un sc pt is rows shut) shut (swapClosed _ _) (anonAdequate fresh ad) _ t (Nat.le_refl _)
    (j.kept (swapKeeps h fresh)) (toAnon h fresh un sc pt is rows j) w s v

theorem smallOf {H : Reading ι} (good : Given H) (low : ∀ A P, G A P → H A P) {g a} (j : Types d g a (.univ 0)) (w : Formed (anon d f) g)
    (s : Env ι) (v : Valid T G H s g) : ∃ Q, Small T G (image s a) Q := by
  obtain ⟨_,p,m⟩ := known gg h shut fresh un sc pt is rows ad good low j w s v
  simp only [imageEq,runUniv] at p
  exact levelIff.mp (level good p m)

/-- The parameters of a family are values of the types it declares. -/
theorem paramContext {H K : Reading ι} (good : Given H) (low : ∀ A P, G A P → H A P) (gk : Given K) (lk : ∀ A P, G A P → K A P)
    {as g s xs} (t : Yuta.Typing.ParamTypes d g as) (w : Formed (anon d f) g) (v : Valid T G H s g)
    (a : Args (Means T G K) s (as.map Binder.index) xs) :
    Formed (anon d f) ((as.map Binder.index).reverse ++ g) ∧ Valid T G H (after s xs.reverse) ((as.map Binder.index).reverse ++ g) := by
  induction as generalizing g s xs with
  | nil => cases a; exact ⟨w,v⟩
  | cons a as ih =>
    cases a with
    | @cons _ _ Q x _ xs q hx r =>
      obtain ⟨⟨l,ty⟩,t⟩ := t
      obtain ⟨_,p,m⟩ := known gg h shut fresh un sc pt is rows ad good low ty w s v
      simp only [imageEq,runUniv] at p
      -- A declared type speaks of nothing that is given for a while, so both readings are one.
      obtain ⟨P,p⟩ := levelIff.mp (level good p m)
      cases q.unique gk (p.mono (fun _ _ => ⟨trivial,rfl⟩) lk)
      obtain ⟨a,b⟩ := ih t (.cons w (toAnon h fresh un sc pt is rows ty)) (v.bind (b := .index) (p.mono (fun _ _ => ⟨trivial,rfl⟩) low) hx) r
      rw [List.reverse_cons,after_append]
      refine ⟨by simpa using a,?_⟩
      rw [List.map_cons,List.reverse_cons,List.append_assoc]
      exact b

theorem indexOK {H : Reading ι} (good : Given H) (low : ∀ A P, G A P → H A P) {as g s} (t : Yuta.Typing.IndexTypes d g as) (w : Formed (anon d f) g)
    (v : Valid T G H s g) : TelOK (Small T G) s (as.map Binder.index) := by
  induction as generalizing g s with
  | nil => trivial
  | cons a as ih =>
    exact ⟨smallOf gg h shut fresh un sc pt is rows ad good low t.1 w s v,fun Q x q hx =>
      ih t.2 (.cons w (toAnon h fresh un sc pt is rows t.1)) (v.bind (q.lift low) hx)⟩

variable {ps : List (Tup ι)} (len : ps.length = f.params)
  (tele : TelOK (Small T G) (after base ps.reverse) ((f.shape.indices.drop f.params).map Binder.index))
include len tele

/-- Typed index lists whose parameters are untouched are good index lists. -/
theorem fineOf {g zs} {own : List (Tup ι)} (j : Insts d g [] (f.shape.indices.map Binder.index) zs) (w : Formed (anon d f) g)
    (v : Valid T G (childReading T G f ps) (after base (own ++ ps.reverse)) g) (keep : zs.take f.params = Yuta.Typing.paramVars f.params own.length) :
    Fine f.params (Small T G) f.shape ps (zs.map (image (after base (own ++ ps.reverse)))) := by
  have le := Yuta.Typing.uniformLength un
  have closed : ClosedTel 0 (f.shape.indices.map Binder.index) := by
    have := sc; simp only [familyScoped,Bool.and_eq_true] at this; exact fixedTel this.1.2
  have low : ∀ A P, G A P → childReading T G f ps A P := fun _ _ h => .inl h
  have a := argsOf (fun x _ _ j => known gg h shut fresh un sc pt is rows ad (childGiven gg f ps) low j w _ v) j closed
  rw [List.map_nil,show after (ι := ι) base [] = base from rfl,Yuta.Typing.indicesCut] at a
  have b := (Args.split a).2
  simp only [List.length_map,List.length_take,Nat.min_eq_left le] at b
  have here : Meets ((zs.map (image (after base (own ++ ps.reverse)))).take f.params) ps := by
    rw [← List.map_take,keep]
    intro i
    have := Yuta.Typing.paramValues (n := f.params) (xs := row i (ps ++ own.reverse)) (by simp; omega)
    simp only [row,List.length_map,List.length_append,List.length_reverse,len,Nat.add_sub_cancel_left] at this
    rw [rowImage,show row i (own ++ ps.reverse) = (row i (ps ++ own.reverse)).reverse by simp [row],this,← List.map_take,← len,List.take_left]
    exact .refl Conv.refl _
  exact ⟨here,Args.lower (childGiven gg f ps) (fun h => h.lift low) (Args.move (meansTame (childGiven gg f ps)) b (here.reverse.near _)) tele⟩

theorem rowsOK {res} : ∀ {fs g} {own : List (Tup ι)}, Yuta.Typing.RowTypes d f.shape.indices res g fs → Yuta.Typing.uniformFields f.params own.length fs = true →
    res.take f.params = Yuta.Typing.paramVars f.params (own.length+fs.length) → Formed (anon d f) g →
    Valid T G (childReading T G f ps) (after base (own ++ ps.reverse)) g →
    RowOK (Small T G) (Data f.params (Small T G) f.name f.shape) (Fine f.params (Small T G) f.shape ps) res (after base (own ++ ps.reverse)) fs := by
  have low : ∀ A P, G A P → childReading T G f ps A P := fun _ _ h => .inl h
  intro fs
  induction fs with
  | nil => intro g own t _ r w v; exact fineOf gg h shut fresh un sc pt is rows ad len tele t w v (by simpa using r)
  | cons x fs ih =>
    intro g own t u r w v
    cases x with
    | stored b =>
      refine ⟨smallOf gg h shut fresh un sc pt is rows ad (childGiven gg f ps) low t.1 w _ v,fun Q x q hx => ?_⟩
      exact ih (own := x::own) t.2 (by simpa [Yuta.Typing.uniformFields] using u) (by rw [r]; congr 1; simp; omega)
        (.cons w (toAnon h fresh un sc pt is rows t.1)) (v.bind (q.lift low) hx)
    | child m ix =>
      simp only [Yuta.Typing.uniformFields,Bool.and_eq_true,beq_iff_eq] at u
      have i := fineOf gg h shut fresh un sc pt is rows ad len tele t.1 w v u.1
      have found : (anon d f).find self = some {f with name := self} := by simp [anon,Sig.find,Yuta.Typing.Table.find,Sig.data]
      have all : Insts (anon d f) g [] (f.shape.indices.map Binder.index) ix := by
        have w := h.known.sends (e := anon d f) (θ := {}) ⟨rfl,fun _ _ _ => rfl⟩ (fun k g e => by rw [anonOld (noSelf h e)]; exact e) fun _ _ h => h
        simpa [SigMap.binderUnit] using t.1.sent w (anonTidy h fresh un sc pt is rows) ⟨rfl,fun _ _ _ => rfl⟩
      refine ⟨i,fun x hx => ih (own := x::own) t.2 (by simpa using u.2) (by rw [r]; congr 1; simp; omega)
        (.cons (l := 0) w (.fam found all)) (v.bind (.given (.inr ⟨_,?_,i,rfl⟩)) hx)⟩
      funext i; simp [image]
end

/-- Every accepted declaration is covered. -/
theorem adequate [Inhabited ι] {G : Reading ι} (gg : Hides G) {d : Sig} (h : Declared d) (shut : d.holes = []) :
    ∀ {T : Yuta.Typing.Table}, (∀ k f, d.find k = some f → T.find k = some f) → Adequate d T {} G := by
  induction h with
  | nil => intro T _ k f e; simp [Sig.find,Yuta.Typing.Table.find] at e
  | const => simp [Sig.const] at shut
  | @data d f h fresh un sc params indices rows ih =>
    intro T sub key g found _
    have old : ∀ k g, d.find k = some g → T.find k = some g := by
      intro k g e
      refine sub k g ?_
      rw [dataOld (by rintro rfl; rw [fresh.2.1] at e; cases e)]; exact e
    have ad := ih shut old
    by_cases ne : key = f.name
    · subst ne
      have : g = f := by simpa [Sig.find,Yuta.Typing.Table.find,Sig.data] using found.symm
      subst this
      refine ⟨sub _ _ found,fresh.1,fun K gk lk ps a => ?_⟩
      have le := Yuta.Typing.uniformLength un
      have len : ps.length = g.params := by have := a.length; simp at this; omega
      have v : ∀ {H : Reading ι}, Given H → (∀ A P, G A P → H A P) → Formed (anon d g) (Yuta.Typing.context g.params g.shape) ∧
          Valid T G H (after base ps.reverse) (Yuta.Typing.context g.params g.shape) := by
        intro H good low
        have := paramContext gg h shut fresh un sc params indices rows ad good low gk lk (g := []) (s := base) params .nil (fun _ _ h => by simp at h) a
        simpa [Yuta.Typing.context] using this
      obtain ⟨w,v₀⟩ := v gg.toGiven fun _ _ h => h
      have tele := indexOK gg h shut fresh un sc params indices rows ad gg.toGiven (fun _ _ h => h) indices w v₀
      refine ⟨len,tele,fun row mem => ?_⟩
      have kept := Yuta.Typing.uniformRow un mem
      exact rowsOK gg h shut fresh un sc params indices rows ad len tele (own := []) (rows row mem) kept.children
        (by rw [kept.result]; simp) w (v (childGiven gg g ps) fun _ _ h => .inl h).2
    · rw [dataOld ne] at found
      exact ad key g found rfl
end Yuta.Admission.Many
