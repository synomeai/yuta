import Yuta.Kernel.Parameters.Unique
import Yuta.Kernel.M1.Scopes

/-! Types that a declaration generates are types, in every context: indices,
fields, results, motives, branches. The proof reads them from the premises of
`Declared`, moved to the later signature. -/
namespace Param
open UK2 UK3 Expr
open M1.Total (restricted suffix localPrefix)

def TypeOf (d : Sig) (g : Ctx) (a : Expr) := ∃ l, Types d g a (.univ l)

/-! ## Later declarations change no older one -/

/-- `θ` renames only families that `d` does not know. -/
structure Keeps (d : Sig) (θ : SigMap) : Prop where
  glob : θ.glob = .global
  fams : ∀ k f, d.find k = some f → θ.fam k = k

theorem Keeps.closed {d θ} (w : Keeps d θ) : θ.Closed := by
  intro k s; rw [w.glob]; exact runGlobal _ _

section
variable {d e : Sig} {θ : SigMap}

theorem Types.kept {g t a} (w : Keeps d θ) (j : Types d g t a) : θ.act t = t := by
  induction j using Types.rec
    (motive_2 := fun _ _ _ xs _ => xs.map θ.act = xs)
    (motive_3 := fun _ _ _ _ _ _ cs _ => ∀ z ∈ cs, θ.act z.2.2 = z.2.2) with
  | global => rw [SigMap.act,w.glob]
  | var | univ => simp only [SigMap.act]
  | fam f _ ih | intro f _ _ ih => rw [SigMap.act,w.fams _ _ f,ih]
  | elim f routes arms _ _ _ _ _ _ a b c =>
    rw [SigMap.act,w.fams _ _ f,a,b]
    congr 1
    refine (List.map_congr_left fun x mem => ?_).trans (List.map_id _)
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
    exact c _ (List.mem_of_getElem? (zipAt (i := i) (List.getElem?_eq_getElem (by simp; omega))
      (zipAt (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem lt))))
  | conv _ _ ih => exact ih
  | nil => rfl
  | cons _ _ a b => simp only [List.map_cons,a,b]
  | empty => rename_i h; cases h
  | branch _ _ _ _ a b =>
    rename_i z h
    rcases List.mem_cons.mp h with rfl | h
    · exact a
    · exact b z h
  | _ => simp_all [SigMap.act]

theorem Insts.kept {g seen bs xs} (w : Keeps d θ) (j : Insts d g seen bs xs) : xs.map θ.act = xs := by
  induction bs generalizing seen xs with
  | nil => cases j; rfl
  | cons b bs ih => cases j with | cons a r => rw [List.map_cons,a.kept w,ih r]

theorem Insts.sent {g seen bs xs} (w : Sends d e θ) (t : Tidy e) (k : Keeps d θ) (j : Insts d g seen bs xs) :
    Insts e (g.map θ.binder) (seen.map θ.act) (bs.map θ.binder) xs := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons b bs ih =>
    cases j with
    | cons a r =>
      have h := w.typed t a
      rw [a.kept k,SigMap.actSub w.closed] at h
      have r' := ih r
      rw [List.map_cons,a.kept k] at r'
      exact .cons h r'

/-- Each type is one after the earlier binders. -/
def Tele (d : Sig) : Ctx → Ctx → Prop
  | _,[] => True
  | g,b::bs => TypeOf d g b.ty ∧ Tele d (b::g) bs

theorem Tele.append {g bs cs} (a : Tele d g bs) (b : Tele d (bs.reverse ++ g) cs) : Tele d g (bs ++ cs) := by
  induction bs generalizing g with
  | nil => exact b
  | cons x bs ih => exact ⟨a.1,ih a.2 (by simpa using b)⟩

theorem Tele.left {g bs cs} (a : Tele d g (bs ++ cs)) : Tele d g bs := by
  induction bs generalizing g with
  | nil => trivial
  | cons x bs ih => exact ⟨a.1,ih a.2⟩
theorem Tele.right {g bs cs} (a : Tele d g (bs ++ cs)) : Tele d (bs.reverse ++ g) cs := by
  induction bs generalizing g with
  | nil => exact a
  | cons x bs ih => simpa using ih a.2

theorem TypeOf.sent {g a} (w : Sends d e θ) (t : Tidy e) (k : Keeps d θ) (h : TypeOf d g a) : TypeOf e (g.map θ.binder) a := by
  obtain ⟨l,j⟩ := h
  have := w.typed t j
  rw [j.kept k,SigMap.act] at this
  exact ⟨l,this⟩

theorem TypeOf.bound {g} {b : Binder} (k : Keeps d θ) (h : TypeOf d g b.ty) : θ.binder b = b := by
  obtain ⟨l,j⟩ := h; simp only [SigMap.binder,j.kept k]

theorem Tele.sent {g bs} (w : Sends d e θ) (t : Tidy e) (k : Keeps d θ) (h : Tele d g bs) :
    Tele e (g.map θ.binder) bs ∧ bs.map θ.binder = bs := by
  induction bs generalizing g with
  | nil => exact ⟨trivial,rfl⟩
  | cons b bs ih =>
    obtain ⟨a,r⟩ := ih h.2
    rw [List.map_cons,h.1.bound k] at a
    exact ⟨⟨h.1.sent w t k,a⟩,by rw [List.map_cons,h.1.bound k,r]⟩
end

/-! ## What a column gives -/

/-- The declarations of `d`, typed in `d` itself. -/
structure Known (d : Sig) : Prop where
  tidy : Tidy d
  consts : ∀ k c, d.hole? k = some c → TypeOf d [] c.binding.ty
  indices : ∀ k f, d.find k = some f → Tele d [] (f.shape.indices.map Binder.index)
  rows : ∀ k f, d.find k = some f → ∀ row ∈ f.shape.rows, Tele d [] (row.fields.map (Field.binding k)) ∧
    Insts d (row.fields.map (Field.binding k)).reverse [] (f.shape.indices.map Binder.index) row.result

section
variable {d e : Sig} {θ : SigMap}

theorem Known.child {k f row m ix} (h : Known d) (found : d.find k = some f) (mem : row ∈ f.shape.rows) (w : Keeps d θ)
    (c : Field.child m ix ∈ row.fields) : ix.map θ.act = ix := by
  have t := (h.rows k f found row mem).1
  suffices ∀ (fs : List Field) g, Tele d g (fs.map (Field.binding k)) → .child m ix ∈ fs → ix.map θ.act = ix from this _ _ t c
  intro fs
  induction fs with
  | nil => simp
  | cons a fs ih =>
    intro g t c
    rcases List.mem_cons.mp c with rfl | c
    · obtain ⟨_,j⟩ := t.1
      have := j.kept w
      simp only [Field.binding,SigMap.act,Expr.fam.injEq] at this
      exact this.2
    · exact ih _ t.2 c

theorem Known.sends (h : Known d) (w : Keeps d θ) (fam : ∀ k f, d.find k = some f → e.find k = some f)
    (hole : ∀ k c, d.hole? k = some c → e.hole? k = some c) : Sends d e θ := by
  have one : Keeps d {} := ⟨rfl,fun _ _ _ => rfl⟩
  refine ⟨w.closed,?_,?_⟩
  · intro k c found s g
    obtain ⟨_,j⟩ := h.consts k c found
    rw [w.glob,j.kept w,show run s c.binding.ty = _ from fixedRun (n := 0) (h.tidy.consts k c found) s]
    exact .global (hole k c found)
  · intro k f found
    refine ⟨f,by rw [w.fams k f found]; exact fam k f found,rfl,?_,?_⟩
    · have := h.indices k f found
      suffices ∀ (as : List Expr) g, Tele d g (as.map Binder.index) → as = as.map θ.act from this _ _ (h.indices k f found)
      intro as
      induction as with
      | nil => simp
      | cons a as ih => intro g t; obtain ⟨⟨_,j⟩,r⟩ := t; rw [List.map_cons,show θ.act a = a from j.kept w,← ih _ r]
    · refine (List.map_id _).symm.trans (List.map_congr_left fun row mem => ?_)
      obtain ⟨a,b⟩ := h.rows k f found row mem
      have fields : row.fields.map θ.field = row.fields := by
        refine (List.map_congr_left fun x m => ?_).trans (List.map_id _)
        cases x with
        | child c ix => simp only [SigMap.field,h.child found mem w m,id]
        | stored b =>
          suffices ∀ (fs : List Field) g, Tele d g (fs.map (Field.binding k)) → .stored b ∈ fs → θ.binder b = b by
            simp only [SigMap.field,this _ _ a m,id]
          intro fs
          induction fs with
          | nil => simp
          | cons y fs ih =>
            intro g t c
            rcases List.mem_cons.mp c with rfl | c
            · exact t.1.bound w
            · exact ih _ t.2 c
      cases row
      simp only [SigMap.row,id,Row.mk.injEq] at *
      exact ⟨fields.symm,(b.kept w).symm⟩

theorem Known.later (h : Known d) (t : Tidy e) (fam : ∀ k f, d.find k = some f → e.find k = some f)
    (hole : ∀ k c, d.hole? k = some c → e.hole? k = some c) :
    (∀ k c, d.hole? k = some c → TypeOf e [] c.binding.ty) ∧
    (∀ k f, d.find k = some f → Tele e [] (f.shape.indices.map Binder.index) ∧ ∀ row ∈ f.shape.rows,
      Tele e [] (row.fields.map (Field.binding k)) ∧ Insts e (row.fields.map (Field.binding k)).reverse [] (f.shape.indices.map Binder.index) row.result) := by
  have one : Keeps d {} := ⟨rfl,fun _ _ _ => rfl⟩
  have w := h.sends one fam hole
  refine ⟨fun k c f => (h.consts k c f).sent w t one,fun k f found => ⟨((h.indices k f found).sent w t one).1,fun row mem => ?_⟩⟩
  obtain ⟨a,b⟩ := h.rows k f found row mem
  refine ⟨(a.sent w t one).1,?_⟩
  simpa [SigMap.binderUnit] using b.sent w t one
end

theorem paramTele {d g as} (h : ParamTypes d g as) : Tele d g (as.map Binder.index) := by
  induction as generalizing g with
  | nil => trivial
  | cons a as ih => exact ⟨h.1,ih h.2⟩
theorem indexTele {d g as} (h : IndexTypes d g as) : Tele d g (as.map Binder.index) := by
  induction as generalizing g with
  | nil => trivial
  | cons a as ih => exact ⟨⟨_,h.1⟩,ih h.2⟩

/-- The unknown type of a child becomes the family. -/
theorem rowTele {d e θ all res key f} (w : Sends d e θ) (t : Tidy e) (k : Keeps d θ) (name : θ.fam self = key)
    (found : e.find key = some f) (same : f.shape.indices = all) (id : (all.map Binder.index).map θ.binder = all.map Binder.index)
    {fs g} (h : RowTypes d all res g fs) : Tele e (g.map θ.binder) (fs.map (Field.binding key)) ∧
      Insts e ((fs.map (Field.binding key)).reverse ++ g.map θ.binder) [] (all.map Binder.index) res := by
  induction fs generalizing g with
  | nil =>
    refine ⟨trivial,?_⟩
    have := Insts.sent w t k h
    rwa [id] at this
  | cons a fs ih =>
    cases a with
    | stored b =>
      obtain ⟨x,y⟩ := ih h.2
      have s : TypeOf d g b.ty := ⟨_,h.1⟩
      rw [List.map_cons,s.bound k] at x y
      exact ⟨⟨s.sent w t k,x⟩,by simpa [Field.binding] using y⟩
    | child m ix =>
      obtain ⟨x,y⟩ := ih h.2
      have ch := Insts.sent w t k h.1
      rw [id] at ch
      have e1 : θ.binder ⟨m,.fam self ix⟩ = ⟨m,.fam key ix⟩ := by
        simp only [SigMap.binder,SigMap.act,name,h.1.kept k]
      rw [List.map_cons,e1] at x y
      exact ⟨⟨⟨_,.fam found (by rw [same]; exact ch)⟩,x⟩,by simpa [Field.binding] using y⟩

theorem Declared.known {d} (h : Declared d) : Known d := by
  induction h with
  | nil => exact ⟨Declared.nil.tidy,by simp [Sig.hole?],by simp [Sig.find,Table.find],by simp [Sig.find,Table.find]⟩
  | @const d l c h fresh fix ty ih =>
    have t := (Declared.const h fresh fix ty).tidy
    have fam : ∀ k f, d.find k = some f → (d.const c).find k = some f := fun _ _ h => h
    have hole : ∀ k a, d.hole? k = some a → (d.const c).hole? k = some a := by
      intro k a h
      have : c.name ≠ k := by rintro rfl; rw [fresh.2.2] at h; cases h
      unfold Sig.hole? Sig.const at *
      rw [List.find?_cons,show (c.name == k) = false by simpa using this]; exact h
    obtain ⟨a,b⟩ := ih.later t fam hole
    refine ⟨t,fun k e h => ?_,fun k f h => (b k f h).1,fun k f h => (b k f h).2⟩
    have h' := h
    unfold Sig.hole? Sig.const at h
    rw [List.find?_cons] at h
    split at h
    · cases h
      have one : Keeps d {} := ⟨rfl,fun _ _ _ => rfl⟩
      exact TypeOf.sent (g := []) (ih.sends one fam hole) t one ⟨_,ty⟩
    · exact a k e h
  | @data d f h fresh un sc params indices rows ih =>
    have t := (Declared.data h fresh un sc params indices rows).tidy
    have fam : ∀ k g, d.find k = some g → (d.data f).find k = some g := by
      intro k g h
      have : f.name ≠ k := by rintro rfl; rw [fresh.2.1] at h; cases h
      unfold Sig.find Table.find Sig.data at *
      rw [List.find?_cons,show (f.name == k) = false by simpa using this]; exact h
    have hole : ∀ k a, d.hole? k = some a → (d.data f).hole? k = some a := fun _ _ h => h
    have ad := adequate h (T := d.fams) fun _ _ h => h
    obtain ⟨a,b⟩ := ih.later t fam hole
    let θ : SigMap := {fam := fun k => if k = self then f.name else k}
    have k : Keeps d θ := ⟨rfl,fun k g h => ite_eq_right (ad.fams k g h).2.1⟩
    have w := ih.sends k fam hole
    have itself : (d.data f).find f.name = some f := by simp [Sig.find,Table.find,Sig.data]
    have p := (paramTele params).sent w t k
    have le := uniformLength un
    have ctx : (context f.params f.shape).map θ.binder = context f.params f.shape := by
      simp only [context,List.map_reverse,p.2]
    have i := (indexTele indices).sent w t k
    rw [ctx] at i
    have whole : f.shape.indices.map Binder.index = (f.shape.indices.take f.params).map Binder.index ++ (f.shape.indices.drop f.params).map Binder.index := by
      rw [← List.map_append,List.take_append_drop]
    have ids : (f.shape.indices.map Binder.index).map θ.binder = f.shape.indices.map Binder.index := by
      rw [whole,List.map_append,p.2,i.2]
    have new : Tele (d.data f) [] (f.shape.indices.map Binder.index) ∧ ∀ row ∈ f.shape.rows,
        Tele (d.data f) [] (row.fields.map (Field.binding f.name)) ∧
        Insts (d.data f) (row.fields.map (Field.binding f.name)).reverse [] (f.shape.indices.map Binder.index) row.result := by
      refine ⟨by rw [whole]; exact p.1.append (by simpa [context] using i.1),fun row mem => ?_⟩
      have kept := uniformRow un mem
      have cut : row.fields.map (Field.binding f.name) =
          (f.shape.indices.take f.params).map Binder.index ++ (row.fields.drop f.params).map (Field.binding f.name) := by
        conv => lhs; rw [← List.take_append_drop f.params row.fields,List.map_append,kept.fields,List.map_map]
        rfl
      obtain ⟨x,y⟩ := rowTele w t k (by simp [θ]) itself rfl ids (rows row mem)
      rw [ctx] at x y
      rw [cut]
      refine ⟨p.1.append (by simpa [context] using x),?_⟩
      rw [List.reverse_append]; exact y
    refine ⟨t,a,fun key g h => ?_,fun key g h => ?_⟩
    · rcases Table.findCons h with ⟨rfl,rfl⟩ | ⟨_,h⟩
      · exact new.1
      · exact (b key g h).1
    · rcases Table.findCons h with ⟨rfl,rfl⟩ | ⟨_,h⟩
      · exact new.2
      · exact (b key g h).2

theorem Types.args {d : Sig} {g k f xs a} (found : d.find k = some f) (j : Types d g (.fam k xs) a) :
    Insts d g [] (f.shape.indices.map Binder.index) xs := by
  generalize e : Expr.fam k xs = t at j
  induction j using Types.rec (motive_2 := fun _ _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | fam h i => cases e; cases found.symm.trans h; exact i
  | conv _ _ ih => exact ih e
  | nil | cons | empty | branch => trivial
  | _ => contradiction

/-! ## Generated types -/

/-- The types of a telescope at any values. -/
def Telescope (d : Sig) (g : Ctx) : List Expr → Ctx → Prop
  | _,[] => True
  | seen,b::bs => TypeOf d g (UK2.subst seen b.ty) ∧ ∀ x, Types d g x (UK2.subst seen b.ty) → Telescope d g (x::seen) bs

/-- A motive at the parameters `ps`. -/
abbrev Decl.motive (f : Decl) (k : String) (ps : List Expr) (l : Nat) : Expr :=
  given .many [] (f.shape.indices.take f.params) ps (UK2.subst ps.reverse (motiveTy k f l))
abbrev Decl.arm (f : Decl) (k : String) (ps : List Expr) (s : Branch) (j : Nat) (r : Row) (m : Expr) : Expr :=
  given .once [] (f.shape.indices.take f.params) ps (s.expected k j r m)

structure Schema (d : Sig) : Prop where
  consts : ∀ g k c, d.hole? k = some c → TypeOf d g c.binding.ty
  indices : ∀ g k f, d.find k = some f → Telescope d g [] (f.shape.indices.map Binder.index)
  fields : ∀ g k f, d.find k = some f → ∀ r ∈ f.shape.rows, Telescope d g [] (r.fields.map (Field.binding k))
  result : ∀ g k f, d.find k = some f → ∀ r ∈ f.shape.rows, ∀ xs, Insts d g [] (r.fields.map (Field.binding k)) xs →
    TypeOf d g (.fam k (r.result.map (UK2.subst xs.reverse)))
  motive : ∀ g k f, d.find k = some f → ∀ ps, Insts d g [] ((f.shape.indices.take f.params).map Binder.index) ps → ∀ l,
    TypeOf d g (f.motive k ps l)
  arm : ∀ g k f, Formed d g → d.find k = some f → ∀ ps, Insts d g [] ((f.shape.indices.take f.params).map Binder.index) ps →
    ∀ m l, Types d g m (f.motive k ps l) → ∀ r i, f.shape.rows[i]? = some r → ∀ bits s, branchScope f.params k ps r bits m = .ok s →
    TypeOf d g (f.arm k ps s i r m)
  target : ∀ g k f, d.find k = some f → ∀ m l x ix, Types d g m (f.motive k (ix.take f.params) l) →
    TypeOf d g (.fam k ix) → Types d g x (.fam k ix) → TypeOf d g (apps m (ix ++ [x]))

section
variable {d : Sig} {g : Ctx}

theorem Maps.more {ys h x} {b : Binder} (w : Maps d (plug ys) g h) (j : Types d h x (UK2.subst ys b.ty)) :
    Maps d (plug (x::ys)) (b::g) h := by
  rw [← plugSnoc]
  intro i a u
  cases i with
  | zero => simp at u; subst a; rw [snocLift,runPlug]; exact j
  | succ i => rw [← lift_add (i+1) 1,snocLift]; exact w i a u

theorem Insts.maps {ys h bs xs} (w : Maps d (plug ys) g h) (j : Insts d h ys bs xs) :
    Maps d (plug (xs.reverse ++ ys)) (bs.reverse ++ g) h := by
  induction bs generalizing ys g xs with
  | nil => cases j; exact w
  | cons b bs ih =>
    cases j with
    | cons a r =>
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (w.more a) r

theorem noMaps {h} : Maps d (plug []) [] h := by simp [Maps]

theorem Insts.along (sig : Tidy d) {s h seen bs xs} (w : Maps d s g h) (j : Insts d g seen bs xs) :
    Insts d h (seen.map (run s)) (tel (raises s seen.length) bs) (xs.map (run s)) := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons b bs ih =>
    cases j with
    | cons a r =>
      have l := substitution sig a w
      rw [runSub] at l
      exact .cons l (ih r)

theorem Insts.atIndices (sig : Tidy d) {k f s h xs} (u : d.find k = some f) (w : Maps d s g h)
    (j : Insts d g [] (f.shape.indices.map Binder.index) xs) : Insts d h [] (f.shape.indices.map Binder.index) (xs.map (run s)) := by
  have l := j.along sig w
  simp only [List.length_nil,raises,telIndex,sig.indices u] at l
  exact l

theorem Tele.scope (sig : Tidy d) {h ys bs} (i : Tele d g bs) (w : Maps d (plug ys) g h) : Telescope d h ys bs := by
  induction bs generalizing g ys with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨⟨l,j⟩,r⟩ := i
    exact ⟨⟨l,by simpa [runPlug] using substitution sig j w⟩,fun _ j => ih r (w.more j)⟩

theorem useTele {seen bs xs k a t} (u : Insts d g seen bs xs) (j : Types d g t (UK2.subst seen (tele k bs a))) :
    Types d g (apps t xs) (UK2.subst (xs.reverse ++ seen) a) := by
  induction bs generalizing seen xs t with
  | nil => cases u; exact j
  | cons b bs ih =>
    cases u with
    | @cons _ x _ _ _ _ head tail =>
      rw [← runPlug,show tele k (b::bs) a = .pi k b.mode b.ty (tele k bs a) from rfl,runPi,runPlug] at j
      have next := Types.app j (.refl _) (x := x) (.cons (by simpa using head) .nil)
      rw [openOne] at next
      rw [List.reverse_cons,List.append_assoc]
      exact ih tail next

theorem closeTele {bs a} (k : YutaUsage.Calls) (i : Tele d g bs) (j : TypeOf d (bs.reverse ++ g) a) : TypeOf d g (tele k bs a) := by
  induction bs generalizing g with
  | nil => exact j
  | cons b bs ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at j
    obtain ⟨_,u⟩ := ih i.2 j
    obtain ⟨_,v⟩ := i.1
    exact ⟨_,.pi v u⟩

theorem givenTyped (sig : Tidy d) (c : YutaUsage.Calls) {a} (h : TypeOf d g a) : ∀ {Ps ps seen}, Telescope d g seen (Ps.map Binder.index) →
    Insts d g seen (Ps.map Binder.index) ps → TypeOf d g (given c seen Ps ps a)
  | [],_,_,_,_ => by simpa [given] using h
  | P::Ps,_,seen,t,.cons x r => by
    obtain ⟨_,j⟩ := givenTyped sig c h (t.2 _ x) r
    obtain ⟨_,i⟩ := t.1
    have w := weaken sig j (.index (UK2.subst seen P))
    rw [← runShift,runUniv,runShift] at w
    exact ⟨_,.pi i w⟩

theorem motiveTele (key : String) (f : Decl) (l : Nat) : motiveTy key f l = tele .many ((f.shape.indices.drop f.params).map Binder.index)
    (.pi .many .index (.fam key ((List.range f.shape.indices.length).reverse.map Expr.var)) (.univ l)) := by
  unfold motiveTy tele; rw [List.foldr_map]; rfl

theorem indicesCut (f : Decl) : f.shape.indices.map Binder.index =
    (f.shape.indices.take f.params).map Binder.index ++ (f.shape.indices.drop f.params).map Binder.index := by
  rw [← List.map_append,List.take_append_drop]

theorem Insts.params {f : Decl} {ix} (le : f.params ≤ f.shape.indices.length) (i : Insts d g [] (f.shape.indices.map Binder.index) ix) :
    Insts d g [] ((f.shape.indices.take f.params).map Binder.index) (ix.take f.params) ∧
    Insts d g (ix.take f.params).reverse ((f.shape.indices.drop f.params).map Binder.index) (ix.drop f.params) := by
  rw [indicesCut] at i
  have := i.split
  simpa [Nat.min_eq_left le] using this

theorem useMotive {k} {f : Decl} {m l ix x} (le : f.params ≤ f.shape.indices.length) (j : Types d g m (f.motive k (ix.take f.params) l))
    (i : Insts d g [] (f.shape.indices.map Binder.index) ix) (z : Types d g x (.fam k ix)) :
    Types d g (apps m (ix ++ [x])) (.univ l) := by
  obtain ⟨a,b⟩ := i.params le
  have m' := applyGiven j a .nil (.refl _)
  rw [motiveTele] at m'
  have p := useTele b m'
  have order : (ix.drop f.params).reverse ++ (ix.take f.params).reverse = ix.reverse := by
    rw [← List.reverse_append,List.take_append_drop]
  rw [order,← runPlug,runPi,runFam,runUniv,runPlug,indexVars ix _ (by simpa using instLength i)] at p
  have t := Types.app p (.refl _) (x := x) (.cons (by simpa using z) .nil)
  have whole : apps (apps m (ix.take f.params)) (ix.drop f.params) = apps m ix := by
    unfold apps; rw [← List.foldl_append,List.take_append_drop]
  rw [whole] at t
  simpa [apps,← runPlug] using t

theorem variables {bs n seen} (fix : scopedTel n bs = true) (ok : ∀ i, i < n → (seen : List Expr)[i]? = some (.var (i+bs.length))) :
    Insts d (bs.reverse ++ g) seen bs ((List.range bs.length).reverse.map Expr.var) := by
  induction bs generalizing n seen g with
  | nil => exact .nil
  | cons b bs ih =>
    simp only [scopedTel,Bool.and_eq_true] at fix
    simp only [List.length_cons,List.range_succ,List.reverse_append,List.reverse_cons,List.append_assoc]
    refine .cons ?_ (ih fix.2 ?_)
    · rw [restricted fix.1 ok]
      apply Types.var (b := b)
      rw [List.getElem?_append_right (by simp)]
      simp
    · intro i l
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem?_cons_succ,ok i (by omega)]
        simp only [List.length_cons]; congr 2; omega

theorem shiftMap (g extra : Ctx) : Maps d (fun i => .var (i+extra.length)) g (extra ++ g) := by
  intro i b e
  rw [runShift,lift_add,Nat.add_right_comm]
  exact .var (b := b) (by simp [List.getElem?_append_right,e])

/-- One more field: its binders are pushed, and it joins the fields seen. -/
theorem moved {ps : Ctx} {s : Branch} (sig : Tidy d) (fix : scopedTel 0 ps = true)
    (p : Insts d (s.ctx ++ g) [] ps s.originals.reverse) (b : Binder) (fixed : fixedAt ps.length b.ty = true) (modes) (ex : Ctx)
    (pos : ∃ mode, ex[ex.length-1]? = some (⟨mode,(s.arg b).ty⟩ : Binder)) :
    Insts d ((s.push ex modes).ctx ++ g) [] (ps ++ [b]) (s.push ex modes).originals.reverse := by
  have u := p.along sig (shiftMap _ ex)
  simp only [List.map_nil,List.length_nil,raises,runShift,List.map_reverse] at u
  rw [show tel (fun i => .var (i+ex.length)) ps = ps from fixedTel fix _] at u
  simp only [Branch.push,List.append_assoc,List.reverse_cons]
  apply Insts.append u
  apply Insts.cons _ Insts.nil
  simp only [List.reverse_reverse,List.append_nil]
  have len : s.originals.length = ps.length := by simpa using instLength p
  obtain ⟨m,z⟩ := pos
  have lt := List.getElem?_eq_some_iff.mp z |>.1
  have v := Types.var (d := d) (g := ex ++ (s.ctx ++ g)) (i := ex.length-1) (b := ⟨m,(s.arg b).ty⟩)
    (by rw [List.getElem?_append_left lt]; exact z)
  change Types _ _ _ (lift _ (UK2.subst s.originals b.ty)) at v
  rw [show ex.length - 1 + 1 = ex.length by omega,← runShift,runSub,runShift,len,fixedRun fixed] at v
  exact v

theorem closeCtx {xs : Ctx} {t} (formed : Formed d (xs ++ g)) (a : TypeOf d (xs ++ g) t) :
    TypeOf d g (xs.foldl (fun t b => .pi .once b.mode b.ty t) t) := by
  induction xs generalizing t with
  | nil => exact a
  | cons b bs ih =>
    cases formed with
    | cons w j => obtain ⟨l,h⟩ := a; exact ih w ⟨_,.pi j h⟩

theorem Tidy.shiftMotive (sig : Tidy d) {k f m l ps} (h : d.find k = some f) (len : ps.length = f.params)
    (j : Types d g m (f.motive k ps l)) (ex : Ctx) :
    Types d (ex ++ g) (lift ex.length m) (f.motive k (ps.map (lift ex.length)) l) := by
  have v := substitution sig j (shiftMap _ ex)
  rw [runGiven,runSub,List.length_reverse,len,sig.motive h,runShift,typesTake] at v
  simp only [List.map_nil,List.length_nil,raises,sig.indices h,List.map_reverse,runShift] at v
  exact v

/-- The binders of a branch are types, and give values for its fields. -/
theorem growTyped {k f m l s} {fs : List Field} {bits out ps qs} (sig : Tidy d) (h : d.find k = some f)
    (len : qs.length = f.params) (j : Types d g m (f.motive k qs l)) (form : Formed d (Branch.ctx s ++ g))
    {own : List Expr} (org : s.originals = own ++ (qs.map (lift s.ctx.length)).reverse) (uni : uniformFields f.params own.length fs = true)
    (p : Insts d (s.ctx ++ g) [] ps s.originals.reverse) (fix : scopedTel 0 (ps ++ fs.map (Field.binding k)) = true)
    (t : Tele d ps.reverse (fs.map (Field.binding k))) (v : UK2.grow k m s fs bits = .ok out) :
    Formed d (out.ctx ++ g) ∧ Insts d (out.ctx ++ g) [] (ps ++ fs.map (Field.binding k)) out.originals.reverse ∧
      ∃ own, out.originals = own ++ (qs.map (lift out.ctx.length)).reverse := by
  induction fs generalizing s ps bits own with
  | nil => cases bits with
    | cons => contradiction
    | nil => cases v; simpa using And.intro form ⟨p,_,org⟩
  | cons a fs ih =>
    cases bits with
    | nil => contradiction
    | cons b bits =>
      let arg := a.binding k
      obtain ⟨la,ta⟩ := t.1
      have u := substitution sig ta (show Maps d (plug s.originals) ps.reverse (s.ctx ++ g) by
        simpa using Insts.maps (g := []) noMaps p)
      rw [runUniv,runPlug] at u
      have fix' := suffix fix
      simp only [Nat.zero_add,List.map_cons,scopedTel,Bool.and_eq_true] at fix'
      have rest : uniformFields f.params (own.length+1) fs = true := by
        cases a with
        | stored => simpa [uniformFields] using uni
        | child => simp only [uniformFields,Bool.and_eq_true] at uni; exact uni.2
      have next : ∀ ex modes, 0 < ex.length → Formed d (ex ++ (s.ctx ++ g)) →
          (∃ mode, ex[ex.length-1]? = some (⟨mode,(s.arg arg).ty⟩ : Binder)) →
          UK2.grow k m (s.push ex modes) fs bits = .ok out →
          Formed d (out.ctx ++ g) ∧ Insts d (out.ctx ++ g) [] (ps ++ (a::fs).map (Field.binding k)) out.originals.reverse ∧
            ∃ own, out.originals = own ++ (qs.map (lift out.ctx.length)).reverse := by
        intro ex modes _ w z q
        have z' := moved sig (localPrefix fix) p arg fix'.1 modes ex z
        have target := ih (s := s.push ex modes) (ps := ps ++ [arg]) (bits := bits)
          (own := .var (ex.length-1) :: own.map (lift ex.length))
          (by simpa [Branch.push] using w)
          (by simp only [Branch.push,org,List.map_append,List.cons_append,List.map_reverse,List.map_map,List.length_append]
              congr 4; funext x; simp [lift_add,Nat.add_comm])
          (by simpa using rest) z' (by simpa [arg] using fix) (by simpa [arg] using t.2) q
        simpa [arg] using target
      cases b with
      | false => exact next [s.arg arg] [] (by simp) (.cons form u) ⟨_,rfl⟩ v
      | true =>
        cases a with
        | stored => contradiction
        | child mode ix =>
          let x := s.arg ⟨mode,.fam k ix⟩
          have ux : Types d (s.ctx ++ g) x.ty (.univ la) := u
          have eq : x.ty = .fam k (ix.map (UK2.subst s.originals)) := by simp [x,Branch.arg,← runPlug]
          have y := weaken sig ux ⟨keep x.mode,x.ty⟩
          rw [eq,← runShift,runFam,runUniv,runShift] at y
          have args : Insts d (⟨keep x.mode,.fam k (ix.map (UK2.subst s.originals))⟩::(s.ctx ++ g)) [] (f.shape.indices.map Binder.index)
              ((ix.map (UK2.subst s.originals)).map (lift 1)) := by
            exact y.args h
          have mm := sig.shiftMotive h len j (⟨keep x.mode,x.ty⟩::s.ctx)
          have vx := Types.var (d := d) (g := ⟨keep x.mode,x.ty⟩::(s.ctx ++ g)) (i := 0) (b := ⟨keep x.mode,x.ty⟩) rfl
          rw [show (Binder.mk (keep x.mode) x.ty).ty = x.ty from rfl,eq,← runShift,runFam,runShift] at vx
          simp only [uniformFields,Bool.and_eq_true,beq_iff_eq] at uni
          have front : ((ix.map (UK2.subst s.originals)).map (lift 1)).take f.params = qs.map (lift (s.ctx.length+1)) := by
            rw [← List.map_take,← List.map_take,uni.1,org,paramSeen (by simpa using len),List.map_map]
            congr 1; funext x; simp [lift_add]
          rw [eq] at mm
          have why := useMotive (uniformLength (sig.fams _ _ h).1) (by rw [front]; exact mm) args vx
          have hyp : Types d (⟨keep x.mode,x.ty⟩::(s.ctx ++ g)) (s.ih m ix) (.univ l) := by
            rw [eq]
            simpa [Branch.ih,List.map_map,Function.comp_def] using why
          exact next (x.descend (s.ih m ix)) [mode] (by simp [Binder.descend]) (.cons (.cons form ux) hyp) ⟨_,rfl⟩ v
end

theorem Known.schema {d} (h : Known d) : Schema d := by
  have sig := h.tidy
  have closed : ∀ {g a}, TypeOf d [] a → TypeOf d g a := by
    rintro g a ⟨l,j⟩
    have := substitution (h := g) sig j (s := .var) (by simp [Maps])
    rw [idRun] at this; exact ⟨l,this⟩
  have motive : ∀ g k f, d.find k = some f → ∀ ps, Insts d g [] ((f.shape.indices.take f.params).map Binder.index) ps → ∀ l,
      TypeOf d g (f.motive k ps l) := by
    intro g k f found ps i l
    have t := h.indices k f found
    have t' := t
    rw [indicesCut] at t
    refine givenTyped sig _ ?_ (t.left.scope sig noMaps) i
    have scope := (sig.fams _ _ found).2
    simp only [familyScoped,Bool.and_eq_true] at scope
    have full : TypeOf d ((f.shape.indices.take f.params).map Binder.index).reverse (motiveTy k f l) := by
      rw [motiveTele]
      refine closeTele _ (by simpa using t.right) ?_
      rw [← List.reverse_append,← indicesCut]
      refine ⟨_,.pi (.fam found ?_) .univ⟩
      simpa only [List.length_map,List.append_nil] using variables (d := d) (g := []) (seen := []) scope.1.2 (by simp)
    obtain ⟨_,j⟩ := full
    have s := substitution sig j (show Maps d (plug ps.reverse) _ g by simpa using Insts.maps (g := []) noMaps i)
    rw [runUniv,runPlug] at s
    exact ⟨_,s⟩
  refine ⟨fun g k c f => closed (h.consts k c f),fun g k f found => (h.indices k f found).scope sig noMaps,
    fun g k f found r mem => (h.rows k f found r mem).1.scope sig noMaps,?_,motive,?_,?_⟩
  · intro g k f found r mem xs a
    have p := (h.rows k f found r mem).2
    exact ⟨0,.fam found (by simpa [runPlug] using p.atIndices sig found (show Maps d (plug xs.reverse) _ g by simpa using Insts.maps (g := []) noMaps a))⟩
  · intro g k f form found ps i m l j r n atRow bits s built
    have mem := List.mem_of_getElem? atRow
    obtain ⟨un,scope⟩ := sig.fams _ _ found
    have le := uniformLength un
    have kept := uniformRow un mem
    have t := h.indices k f found
    rw [indicesCut] at t
    refine givenTyped sig _ ?_ (t.left.scope sig noMaps) i
    obtain ⟨fieldTele,v⟩ := h.rows k f found r mem
    simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at scope
    have len : ps.length = f.params := by have := instLength i; simp at this; omega
    obtain ⟨_,_,grow⟩ := scopeOK built
    have cut : r.fields.map (Field.binding k) =
        (f.shape.indices.take f.params).map Binder.index ++ (r.fields.drop f.params).map (Field.binding k) := by
      conv => lhs; rw [← List.take_append_drop f.params r.fields,List.map_append,kept.fields,List.map_map]
      rfl
    have fix := (scope.2 r mem).2
    rw [cut] at fix fieldTele
    obtain ⟨ctx,p,own,org⟩ := growTyped (s := {originals := ps.reverse}) (own := []) sig found len j form (by simp [show lift 0 = id from funext lift_zero]) kept.children
      (by simpa using i) fix (by simpa using fieldTele.right) grow
    rw [← cut] at p
    have a := v.atIndices sig found (show Maps d (plug s.originals) _ (s.ctx ++ g) by simpa using Insts.maps (g := []) noMaps p)
    rw [runPlug] at a
    have z := Types.intro found atRow p
    rw [List.reverse_reverse] at z
    have size : s.originals.length = r.fields.length := by have := instLength p; simpa using this
    have front : (r.result.map (UK2.subst s.originals)).take f.params = ps.map (lift s.ctx.length) := by
      rw [← List.map_take,kept.result]
      have l : r.fields.length - f.params = own.length := by rw [← size,org]; simp; omega
      rw [l,org,paramSeen (by simpa using len)]
    exact closeCtx ctx ⟨_,useMotive le (by rw [front]; exact sig.shiftMotive found len j s.ctx) a z⟩
  · intro g k f found m l x ix j a z
    obtain ⟨_,y⟩ := a
    exact ⟨_,useMotive (uniformLength (sig.fams _ _ found).1) j (y.args found) z⟩

#print axioms Known.schema
end Param
