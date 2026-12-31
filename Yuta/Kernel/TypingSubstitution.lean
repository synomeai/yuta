import Yuta.Kernel.Support
import Yuta.Kernel.Induction
import Yuta.Kernel.FamilyNormalization
import Yuta.Kernel.SigAction

/-! Typing survives a map `θ` of the declarations together with a map `s` of
the variables. Weakening, substitution, filling a hole, unfolding and linking
are instances. A type whose constructors are not known may get some, if no term
takes a value of it apart. -/
namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

theorem Declared.tidy {d} (h : Declared d) : Tidy d := by
  have ad := adequate h (T := d.fams) fun _ _ h => h
  exact ⟨fun k c h => (ad.consts k c h).1,fun k f h => by
    obtain ⟨_,_,un,sc,_⟩ := ad.fams k f h; exact ⟨un,sc⟩⟩

theorem Ordered.uniformZero (f : Family) : uniform 0 f = true := by
  have fields (fs : List Field) (n : Nat) : uniformFields 0 n fs = true := by
    induction fs generalizing n with
    | nil => rfl
    | cons x _ ih => cases x <;> simp [uniformFields,paramVars,ih]
  simp [uniform,isParams,fields,paramVars]

theorem uniformRows {n : Nat} {f : Family} {row} (h : uniform n f = true) (m : row ∈ f.rows) : n ≤ row.fields.length :=
  (uniformRow h m).length (uniformLength h)

section
variable {d : Sig} (t : Tidy d) {key : String} {f : Decl} (found : d.find key = some f)
include t found

theorem Tidy.indices (s : Sub) : types s f.shape.indices = f.shape.indices := by
  have h := (t.fams _ _ found).2
  simp only [familyScoped,Bool.and_eq_true] at h
  have := fixedTel h.1.2 s
  exact indexInj ((telIndex s _).symm.trans this)

theorem Tidy.motive (s : Sub) (l : Nat) : run (raises s f.params) (motiveTy key f l) = motiveTy key f l :=
  motiveFixed (t.fams _ _ found).2 (uniformLength (t.fams _ _ found).1) s l

/-- The facts about a constructor that a branch needs. -/
def Neat (key : String) (n : Nat) (row : Row) : Prop :=
  scopedTel 0 (row.fields.map (Field.binding key)) = true ∧ rowClosed row = true ∧ n ≤ row.fields.length

theorem Tidy.neat {row} (mem : row ∈ f.shape.rows) : Neat key f.params row := by
  obtain ⟨un,h⟩ := t.fams _ _ found
  simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨(h.2 row mem).2,(h.2 row mem).1,uniformRows un mem⟩
end

theorem neatZip {key : String} {n : Nat} {rs : List Row} (h : ∀ row ∈ rs, Neat key n row) (p : Routes) (bs : List Expr) :
    ∀ z ∈ rs.zipIdx.zip (p.zip bs), Neat key n z.1.1 := by
  intro z mem
  exact h _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.of_mem_zip mem).1))


def Maps (d : Sig) := ContextMap (Types d)

/-- A signature map preserves declarations. Families marked by `abs` have
no source constructors yet. With `nothing`, every row must be preserved. -/
structure Links (abs : String → Bool) (d e : Sig) (θ : SigMap) (R : Resolution := Selected) : Prop where
  closed : θ.Closed
  consts : ∀ k c, R d k c → ∀ (s : Sub) h, TypesWith R e h (θ.glob k) (run s (θ.act c.binding.ty))
  families : ∀ key f, d.find key = some f → ∃ f', e.find (θ.fam key) = some f' ∧ f'.params = f.params ∧
    f'.shape.indices = f.shape.indices.map θ.act ∧
    (if abs key then f.shape.rows = [] else f'.shape.rows = f.shape.rows.map θ.row)

/-- Every constructor is known. -/
def nothing (_ : String) : Bool := false

theorem Links.unit {d} (t : Tidy d) : Links nothing d d {} := by
  refine ⟨fun _ _ => runGlobal _ _,?_,fun key f h => ⟨f,h,rfl,by simp [SigMap.actUnit],by simp [nothing,SigMap.rowUnit]⟩⟩
  intro k c h s g
  rw [SigMap.actUnit,id_eq,show run s c.binding.ty = _ from fixedRun (n := 0) (t.consts k c h) s]
  exact .global h

theorem onScope {θ : SigMap} (cl : θ.Closed) {n key ps row bits m s} (h : branchScope n key ps row bits m = .ok s) :
    branchScope n (θ.fam key) (ps.map θ.act) (θ.row row) bits (θ.act m) = .ok (θ.branch s) := by
  obtain ⟨a,b,c⟩ := scopeOK h
  refine scopeOf a (by simpa [SigMap.row] using b) ?_
  have := SigMap.onGrow cl c
  simpa [SigMap.branch,SigMap.row,List.map_drop,List.map_reverse] using this

theorem onMotive {θ : SigMap} {key l} {f f' : Decl} (p : f'.params = f.params)
    (same : f'.shape.indices = f.shape.indices.map θ.act) :
    θ.act (motiveTy key f l) = motiveTy (θ.fam key) f' l := by
  unfold motiveTy
  simp only [SigMap.actIndices,same,p]
  simp [SigMap.act,List.map_map,Function.comp_def,List.map_drop]

theorem actGiven {θ : SigMap} (cl : θ.Closed) (k) (seen Ps ps : List Expr) (t : Expr) :
    θ.act (given k seen Ps ps t) = given k (seen.map θ.act) (Ps.map θ.act) (ps.map θ.act) (θ.act t) := by
  induction Ps generalizing seen ps with
  | nil => simp [given]
  | cons P Ps ih => cases ps with
    | nil => simp [given]
    | cons p ps => simp only [given,List.map_cons,SigMap.act,SigMap.actSub cl,SigMap.actLift cl,ih]

theorem Idle.act {n t} (h : Idle n t) {θ : SigMap} (cl : θ.Closed) : Idle n (θ.act t) := by
  induction h with
  | zero => exact .zero
  | succ _ ih => rw [SigMap.act,SigMap.actLift cl]; exact .succ ih

section
variable {d e : Sig} {θ : SigMap} {abs : String → Bool}

variable {R : Resolution}

theorem Links.join (w : Links abs d e θ R) (s : Sub) {a b} (v : Join a b) :
    Join (run s (θ.act a)) (run s (θ.act b)) :=
  (SigMap.join w.closed v).runBoth s

/-- A constructor in the source rules out an abstract family. -/
theorem Links.row (w : Links abs d e θ R) {key f row} {j : Nat} (found : d.find key = some f)
    (tag : f.shape.rows[j]? = some row) :
    ∃ f', e.find (θ.fam key) = some f' ∧ f'.shape.rows[j]? = some (θ.row row) := by
  obtain ⟨f',found',_,_,rows⟩ := w.families _ _ found
  split at rows
  · rw [rows] at tag; simp at tag
  · exact ⟨f',found',by simp [rows,tag]⟩

variable {J : Ctx → Expr → Expr → Prop}
    (typed : ∀ {g t a}, J g t a → TypesWith R e g t a)
    (next : ∀ {s g h} b, ImageAt J (up s) (b::g) (onBinder s b::h) 0 ∧
      ∀ i, ImageAt J s g h i → ImageAt J (up s) (b::g) (onBinder s b::h) (i+1))
include typed next

/-- A pointwise image suffices on the free variables. The variable judgment
`VarAt` establishes weakening before we use `Types` for general substitution. -/
theorem actsOn (w : Links abs d e θ R) (sig : Tidy e)
    {g t a} (j : TypesWith R d g t a) :
    avoids abs t = true → ∀ {s h}, On (ImageAt J s (g.map θ.binder) h) (footprint t) →
      TypesWith R e h (run s (θ.act t)) (run s (θ.act a)) := by
  have cl := w.closed
  induction j using Types.induct
    (motive_2 := fun g seen bs xs _ => (xs.map (avoids abs)).all id = true → ∀ {s h},
      On (ImageAt J s (g.map θ.binder) h) (footprint.all xs) →
      InstsWith R e h ((seen.map θ.act).map (run s)) (tel (raises s seen.length) (bs.map θ.binder)) ((xs.map θ.act).map (run s)))
    (motive_3 := fun g n Ps key ps m cs _ => (∀ z ∈ cs, avoids abs z.2.2 = true) → ps.length = n → (∀ z ∈ θ.cases cs, Neat (θ.fam key) n z.1.1) →
      ∀ {s h},
      (∀ z ∈ cs, On (ImageAt J s (g.map θ.binder) h) (footprint z.2.2)) →
      ArmsWith R e h n (types s (Ps.map θ.act)) (θ.fam key) ((ps.map θ.act).map (run s)) (run s (θ.act m)) (transformCases s (θ.cases cs))) with
  | @var g i b found =>
    intro _ s h need
    rw [SigMap.act,SigMap.actLift cl,runVar]
    simp only [footprint,On.var] at need
    exact typed (need (θ.binder b) (by simp [found]))
  | global h => intro _ s h' _; rw [SigMap.act,cl]; exact w.consts _ _ h _ _
  | univ => intro _ s h need; simp only [SigMap.act,runUniv]; exact .univ
  | pi _ _ l r =>
    intro ok s h need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    simp only [SigMap.act,runUniv,runPi] at l r ⊢
    exact .pi (l ok.1 need.1) (r ok.2 (need.2.shift (next _)))
  | sigma _ _ l r =>
    intro ok s h need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    simp only [SigMap.act,runUniv,runSigma] at l r ⊢
    exact .sigma (l ok.1 need.1) (r ok.2 (need.2.shift (next _)))
  | lam _ _ l r =>
    intro ok s h need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    simp only [SigMap.act,runUniv,runLam,runPi] at l ⊢
    exact .lam (l ok.1 need.1) (r ok.2 (need.2.shift (next _)))
  | app _ view _ l r =>
    intro ok s h need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    have v := w.join s view
    rw [SigMap.act,runPi] at v
    rw [SigMap.act,SigMap.actSub cl,runApp,runSub]
    exact .app (l ok.1 need.1) v (r (by simp [ok.2]) (by simpa [footprint.all,On.union,On.zero] using need.2))
  | pack _ view _ l r =>
    intro ok s h need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    have v := w.join s view
    rw [SigMap.act,runSigma] at v
    simp only [SigMap.act,runUniv,runPack] at l ⊢
    exact .pack (l ok.1.1 need.1.1) v (r (by simp [ok.1.2,ok.2]) (by simp [footprint.all,On.union,need.1.2,need.2]))
  | split _ view _ _ x m b =>
    intro ok s h need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    have v := w.join s view
    rw [SigMap.act,runSigma] at v
    rw [SigMap.act,SigMap.actSub cl,runSplit,runSub]
    have nb := need.2
    rw [show 2 = 1+1 from rfl,Nat.shiftRight_add] at nb
    have body := b ok.2 ((nb.shift (next _)).shift (next _))
    rw [SigMap.actExpose cl,runExpose] at body
    simp only [SigMap.act,runUniv] at m
    exact .split (x ok.1.1 need.1.1) v (m ok.1.2 (need.1.2.shift (next _))) body
  | @fam key f g xs found _ r =>
    intro ok s h need
    rw [avoids] at ok
    simp only [footprint] at need
    obtain ⟨f',found',_,ix,_⟩ := w.families _ _ found
    have z := r ok need
    have eq : (f.shape.indices.map Binder.index).map θ.binder = f'.shape.indices.map Binder.index := by
      rw [ix]; simp [List.map_map,Function.comp_def,SigMap.binder,Binder.index]
    simp only [List.map_nil,List.length_nil,raises,eq,telIndex,sig.indices found'] at z
    simp only [SigMap.act,runFam,runUniv]
    exact .fam found' z
  | @intro key f j row g xs found tag args r =>
    intro ok s h need
    rw [avoids] at ok
    simp only [footprint] at need
    obtain ⟨f',found',tag'⟩ := w.row found tag
    obtain ⟨tele,closed,_⟩ := sig.neat found' (List.mem_of_getElem? tag')
    have z := r ok need
    have eq : (row.fields.map (Field.binding key)).map θ.binder =
        (θ.row row).fields.map (Field.binding (θ.fam key)) := by
      simp [SigMap.row,List.map_map,Function.comp_def,SigMap.fieldBinding]
    have loc := fixedTel tele s
    simp only [raises] at loc
    simp only [List.map_nil,List.length_nil,raises,eq,loc] at z
    have len : (xs.map θ.act).reverse.length = (θ.row row).fields.length := by
      have := instLength args
      simpa [SigMap.row] using this
    have out : (((row.result.map (Yuta.Term.subst xs.reverse)).map θ.act).map (run s)) =
        (θ.row row).result.map (Yuta.Term.subst ((xs.map θ.act).map (run s)).reverse) := by
      have e : (row.result.map (Yuta.Term.subst xs.reverse)).map θ.act =
          (θ.row row).result.map (Yuta.Term.subst (xs.map θ.act).reverse) := by
        simp [SigMap.row,List.map_map,Function.comp_def,SigMap.actSub cl,List.map_reverse]
      rw [e,List.map_map]
      apply List.map_congr_left
      intro a ha
      rw [Function.comp_apply,runSub,len,fixedRun (List.all_eq_true.mp closed a ha),List.map_reverse]
    rw [SigMap.act,SigMap.act,runIntro,runFam,out]
    exact .intro found' tag' z
  | @elim key f g x ty ix m l routes bs found routes' arms _ view len i _ _ hx hm hs =>
    intro ok s h need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    obtain ⟨⟨⟨no,okM⟩,okB⟩,okX⟩ := ok
    obtain ⟨f',found',np,ix',rows⟩ := w.families _ _ found
    rw [ite_eq_right (by simpa using no)] at rows
    have v := w.join s view
    rw [SigMap.act,runFam] at v
    have take : ((ix.map θ.act).map (run s)).take f'.params = ((ix.take f.params).map θ.act).map (run s) := by
      simp [np,List.map_take]
    have ps : ∀ s, types s ((f.shape.indices.take f.params).map θ.act) = f'.shape.indices.take f'.params := by
      intro s
      rw [List.map_take,typesTake,← ix',sig.indices found',np]
    have m' := hm okM need.1.1
    rw [actGiven cl,runGiven,List.map_nil,List.map_nil,List.length_nil,show raises s 0 = s from rfl,ps,SigMap.actSub cl,runSub,onMotive np ix',List.length_map,List.length_reverse,len,← np,sig.motive found',
      List.map_reverse,List.map_reverse,np] at m'
    have z := hs (fun z mem => List.all_eq_true.mp okB _ (List.mem_map_of_mem
      (List.of_mem_zip (List.of_mem_zip mem).2).2)) len (by
      rw [SigMap.casesZip,← rows,← np]; exact neatZip (fun _ => sig.neat found') _ _)
      (fun _ mem => need.1.2.mem (List.of_mem_zip (List.of_mem_zip mem).2).2)
    rw [SigMap.casesZip,← rows,transformZip,ps] at z
    rw [SigMap.act,SigMap.actApps,runElim,runApps]
    simp only [List.map_append,List.map_cons,List.map_nil]
    refine .elim found' (by simpa [rows] using routes') (by simpa [rows] using arms) (hx okX need.2) v
      (by rw [take]; simp [np]; simpa using len) (np ▸ (i.act cl).run s) (l := l) (by rw [take,Decl.motive,np]; exact m') ?_
    rw [take,np]; rw [np] at z; exact z
  | conv _ eq ih => intro ok s h need; exact .conv (ih ok need) (w.join s eq)
  | nil => rename_i s h need; exact .nil
  | cons _ _ head tail =>
    rename_i ok s h need
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at ok
    rw [footprint.all,On.union] at need
    have a := head ok.1 need.1
    rw [SigMap.actSub cl,runSub,List.length_map] at a
    exact .cons a (tail ok.2 need.2)
  | empty => exact .empty
  | branch scope i _ _ head tail =>
    rename_i ok len loc s h need
    obtain ⟨a,b,c⟩ := loc _ (List.mem_cons_self ..)
    obtain ⟨_,sc,eq⟩ := scopeRun a b (by simpa using len) c (onScope cl scope) s _
    have x := head (ok _ (List.mem_cons_self ..)) (need _ (List.mem_cons_self ..))
    rw [actGiven cl,runGiven,SigMap.onExpected cl,eq] at x
    exact .branch sc ((i.act cl).run s) x (tail (fun z m => ok z (List.mem_cons_of_mem _ m)) len (fun x hx => loc x (List.mem_cons_of_mem _ hx))
      (fun z m => need z (List.mem_cons_of_mem _ m)))

/-- With fixed declarations, only the local variable images change. -/
theorem transport (w : Links nothing e e {} R) (sig : Tidy e)
    {s g h t a} (j : TypesWith R e g t a) (need : On (ImageAt J s g h) (footprint t)) :
    TypesWith R e h (run s t) (run s a) := by
  have k := actsOn typed next w sig j (avoidsNone t) (s := s) (h := h)
  simp only [SigMap.actUnit,SigMap.binderUnit,List.map_id,id_eq] at k
  exact k need

end

variable {d : Sig}

theorem mapsRen {s g h} (r : Yuta.Metatheory.Ren s g h) : Maps d s g h :=
  r.images (fun e => .var e)

section
variable {R : Resolution} (w : Links nothing d d {} R) (sig : Tidy d)
include w sig

theorem Links.renameOn {s g h t a} (j : TypesWith R d g t a)
    (r : On (ImageAt VarAt s g h) (footprint t)) :
    TypesWith R d h (run s t) (run s a) :=
  transport (J := VarAt) (VarAt.toJudgment (fun e => .var e))
    (ImageAt.bind VarAt.here VarAt.weaken) w sig j r

theorem Links.weaken {g t a} (j : TypesWith R d g t a) (b : Binder) :
    TypesWith R d (b::g) (lift 1 t) (lift 1 a) := by
  simpa only [runShift] using w.renameOn sig j (On.ofAll (Yuta.Metatheory.Ren.shift g b))

theorem Links.substitutionOn {s g h t a} (j : TypesWith R d g t a)
    (need : On (ImageAt (TypesWith R d) s g h) (footprint t)) :
    TypesWith R d h (run s t) (run s a) :=
  transport (J := TypesWith R d) (fun v => v)
    (ImageAt.bind (fun e => .var e) (w.weaken sig)) w sig j need
end

theorem renameOn (sig : Tidy d) {s g h t a} (j : Types d g t a)
    (r : On (ImageAt VarAt s g h) (footprint t)) :
    Types d h (run s t) (run s a) :=
  (Links.unit sig).renameOn sig j r

theorem weaken (sig : Tidy d) {g t a} (j : Types d g t a) (b : Binder) : Types d (b::g) (lift 1 t) (lift 1 a) :=
  (Links.unit sig).weaken sig j b

theorem mappedNext (sig : Tidy d) {s g h} (a : Binder) :
    ImageAt (Types d) (up s) (a::g) (onBinder s a::h) 0 ∧
    ∀ i, ImageAt (Types d) s g h i → ImageAt (Types d) (up s) (a::g) (onBinder s a::h) (i+1) :=
  ImageAt.bind (fun e => .var e) (weaken sig) a

theorem mapsNext (sig : Tidy d) {s g h} (w : Maps d s g h) (a : Binder) : Maps d (up s) (a::g) (onBinder s a::h) :=
  ContextMap.bind (fun e => .var e) (weaken sig) w a

/-- Only the variable rules reached by the derivation require a typed image. -/
theorem substitutionOn (sig : Tidy d) {s g h t a} (j : Types d g t a)
    (w : On (ImageAt (Types d) s g h) (footprint t)) : Types d h (run s t) (run s a) :=
  (Links.unit sig).substitutionOn sig j w

theorem substitution (sig : Tidy d) {s g h t a} (j : Types d g t a) (w : Maps d s g h) : Types d h (run s t) (run s a) :=
  substitutionOn sig j (On.ofAll w)

/-- Extend any typed substitution by one dependent argument. -/
theorem Maps.snoc {R : Resolution} {s g h x} {b : Binder} (w : ContextMap (TypesWith R d) s g h) (v : TypesWith R d h x (run s b.ty)) :
    ContextMap (TypesWith R d) (Yuta.Metatheory.Sub.put s x) (b::g) h := by
  intro i c e
  cases i with
  | zero => simp at e; subst c; rw [snocLift]; exact v
  | succ i => rw [← lift_add,snocLift]; exact w i c e

/-- Reading a typed substitution at zero recovers the newest argument.
The remaining entries are precisely the original substitution. -/
theorem Maps.push_iff {R : Resolution} {s g h x} {b : Binder} :
    ContextMap (TypesWith R d) (Yuta.Metatheory.Sub.put s x) (b::g) h ↔ ContextMap (TypesWith R d) s g h ∧ TypesWith R d h x (run s b.ty) := by
  refine ⟨fun f => ⟨?_,?_⟩,fun ⟨w,v⟩ => Maps.snoc w v⟩
  · intro i a e
    have t := f (i+1) a e
    rw [← lift_add (i+1) 1,snocLift] at t
    exact t
  · have t := f 0 b rfl
    rw [snocLift] at t
    exact t

theorem Maps.single {R : Resolution} {g x} {b : Binder} (v : TypesWith R d g x b.ty) : ContextMap (TypesWith R d) (plug [x]) (b::g) g := by
  have id : ContextMap (TypesWith R d) (plug []) g g := by
    intro i c e
    rw [runPlug,runEmpty,id_eq]; simpa [plug] using (Derivation.var (resolve := R) (d := d) (conversion := true) e)
  rw [← plugSnoc]
  exact Maps.snoc id (by rw [runPlug,runEmpty,id_eq]; exact v)

/-- Every original variable keeps its position and mode. Types may convert. -/
abbrev Retypes (g h : Ctx) := ∀ (i : Nat) (b : Binder), g[i]? = some b →
  ∃ b' : Binder, h[i]? = some b' ∧ b'.mode = b.mode ∧ Join (lift (i+1) b'.ty) (lift (i+1) b.ty)

theorem Retypes.refl {g} : Retypes g g := fun _ b e => ⟨b,e,rfl,.refl _⟩

theorem Retypes.cons {g h m A B} (w : Retypes g h) (eq : Join A B) :
    Retypes (⟨m,A⟩::g) (⟨m,B⟩::h) := by
  intro i b e
  cases i with
  | zero => cases e; exact ⟨_,rfl,rfl,eq.symm.map (lift 1) (fun p => p.shifted 1)⟩
  | succ i =>
    obtain ⟨c,f,mode,j⟩ := w i b e
    exact ⟨c,f,mode,by simpa only [lift_add] using j.map (lift 1) (fun p => p.shifted 1)⟩

theorem Retypes.images {R : Resolution} {g h} (w : Retypes g h) :
    ContextMap (TypesWith R d) Expr.var g h := by
  intro i b e
  obtain ⟨_,f,_,q⟩ := w i b e
  rw [idRun,id_eq]; exact .conv (.var f) q

theorem Retypes.maps {g h} (w : Retypes g h) : Maps d Expr.var g h := w.images

theorem Links.retype {R : Resolution} (link : Links nothing d d {} R) (sig : Tidy d)
    {g h t a} (w : Retypes g h) (j : TypesWith R d g t a) : TypesWith R d h t a := by
  simpa only [idRun,id_eq] using link.substitutionOn sig j (On.ofAll w.images)

theorem Retypes.typed {g h t a} (w : Retypes g h) (sig : Tidy d) (j : Types d g t a) :
    Types d h t a := (Links.unit sig).retype sig w j

theorem Links.at {e : Sig} {θ : SigMap} {abs} (w : Links abs d e θ) (sig : Tidy e) {s g h t a} (j : Types d g t a)
    (ok : avoids abs t = true) (m : Maps e s (g.map θ.binder) h) : Types e h (run s (θ.act t)) (run s (θ.act a)) :=
  actsOn (J := Types e) (fun v => v) (mappedNext sig) w sig j ok (On.ofAll m)

/-- Only the declarations change. -/
theorem Links.typed {e : Sig} {θ : SigMap} (w : Links nothing d e θ) (sig : Tidy e) {g t a} (j : Types d g t a) :
    Types e (g.map θ.binder) (θ.act t) (θ.act a) := by
  have m : Maps e Expr.var (g.map θ.binder) (g.map θ.binder) := by
    intro i b f; rw [idRun]; exact .var f
  simpa only [idRun,id_eq] using w.at sig j (avoidsNone t) m

#print axioms Links.typed
end Yuta.Typing
