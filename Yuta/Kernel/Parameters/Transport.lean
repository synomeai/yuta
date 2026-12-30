import Yuta.Kernel.UK3.Support
import Yuta.Kernel.Spec.Typing
import Yuta.Kernel.Parameters.Strong
import Yuta.Kernel.UK3.SigAction

/-! Typing survives a map `θ` of the declarations together with a map `s` of
the variables. Weakening, substitution, filling a hole, unfolding and linking
are instances. A type whose constructors are not known may get some, if no term
takes a value of it apart. -/
namespace Param
open UK2 UK3 Expr

theorem instLength {d : Sig} {g seen bs xs} (ok : Insts d g seen bs xs) : xs.length = bs.length := by
  induction bs generalizing seen xs with
  | nil => cases ok; rfl
  | cons b bs ih => cases ok with | cons _ tail => exact congrArg Nat.succ (ih tail)

theorem Declared.tidy {d} (h : Declared d) : Tidy d := by
  have ad := adequate h (T := d.fams) fun _ _ h => h
  exact ⟨fun k c h => (ad.consts k c h).1,fun k f h => by
    obtain ⟨_,_,un,sc,_⟩ := ad.fams k f h; exact ⟨un,sc⟩⟩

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

def MappedAt (d : Sig) (s : Sub) (g h : Ctx) (i : Nat) := ∀ b, g[i]? = some b → Types d h (s i) (run s (lift (i+1) b.ty))

def Maps (d : Sig) (s : Sub) (g h : Ctx) := ∀ i b, g[i]? = some b → Types d h (s i) (run s (lift (i+1) b.ty))

/-- The declarations' half of an action from `d` to `e`. -/
structure Sends (d e : Sig) (θ : SigMap) : Prop where
  closed : θ.Closed
  consts : ∀ k c, d.hole? k = some c → ∀ (s : Sub) h, Types e h (θ.glob k) (run s (θ.act c.binding.ty))
  families : ∀ key f, d.find key = some f → ∃ f', e.find (θ.fam key) = some f' ∧ f'.params = f.params ∧
    f'.shape.indices = f.shape.indices.map θ.act ∧ f'.shape.rows = f.shape.rows.map θ.row

/-- As `Sends`, where the families in `abs` have no constructors yet. -/
structure Links (abs : String → Bool) (d e : Sig) (θ : SigMap) : Prop where
  closed : θ.Closed
  consts : ∀ k c, d.hole? k = some c → ∀ (s : Sub) h, Types e h (θ.glob k) (run s (θ.act c.binding.ty))
  families : ∀ key f, d.find key = some f → ∃ f', e.find (θ.fam key) = some f' ∧ f'.params = f.params ∧
    f'.shape.indices = f.shape.indices.map θ.act ∧
    (if abs key then f.shape.rows = [] else f'.shape.rows = f.shape.rows.map θ.row)

/-- Every constructor is known. -/
def nothing (_ : String) : Bool := false

theorem avoidsNone (t : Expr) : avoids nothing t = true := by
  induction t using Expr.rec (motive_2 := fun xs => (xs.map (avoids nothing)).all id = true) with
  | _ => simp_all [avoids,nothing]

theorem Sends.links {d e θ} (w : Sends d e θ) : Links nothing d e θ := ⟨w.closed,w.consts,w.families⟩

theorem Sends.unit {d} (t : Tidy d) : Sends d d {} := by
  refine ⟨fun _ _ => runGlobal _ _,?_,fun key f h => ⟨f,h,rfl,by simp [SigMap.actUnit],by simp [SigMap.rowUnit]⟩⟩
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
  have fold : ∀ (xs : List Expr) (t : Expr), θ.act (xs.foldr (Expr.pi .many .index) t) =
      (xs.map θ.act).foldr (Expr.pi .many .index) (θ.act t) := by
    intro xs
    induction xs <;> intros <;> simp [SigMap.act, *]
  unfold motiveTy
  simp only [fold,same,p]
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

theorem actsOn (w : Links abs d e θ) (sig : Tidy e) (P : Sub → Ctx → Ctx → Prop)
    (Q : Sub → Ctx → Ctx → Nat → Prop)
    (var : ∀ {s g h}, P s g h → ∀ i, Q s g h i → MappedAt e s g h i)
    (next : ∀ {s g h}, P s g h → ∀ b, Q (up s) (b::g) (onBinder s b::h) 0 ∧
      ∀ i, Q s g h i → Q (up s) (b::g) (onBinder s b::h) (i+1))
    (extend : ∀ {s g h}, P s g h → ∀ b, P (up s) (b::g) (onBinder s b::h))
    {g t a} (j : Types d g t a) :
    avoids abs t = true → ∀ {s h}, P s (g.map θ.binder) h →
      On (Q s (g.map θ.binder) h) (footprint t) → Types e h (run s (θ.act t)) (run s (θ.act a)) := by
  have cl := w.closed
  have joined : ∀ {a b} (s : Sub), Join a b → Join (run s (θ.act a)) (run s (θ.act b)) :=
    fun s v => (SigMap.join cl v).runBoth s
  induction j using Types.rec
    (motive_2 := fun g seen bs xs _ => (xs.map (avoids abs)).all id = true → ∀ {s h}, P s (g.map θ.binder) h →
      On (Q s (g.map θ.binder) h) (footprint.all xs) →
      Insts e h ((seen.map θ.act).map (run s)) (tel (raises s seen.length) (bs.map θ.binder)) ((xs.map θ.act).map (run s)))
    (motive_3 := fun g n Ps key ps m cs _ => (∀ z ∈ cs, avoids abs z.2.2 = true) → ps.length = n → (∀ z ∈ θ.cases cs, Neat (θ.fam key) n z.1.1) →
      ∀ {s h}, P s (g.map θ.binder) h →
      (∀ z ∈ cs, On (Q s (g.map θ.binder) h) (footprint z.2.2)) →
      Arms e h n (types s (Ps.map θ.act)) (θ.fam key) ((ps.map θ.act).map (run s)) (run s (θ.act m)) (transformCases s (θ.cases cs))) with
  | @var g i b found =>
    intro _ s h p need
    rw [SigMap.act,SigMap.actLift cl,runVar]
    exact var p i (On.var.mp (by simpa only [footprint] using need)) (θ.binder b) (by simp [found])
  | global h => intro _ s h' p _; rw [SigMap.act,cl]; exact w.consts _ _ h _ _
  | univ => intro _ s h p need; simp only [SigMap.act,runUniv]; exact .univ
  | pi _ _ l r =>
    intro ok s h p need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    simp only [SigMap.act,runUniv,runPi] at l r ⊢
    exact .pi (l ok.1 p need.1) (r ok.2 (extend p _) (need.2.shift (next p _)))
  | sigma _ _ l r =>
    intro ok s h p need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    simp only [SigMap.act,runUniv,runSigma] at l r ⊢
    exact .sigma (l ok.1 p need.1) (r ok.2 (extend p _) (need.2.shift (next p _)))
  | lam _ _ l r =>
    intro ok s h p need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    simp only [SigMap.act,runUniv,runLam,runPi] at l ⊢
    exact .lam (l ok.1 p need.1) (r ok.2 (extend p _) (need.2.shift (next p _)))
  | app _ view _ l r =>
    intro ok s h p need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    have v := joined s view
    rw [SigMap.act,runPi] at v
    rw [SigMap.act,SigMap.actSub cl,runApp,runSub]
    exact .app (l ok.1 p need.1) v (r (by simp [ok.2]) p (by simpa [footprint.all,On.union,On.zero] using need.2))
  | pack _ view _ l r =>
    intro ok s h p need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    have v := joined s view
    rw [SigMap.act,runSigma] at v
    simp only [SigMap.act,runUniv,runPack] at l ⊢
    exact .pack (l ok.1.1 p need.1.1) v (r (by simp [ok.1.2,ok.2]) p (by simp [footprint.all,On.union,need.1.2,need.2]))
  | split _ view _ _ x m b =>
    intro ok s h p need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    have v := joined s view
    rw [SigMap.act,runSigma] at v
    rw [SigMap.act,SigMap.actSub cl,runSplit,runSub]
    have nb := need.2
    rw [show 2 = 1+1 from rfl,Nat.shiftRight_add] at nb
    have body := b ok.2 (extend (extend p _) _) ((nb.shift (next p _)).shift (next (extend p _) _))
    rw [SigMap.actExpose cl,runExpose] at body
    simp only [SigMap.act,runUniv] at m
    exact .split (x ok.1.1 p need.1.1) v (m ok.1.2 (extend p _) (need.1.2.shift (next p _))) body
  | @fam key f g xs found _ r =>
    intro ok s h p need
    rw [avoids] at ok
    simp only [footprint] at need
    obtain ⟨f',found',_,ix,_⟩ := w.families _ _ found
    have z := r ok p need
    have eq : (f.shape.indices.map Binder.index).map θ.binder = f'.shape.indices.map Binder.index := by
      rw [ix]; simp [List.map_map,Function.comp_def,SigMap.binder,Binder.index]
    simp only [List.map_nil,List.length_nil,raises,eq,telIndex,sig.indices found'] at z
    simp only [SigMap.act,runFam,runUniv]
    exact .fam found' z
  | @intro key f j row g xs found tag args r =>
    intro ok s h p need
    rw [avoids] at ok
    simp only [footprint] at need
    obtain ⟨f',found',_,_,rows⟩ := w.families _ _ found
    have rows : f'.shape.rows = f.shape.rows.map θ.row := by
      split at rows
      · rw [rows] at tag; simp at tag
      · exact rows
    have tag' : f'.shape.rows[j]? = some (θ.row row) := by simp [rows,tag]
    obtain ⟨tele,closed,_⟩ := sig.neat found' (List.mem_of_getElem? tag')
    have z := r ok p need
    have eq : (row.fields.map (Field.binding key)).map θ.binder =
        (θ.row row).fields.map (Field.binding (θ.fam key)) := by
      simp [SigMap.row,List.map_map,Function.comp_def,SigMap.fieldBinding]
    have loc := fixedTel tele s
    simp only [raises] at loc
    simp only [List.map_nil,List.length_nil,raises,eq,loc] at z
    have len : (xs.map θ.act).reverse.length = (θ.row row).fields.length := by
      have := instLength args
      simpa [SigMap.row] using this
    have out : (((row.result.map (UK2.subst xs.reverse)).map θ.act).map (run s)) =
        (θ.row row).result.map (UK2.subst ((xs.map θ.act).map (run s)).reverse) := by
      have e : (row.result.map (UK2.subst xs.reverse)).map θ.act =
          (θ.row row).result.map (UK2.subst (xs.map θ.act).reverse) := by
        simp [SigMap.row,List.map_map,Function.comp_def,SigMap.actSub cl,List.map_reverse]
      rw [e,List.map_map]
      apply List.map_congr_left
      intro a ha
      rw [Function.comp_apply,runSub,len,fixedRun (List.all_eq_true.mp closed a ha),List.map_reverse]
    rw [SigMap.act,SigMap.act,runIntro,runFam,out]
    exact .intro found' tag' z
  | @elim key f g x ty ix m l routes bs found routes' arms _ view len i _ _ hx hm hs =>
    intro ok s h p need
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [footprint,On.union] at need
    obtain ⟨⟨⟨no,okM⟩,okB⟩,okX⟩ := ok
    obtain ⟨f',found',np,ix',rows⟩ := w.families _ _ found
    rw [ite_eq_right (by simpa using no)] at rows
    have v := joined s view
    rw [SigMap.act,runFam] at v
    have take : ((ix.map θ.act).map (run s)).take f'.params = ((ix.take f.params).map θ.act).map (run s) := by
      simp [np,List.map_take]
    have ps : ∀ s, types s ((f.shape.indices.take f.params).map θ.act) = f'.shape.indices.take f'.params := by
      intro s
      rw [List.map_take,typesTake,← ix',sig.indices found',np]
    have m' := hm okM p need.1.1
    rw [actGiven cl,runGiven,List.map_nil,List.map_nil,List.length_nil,show raises s 0 = s from rfl,ps,SigMap.actSub cl,runSub,onMotive np ix',List.length_map,List.length_reverse,len,← np,sig.motive found',
      List.map_reverse,List.map_reverse,np] at m'
    have z := hs (fun z mem => List.all_eq_true.mp okB _ (List.mem_map_of_mem
      (List.of_mem_zip (List.of_mem_zip mem).2).2)) len (by
      rw [SigMap.casesZip,← rows,← np]; exact neatZip (fun _ => sig.neat found') _ _) p
      (fun _ mem => need.1.2.mem (List.of_mem_zip (List.of_mem_zip mem).2).2)
    rw [SigMap.casesZip,← rows,transformZip,ps] at z
    rw [SigMap.act,SigMap.actApps,runElim,runApps]
    simp only [List.map_append,List.map_cons,List.map_nil]
    refine .elim found' (by simpa [rows] using routes') (by simpa [rows] using arms) (hx okX p need.2) v
      (by rw [take]; simp [np]; simpa using len) (np ▸ (i.act cl).run s) (l := l) (by rw [take,np]; exact m') ?_
    rw [take,np]; rw [np] at z; exact z
  | conv _ eq ih => intro ok s h p need; exact .conv (ih ok p need) (joined s eq)
  | nil => rename_i s h p need; exact .nil
  | cons _ _ head tail =>
    rename_i ok s h p need
    simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at ok
    rw [footprint.all,On.union] at need
    have a := head ok.1 p need.1
    rw [SigMap.actSub cl,runSub,List.length_map] at a
    exact .cons a (tail ok.2 p need.2)
  | empty => exact .empty
  | branch scope i _ _ head tail =>
    rename_i ok len loc s h p need
    obtain ⟨a,b,c⟩ := loc _ (List.mem_cons_self ..)
    obtain ⟨_,sc,eq⟩ := scopeRun a b (by simpa using len) c (onScope cl scope) s _
    have x := head (ok _ (List.mem_cons_self ..)) p (need _ (List.mem_cons_self ..))
    rw [actGiven cl,runGiven,SigMap.onExpected cl,eq] at x
    exact .branch sc ((i.act cl).run s) x (tail (fun z m => ok z (List.mem_cons_of_mem _ m)) len (fun x hx => loc x (List.mem_cons_of_mem _ hx)) p
      (fun z m => need z (List.mem_cons_of_mem _ m)))

theorem acts (w : Links abs d e θ) (sig : Tidy e) (P : Sub → Ctx → Ctx → Prop)
    (var : ∀ {s g h}, P s g h → Maps e s g h)
    (extend : ∀ {s g h}, P s g h → ∀ b, P (up s) (b::g) (onBinder s b::h))
    {g t a} (j : Types d g t a) :
    avoids abs t = true → ∀ {s h}, P s (g.map θ.binder) h → Types e h (run s (θ.act t)) (run s (θ.act a)) := by
  intro ok s h p
  exact actsOn w sig P (fun _ _ _ _ => True) (fun r i _ => var r i)
    (fun _ _ => ⟨trivial,fun _ _ => trivial⟩) extend j ok p (fun _ _ => trivial)
end

variable {d : Sig}

theorem transport (sig : Tidy d) (P : Sub → Ctx → Ctx → Prop) (var : ∀ {s g h}, P s g h → Maps d s g h)
    (extend : ∀ {s g h}, P s g h → ∀ b, P (up s) (b::g) (onBinder s b::h))
    {g t a} (j : Types d g t a) {s h} (p : P s g h) : Types d h (run s t) (run s a) := by
  have k := acts (Sends.unit sig).links sig P var extend j (avoidsNone t) (s := s) (h := h)
  simp only [SigMap.actUnit,SigMap.binderUnit,List.map_id,id_eq] at k
  exact k p

theorem weaken (sig : Tidy d) {g t a} (j : Types d g t a) (b : Binder) : Types d (b::g) (lift 1 t) (lift 1 a) := by
  rw [← runShift]
  refine transport sig UK3.Ren (fun r i c e => ?_) (fun w => renNext w) j ?_
  · obtain ⟨k,v,found,eq,ty⟩ := r i c e
    rw [eq,ty]
    exact .var found
  · intro i c e
    exact ⟨i+1,c,by simpa using e,rfl,by rw [runShift,lift_add]⟩

theorem mappedNext (sig : Tidy d) {s g h} (a : Binder) :
    MappedAt d (up s) (a::g) (onBinder s a::h) 0 ∧
    ∀ i, MappedAt d s g h i → MappedAt d (up s) (a::g) (onBinder s a::h) (i+1) := by
  constructor
  · intro b e
    simp at e
    subst b
    rw [up,show run (up s) (lift 1 a.ty) = lift 1 (run s a.ty) from runLift s 1 _]
    exact .var (b := onBinder s a) rfl
  · intro i w b e
    rw [up,wkType]
    exact weaken sig (w b (by simpa using e)) _

theorem mapsNext (sig : Tidy d) {s g h} (w : Maps d s g h) (a : Binder) : Maps d (up s) (a::g) (onBinder s a::h) := by
  intro i
  cases i with
  | zero => exact (mappedNext sig a).1
  | succ i => exact (mappedNext sig a).2 i (w i)

/-- Only the variable rules reached by the derivation require a typed image. -/
theorem substitutionOn (sig : Tidy d) {s g h t a} (j : Types d g t a)
    (w : On (MappedAt d s g h) (footprint t)) : Types d h (run s t) (run s a) := by
  have k := actsOn (Sends.unit sig).links sig (fun _ _ _ => True) (MappedAt d)
    (fun _ _ v => v) (fun _ => mappedNext sig) (fun _ _ => trivial) j (avoidsNone t) (s := s) (h := h)
  simp only [SigMap.actUnit,SigMap.binderUnit,List.map_id,id_eq] at k
  exact k trivial w

theorem substitution (sig : Tidy d) {s g h t a} (j : Types d g t a) (w : Maps d s g h) : Types d h (run s t) (run s a) :=
  transport sig (Maps d) (fun r => r) (mapsNext sig) j w

theorem Sends.at {e : Sig} {θ : SigMap} (w : Sends d e θ) (sig : Tidy e) {s g h t a} (j : Types d g t a)
    (m : Maps e s (g.map θ.binder) h) : Types e h (run s (θ.act t)) (run s (θ.act a)) :=
  acts w.links sig (Maps e) (fun r => r) (mapsNext sig) j (avoidsNone t) m

theorem Links.at {e : Sig} {θ : SigMap} {abs} (w : Links abs d e θ) (sig : Tidy e) {s g h t a} (j : Types d g t a)
    (ok : avoids abs t = true) (m : Maps e s (g.map θ.binder) h) : Types e h (run s (θ.act t)) (run s (θ.act a)) :=
  acts w sig (Maps e) (fun r => r) (mapsNext sig) j ok m

/-- Only the declarations change. -/
theorem Sends.typed {e : Sig} {θ : SigMap} (w : Sends d e θ) (sig : Tidy e) {g t a} (j : Types d g t a) :
    Types e (g.map θ.binder) (θ.act t) (θ.act a) := by
  have m : Maps e Expr.var (g.map θ.binder) (g.map θ.binder) := by
    intro i b f; rw [idRun]; exact .var f
  simpa only [idRun,id_eq] using w.at sig j m

#print axioms Sends.typed
end Param
