import research.Declarations.Usage

/-! A closed column unfolds to an environment that the present theorems speak
of. So every term over it terminates, and no family without constructors has
an element. -/
namespace Decl
open UK2 UK3 Expr
open YutaUsage (Mode)

def IndexTypes (d : Env) (θ : SigMap) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => Types d θ g a (.univ 0) ∧ IndexTypes d θ (.index a::g) as

def RowTypes (d : Env) (θ : SigMap) (key : String) (f : Family) (result : List Expr) : Ctx → List Field → Prop
  | g,[] => Insts d θ g [] (f.indices.map Binder.index) result
  | g,.stored b::fs => Types d θ g b.ty (.univ 0) ∧ RowTypes d θ key f result (b::g) fs
  | g,.child m ix::fs => Insts d θ g [] (f.indices.map Binder.index) ix ∧
      RowTypes d θ key f result (⟨m,.fam key ix⟩::g) fs

/-- One entry of the column. -/
inductive Item where
  | data (key : String) (share : Bool) (f : Family)
  /-- `share` claims that the values of this type may be copied. -/
  | const (a : Entry) (share : Bool := false)

/-- The tables that a column, newest first, stands for. -/
def env : List Item → Env
  | [] => {}
  | .data key share f::s => ⟨(key,share,f)::(env s).families,(env s).globals,
      if share then key::(env s).data else (env s).data⟩
  | .const a share::s => ⟨(env s).families,a::(env s).globals,
      if share then a.name::(env s).data else (env s).data⟩

/-- Each declaration is checked in some view of the older ones. -/
inductive Column : List Item → Prop where
  | empty : Column []
  | data {s θ key share f} : Column s → View (env s).globals θ → (env s).families.lookup key = none →
      familyScoped key f = true → IndexTypes (env s) θ [] f.indices →
      (∀ row ∈ f.rows, RowTypes (env s) θ key f row.result [] row.fields) →
      Column (.data key share f::s)
  | const {s θ a share l} : Column s → View (env s).globals θ → Delta.Fresh (env s).globals a.name →
      Types (env s) θ [] a.binding.ty (.univ l) →
      (∀ t, body a = some t → Types (env s) θ [] t a.binding.ty) →
      (∀ t, body a = some t → a.binding.mode.consumes = true →
        ∃ u, Costs (env s) θ [] t u ∧ Usage.Upper (resources (env s) []) u) →
      Column (.const a share::s)

/-! Order -/

def FieldWithin (es : List Entry) : Field → Prop
  | .stored b => Within es b.ty
  | .child _ ix => ∀ x ∈ ix, Within es x

structure FamilyWithin (es : List Entry) (f : Family) : Prop where
  indices : ∀ x ∈ f.indices, Within es x
  fields : ∀ r ∈ f.rows, ∀ x ∈ r.fields, FieldWithin es x
  results : ∀ r ∈ f.rows, ∀ x ∈ r.result, Within es x

theorem Insts.within {d θ g seen bs xs} (j : Insts d θ g seen bs xs) : ∀ x ∈ xs, Within d.globals x := by
  induction bs generalizing seen xs with
  | nil => cases j; simp
  | cons b bs ih => cases j with | cons a r => exact List.forall_mem_cons.mpr ⟨a.within,ih r⟩

theorem IndexTypes.within {d θ} : ∀ {as g}, IndexTypes d θ g as → ∀ x ∈ as, Within d.globals x
  | [],_,_ => by simp
  | _::_,_,h => List.forall_mem_cons.mpr ⟨h.1.within,IndexTypes.within h.2⟩

theorem RowTypes.within {d θ key f res} : ∀ {fs g}, RowTypes d θ key f res g fs →
    (∀ x ∈ fs, FieldWithin d.globals x) ∧ ∀ x ∈ res, Within d.globals x
  | [],_,h => ⟨by simp,Insts.within h⟩
  | .stored _::_,_,h => ⟨List.forall_mem_cons.mpr ⟨h.1.within,(RowTypes.within h.2).1⟩,(RowTypes.within h.2).2⟩
  | .child _ _::_,_,h => ⟨List.forall_mem_cons.mpr ⟨Insts.within h.1,(RowTypes.within h.2).1⟩,(RowTypes.within h.2).2⟩

theorem Ordered.types {es} (o : Ordered es) : ∀ x ∈ es, Within es x.binding.ty := by
  induction o with
  | nil => simp
  | cons _ _ t _ ih => exact List.forall_mem_cons.mpr ⟨t.mono,fun x m => (ih x m).mono⟩

theorem FamilyWithin.mono {es a f} (h : FamilyWithin es f) : FamilyWithin (a::es) f := by
  refine ⟨fun x m => (h.indices x m).mono,fun r m x n => ?_,fun r m x n => (h.results r m x n).mono⟩
  have := h.fields r m x n
  cases x with
  | stored => exact Within.mono this
  | child => exact fun y k => (this y k).mono

theorem Column.ordered {s} (h : Column s) :
    Ordered (env s).globals ∧ ∀ z ∈ (env s).families, FamilyWithin (env s).globals z.2.2 := by
  induction h with
  | empty => exact ⟨.nil,by simp [env]⟩
  | data _ _ _ _ ix rows ih =>
    exact ⟨ih.1,List.forall_mem_cons.mpr ⟨⟨ix.within,fun r m => (rows r m).within.1,fun r m => (rows r m).within.2⟩,ih.2⟩⟩
  | const _ _ fresh ty b _ ih =>
    exact ⟨.cons ih.1 fresh ty.within fun t e => (b t e).within,fun z m => (ih.2 z m).mono⟩

/-! Bodies are closed terms -/

theorem Types.bound {d θ g t a} (j : Types d θ g t a) (s : Sub) : run (raises s g.length) t = t := by
  induction j using Types.rec
    (motive_2 := fun g _ _ xs _ => xs.map (run (raises s g.length)) = xs)
    (motive_3 := fun g _ _ cs _ => (cs.map (fun x => x.2.2)).map (run (raises s g.length)) =
      cs.map (fun x => x.2.2)) with
  | var e =>
    rw [runUnder]
    simp [mapVars,List.getElem?_eq_some_iff.mp e |>.choose]
  | elim f routes arms _ _ _ _ l r w =>
    rw [armsOf (by simpa using arms.symm) (routes.trans arms.symm)] at w
    rw [runElim,l,r,w]
  | _ => simp_all only [List.length_cons,raises,runUniv,runGlobal,runPi,runLam,runSigma,
       runApp,runPack,runSplit,runFam,runIntro,List.map_cons,List.map_nil,List.cons.injEq]

theorem SigMap.keepsClosed {ρ : SigMap} (cl : ρ.Closed) {t} (h : ∀ s, run s t = t) (s : Sub) :
    run s (ρ.act t) = ρ.act t := by
  let z : Sub := fun _ => .univ 0
  have e : run z (ρ.act t) = ρ.act t := by
    have := SigMap.actRun cl z t
    rw [h z] at this
    have q : ρ.act ∘ z = z := funext fun _ => by simp [z,SigMap.act]
    rw [q] at this; exact this.symm
  rw [← e,runRun]
  have id : run s ∘ z = z := funext fun _ => runUniv _ _
  rw [id]

theorem Column.closes {s} (h : Column s) : (full (env s).globals).Closed := by
  induction h with
  | empty => exact fun k s => runGlobal _ _
  | data _ _ _ _ _ _ ih => exact ih
  | const _ _ _ _ b _ ih =>
    intro k s
    simp only [env]
    rw [full]
    split
    · rename_i t e
      simp only
      split
      · exact SigMap.keepsClosed ih (fun s => (b t e).bound s) s
      · exact ih k s
    · exact ih k s

theorem Column.view {s} (h : Column s) : View (env s).globals (full (env s).globals) := fullView h.ordered.1 h.closes

/-- What one view accepts, the view of everything accepts. -/
theorem Column.reveal {s θ g t a} (h : Column s) (v : View (env s).globals θ) (j : Types (env s) θ g t a) :
    Types (env s) (full (env s).globals) g t a :=
  j.grow ⟨fun _ _ h => h,fun a m => ⟨a,m,rfl,rfl⟩⟩ h.closes
    (v.refine h.ordered.1 (fullFam _) (fullCovers h.ordered.1 _))

/-! The environment without constants -/

def flatFamily (ρ : SigMap) (f : Family) : Family := ⟨f.indices.map ρ.act,f.rows.map ρ.row⟩

def flat (d : Env) : Env :=
  {families := d.families.map fun z => (z.1,z.2.1,flatFamily (full d.globals) z.2.2)}

theorem flatFind (fs : List (String × Bool × Family)) (ρ : SigMap) (k) :
    (fs.map fun z => (z.1,z.2.1,flatFamily ρ z.2.2)).lookup k =
      (fs.lookup k).map fun x => (x.1,flatFamily ρ x.2) := by
  induction fs with
  | nil => rfl
  | cons z fs ih =>
    obtain ⟨a,b,f⟩ := z
    simp only [List.map_cons,List.lookup_cons]
    split <;> simp [ih]

theorem flatFound {d k f} (h : family d k = .ok f) : family (flat d) k = .ok (flatFamily (full d.globals) f) := by
  unfold family at *
  rw [flat,flatFind]
  split at h
  · rename_i e; cases h; simp [e]; rfl
  · contradiction

/-- An older family does not see a new constant. -/
theorem flatKept {a es f} (fresh : Delta.Fresh es a.name) (w : FamilyWithin es f) :
    flatFamily (full (a::es)) f = flatFamily (full es) f := by
  have fam : (full (a::es)).fam = (full es).fam := by rw [fullFam,fullFam]
  unfold flatFamily
  congr 1
  · exact List.map_congr_left fun x m => fullKeeps fresh (w.indices x m)
  · refine List.map_congr_left fun r m => ?_
    unfold SigMap.row
    congr 1
    · refine List.map_congr_left fun x n => ?_
      have := w.fields r m x n
      cases x with
      | stored b => simp only [SigMap.field,SigMap.binder]; rw [fullKeeps fresh this]
      | child m ix => simp only [SigMap.field]; congr 1; exact List.map_congr_left fun y k => fullKeeps fresh (this y k)
    · exact List.map_congr_left fun x n => fullKeeps fresh (w.results r m x n)

/-! Scopes survive -/

theorem fixedAct {ρ : SigMap} (cl : ρ.Closed) {n t} (h : fixedAt n t = true) : fixedAt n (ρ.act t) = true := by
  let s : Sub := fun i => if i < n then .var i else .univ 0
  have e : restrictVars n = atDepth s := by
    funext d i
    unfold restrictVars atDepth
    simp only [s]
    split <;> simp [lift,mapVars]
  unfold fixedAt at h ⊢
  rw [e] at h ⊢
  replace h : run s t = t := eq_of_beq (a := mapVars (atDepth s) 0 t) h
  have q : ρ.act ∘ s = s := funext fun i => by simp only [Function.comp_apply,s]; split <;> simp [SigMap.act]
  have := SigMap.actRun cl s t
  rw [h,q] at this
  exact beq_iff_eq.mpr this.symm

theorem telAct {ρ : SigMap} (cl : ρ.Closed) : ∀ {bs n}, scopedTel n bs = true → scopedTel n (bs.map ρ.binder) = true
  | [],_,_ => rfl
  | b::bs,n,h => by
    simp only [scopedTel,Bool.and_eq_true,List.map_cons] at h ⊢
    exact ⟨fixedAct cl h.1,telAct cl h.2⟩

theorem scopedFlat {ρ : SigMap} (cl : ρ.Closed) (fam : ρ.fam = id) {key f} (h : familyScoped key f = true) :
    familyScoped key (flatFamily ρ f) = true := by
  simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at h ⊢
  obtain ⟨⟨a,b⟩,c⟩ := h
  refine ⟨⟨?_,?_⟩,?_⟩
  · have := fixedAct cl a
    rw [SigMap.onMotive (f' := flatFamily ρ f) rfl,fam] at this
    exact this
  · have := telAct cl b
    simpa [flatFamily,List.map_map,Function.comp_def,SigMap.binder,Binder.index] using this
  · intro r' m'
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp m'
    obtain ⟨x,y⟩ := c r m
    refine ⟨?_,?_⟩
    · unfold rowClosed at *
      rw [List.all_eq_true] at *
      intro t' n'
      obtain ⟨t,n,rfl⟩ := List.mem_map.mp n'
      have := fixedAct cl (n := r.fields.length) (x t n)
      simpa [SigMap.row,fixedAt] using this
    · have := telAct cl y
      simpa [SigMap.row,List.map_map,Function.comp_def,← SigMap.fieldBinding,fam] using this

/-! The main theorem -/

def Complete (d : Env) : Prop := ∀ a ∈ d.globals, ∃ t, body a = some t

structure Flat (d : Env) : Prop where
  registered : Registered (flat d).families
  scopes : (flat d).scoped = true
  morphism : Morphism d (flat d) (fun _ => false) (full d.globals)

theorem Flat.signature {d} (h : Flat d) : Signature (flat d) := UK3.signature h.scopes

section
variable {d e : Env} {θ ρ : SigMap}

theorem Insts.flat (w : Morphism d e (fun _ => false) ρ) (sig : Signature e)
    (r : ∀ t, ρ.act (θ.act t) = ρ.act t) {g seen bs xs} (j : Insts d θ g seen bs xs) :
    Inst e (g.map ρ.binder) (seen.map ρ.act) (bs.map ρ.binder) (xs.map ρ.act) := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons b bs ih =>
    cases j with
    | cons a t =>
      have a := a.flat w sig r
      rw [SigMap.actSub w.closed] at a
      exact .cons a (ih t)

theorem IndexTypes.flat (w : Morphism d e (fun _ => false) ρ) (sig : Signature e)
    (r : ∀ t, ρ.act (θ.act t) = ρ.act t) : ∀ {as g}, IndexTypes d θ g as →
    IndexTyped e (g.map ρ.binder) (as.map ρ.act)
  | [],_,_ => trivial
  | _::_,_,h => ⟨by simpa [SigMap.act] using h.1.flat w sig r,IndexTypes.flat w sig r h.2⟩

theorem RowTypes.flat (w : Morphism d e (fun _ => false) ρ) (sig : Signature e) (fam : ρ.fam = id)
    (r : ∀ t, ρ.act (θ.act t) = ρ.act t) {key f res} : ∀ {fs g}, RowTypes d θ key f res g fs →
    RowTyped e key (flatFamily ρ f) (res.map ρ.act) (g.map ρ.binder) (fs.map ρ.field)
  | [],_,h => by
    have := Insts.flat w sig r h
    simpa [RowTyped,flatFamily,List.map_map,Function.comp_def,SigMap.binder,Binder.index] using this
  | .stored b::fs,g,h => ⟨by simpa [SigMap.act,SigMap.binder] using h.1.flat w sig r,RowTypes.flat w sig fam r h.2⟩
  | .child m ix::fs,g,h => by
    refine ⟨?_,?_⟩
    · have := Insts.flat w sig r h.1
      simpa [flatFamily,List.map_map,Function.comp_def,SigMap.binder,Binder.index] using this
    · have := RowTypes.flat w sig fam r h.2
      simpa [SigMap.binder,SigMap.act,fam] using this
end

theorem includes {d : Env} {key b} {f : Family} (fresh : d.families.lookup key = none) :
    M1.Total.Includes d {d with families := (key,b,f)::d.families} := by
  refine ⟨fun k g h => ?_,fun _ m => m⟩
  unfold family at *
  have ne : (k == key) = false := by
    cases e : k == key with
    | false => rfl
    | true => rw [eq_of_beq e,fresh] at h; contradiction
  simpa [List.lookup_cons,ne] using h

/-- A closed column is, unfolded, an environment of the present kernel. -/
theorem Column.flat {s} (h : Column s) (c : Complete (env s)) : Flat (env s) := by
  induction h with
  | empty =>
    refine ⟨trivial,rfl,⟨fun k s => runGlobal _ _,by simp [env],?_⟩⟩
    intro k f h; simp [family,env] at h
  | @data s θ key share f h v fresh sc ix rows ih =>
    simp only [env] at c ⊢
    generalize (if share = true then key::(env s).data else (env s).data) = ds at c ⊢
    have old := ih c
    have r := v.refine h.ordered.1 (fullFam _) (fullCovers h.ordered.1 θ)
    have sig := old.signature
    have fam := fullFam (env s).globals
    have free : (Decl.flat (env s)).families.lookup key = none := by rw [Decl.flat,flatFind,fresh]; rfl
    have inc : M1.Total.Includes (Decl.flat (env s)) (Decl.flat ⟨(key,share,f)::(env s).families,(env s).globals,ds⟩) := includes free
    refine ⟨⟨old.registered,free,Decl.flat (env s),rfl,rfl,ix.flat old.morphism sig r,?_⟩,?_,?_⟩
    · intro row' m'
      obtain ⟨row,m,rfl⟩ := List.mem_map.mp m'
      exact (rows row m).flat old.morphism sig fam r
    · have := old.scopes
      simp only [Env.scoped,Decl.flat,List.all_nil,Bool.true_and,List.map_cons,List.all_cons,Bool.and_eq_true] at this ⊢
      exact ⟨scopedFlat h.closes fam sc,this⟩
    · refine ⟨h.closes,fun a m => inc.judge (old.morphism.globals a m),fun k g found => ?_⟩
      refine ⟨flatFamily (full (env s).globals) g,?_,by simp [flatFamily],by simp [flatFamily]⟩
      rw [fam]
      exact flatFound (d := ⟨(key,share,f)::(env s).families,(env s).globals,ds⟩) found
  | @const s θ a share l h v fresh ty b paid ih =>
    simp only [env] at c ⊢
    generalize (if share = true then a.name::(env s).data else (env s).data) = ds at c ⊢
    have old := ih fun x m => c x (List.mem_cons_of_mem _ m)
    have r := v.refine h.ordered.1 (fullFam _) (fullCovers h.ordered.1 θ)
    have sig := old.signature
    obtain ⟨t,e⟩ := c a (List.mem_cons_self ..)
    have next := (Column.const (share := share) h v fresh ty b paid)
    have same : Decl.flat ⟨(env s).families,a::(env s).globals,ds⟩ = Decl.flat (env s) := by
      unfold Decl.flat
      congr 1
      exact List.map_congr_left fun z m => by simp only; rw [flatKept fresh (h.ordered.2 z m)]
    refine ⟨same ▸ old.registered,same ▸ old.scopes,?_⟩
    rw [same]
    refine ⟨next.closes,?_,?_⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl | m
      · rw [fullKeeps fresh ty.within,full,e]
        simpa using (b t e).flat old.morphism sig r
      · have ne := fresh x m
        obtain ⟨es,w⟩ := h.ordered
        have tw : Within (env s).globals x.binding.ty := by
          exact Ordered.types es x m
        rw [fullKeeps fresh tw,full,e]
        simpa [ne] using old.morphism.globals x m
    · intro k g found
      obtain ⟨f',q,_,_⟩ := old.morphism.families k g found
      have here := flatFound (d := ⟨(env s).families,a::(env s).globals,ds⟩) found
      rw [same] at here
      exact ⟨flatFamily (full (a::(env s).globals)) g,by rw [fullFam]; exact here,by simp [flatFamily],by simp [flatFamily]⟩

/-! The count -/

theorem nothing : Linear fun _ => zero := by
  refine ⟨rfl,fun _ _ => (zeroPlus zero).symm,fun a _ => (scaleZero a).symm,?_⟩
  intro _ _ _ _ i c; change FitsArm _ 0 0; simp [FitsArm,show YutaUsage.rank 0 = 0 by rfl]

/-- An unfolded constant that may run costs nothing. -/
theorem Column.free {s} (h : Column s) (c : Complete (env s)) : ∀ e, M1.Total.Includes (Decl.flat (env s)) e →
    e.globals = [] → Signature e → Flow (env s) e (full (env s).globals) [] (fun _ => zero) := by
  suffices ∀ e, M1.Total.Includes (Decl.flat (env s)) e → e.globals = [] → Signature e →
      ∀ a ∈ (env s).globals, a.binding.mode.consumes = true → Spends e [] ((full (env s).globals).glob a.name) zero by
    intro e i n sg
    exact ⟨nothing,by simp,fun a j m u => this e i n sg a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp m)) u,
      fun _ _ _ _ _ => .inr rfl⟩
  induction h with
  | empty => simp [env]
  | @data s θ key share f h v fresh sc ix rows ih =>
    simp only [env] at c ⊢
    generalize (if share = true then key::(env s).data else (env s).data) = ds at c ⊢
    intro e i
    refine ih c e ⟨fun k g m => i.fam k g ?_,by simp [Decl.flat]⟩
    have free : (Decl.flat (env s)).families.lookup key = none := by rw [Decl.flat,flatFind,fresh]; rfl
    exact (includes (b := share) (f := flatFamily (full (env s).globals) f) free).fam k g m
  | @const s θ a share l h v fresh ty b paid ih =>
    simp only [env] at c ⊢
    generalize (if share = true then a.name::(env s).data else (env s).data) = ds at c ⊢
    have c' : Complete (env s) := fun x m => c x (List.mem_cons_of_mem _ m)
    have r := v.refine h.ordered.1 (fullFam _) (fullCovers h.ordered.1 θ)
    obtain ⟨t,e'⟩ := c a (List.mem_cons_self ..)
    have same : Decl.flat ⟨(env s).families,a::(env s).globals,ds⟩ = Decl.flat (env s) := by
      unfold Decl.flat
      congr 1
      exact List.map_congr_left fun z m => by simp only; rw [flatKept fresh (h.ordered.2 z m)]
    intro e i n sg
    rw [same] at i
    have old := ih c' e i n sg
    intro x m use
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨u,j,up⟩ := paid t e' use
      have w := (h.flat c').morphism
      have w' : Morphism (env s) e (fun _ => false) (full (env s).globals) := by
        refine ⟨w.closed,fun a m => i.judge (w.globals a m),fun k g found => ?_⟩
        obtain ⟨g',q,z⟩ := w.families k g found
        exact ⟨g',i.fam _ _ q,z⟩
      have f : Flow (env s) e (full (env s).globals) [] (fun _ => zero) :=
        ⟨nothing,by simp,fun a j m u => old a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp m)) u,
          fun _ _ _ _ _ => .inr rfl⟩
      rw [full,e']
      simpa using j.flat w' sg r f up
    · rw [full,e']
      simpa [fresh x m] using old x m use

/-! What follows for every view of a closed column -/

theorem Red.act {θ : SigMap} (cl : θ.Closed) {t u} (h : Red t u) : Red (θ.act t) (θ.act u) := by
  induction h with
  | beta => rw [SigMap.actSub cl]; simp only [SigMap.act]; exact .beta
  | pair => rw [SigMap.actSub cl]; simp only [SigMap.act]; exact .pair
  | iota a b c =>
    rw [SigMap.actApps,SigMap.actInputs]
    simp only [SigMap.act]
    exact .iota (by simp [a]) b (by simpa using c)
  | fam _ ih => simp only [SigMap.act,List.map_append,List.map_cons]; exact .fam ih
  | intro _ ih => simp only [SigMap.act,List.map_append,List.map_cons]; exact .intro ih
  | elimB _ ih => simp only [SigMap.act,List.map_append,List.map_cons]; exact .elimB ih
  | _ => simp only [SigMap.act]; constructor; assumption

inductive Forms (d : Env) (θ : SigMap) : Ctx → Prop where
  | nil : Forms d θ []
  | cons : Forms d θ g → Types d θ g b.ty (.univ l) → Forms d θ (b::g)

variable {s : List Item} {θ : SigMap} {g : Ctx} {t a : Expr}

theorem Column.judges (h : Column s) (c : Complete (env s)) (v : View (env s).globals θ) (j : Types (env s) θ g t a) :
    Judges (Decl.flat (env s)) (g.map (full (env s).globals).binder) ((full (env s).globals).act t) ((full (env s).globals).act a) :=
  j.flat (h.flat c).morphism (h.flat c).signature (v.refine h.ordered.1 (fullFam _) (fullCovers h.ordered.1 θ))

/-- The local demands stay, and the constants leave none. -/
theorem Column.spends {u : Uses} (h : Column s) (c : Complete (env s)) (v : View (env s).globals θ) (j : Costs (env s) θ g t u)
    (hi : Usage.Upper (resources (env s) g) u) :
    Spends (Decl.flat (env s)) (g.map (full (env s).globals).binder) ((full (env s).globals).act t)
      (fun i => if i < g.length then u i else 0) := by
  have k := h.flat c
  have f := h.free c _ ⟨fun _ _ m => m,fun _ m => m⟩ rfl k.signature
  have out := j.flat k.morphism k.signature (v.refine h.ordered.1 (fullFam _) (fullCovers h.ordered.1 θ))
    (f.over h.closes k.signature g) hi
  have e : besides (fun _ => zero) g.length u = fun i => if i < g.length then u i else 0 := by
    funext i; rw [besidesAt]; rfl
  rwa [e] at out

/-- Typed terms terminate, whatever the view, before and after unfolding. -/
theorem Column.strong (h : Column s) (c : Complete (env s)) (v : View (env s).globals θ) (w : Forms (env s) θ g)
    (j : Types (env s) θ g t a) : SN t ∧ SN ((full (env s).globals).act t) := by
  have k := h.flat c
  have formed : Formed (Decl.flat (env s)) (g.map (full (env s).globals).binder) := by
    clear j
    induction w with
    | nil => exact .nil
    | cons _ j ih => exact .cons ih (by simpa [SigMap.act,SigMap.binder] using h.judges c v j)
  have sc : (Decl.flat (env s)).families.all (fun x => familyScoped x.1 x.2.2) = true := by
    have := k.scopes; simp only [Env.scoped,Bool.and_eq_true] at this; exact this.2
  have s := strongOver (modelGood _) k.signature rfl
    (adequate k.registered sc rfl (modelGood _) fun _ h => ⟨h,rfl,rfl⟩) (rowScopes k.scopes) formed (h.judges c v j)
  exact ⟨s.reflect _ (Red.act h.closes),s⟩

/-- A closed term computes to a value of the shape of its type. -/
theorem Column.canonical (h : Column s) (c : Complete (env s)) (v : View (env s).globals θ) (j : Types (env s) θ [] t a) :
    ∃ b u, Canonical.Value (Decl.flat (env s)) ((full (env s).globals).act a) u ∧
      ∀ n ≥ b, computeAt n ((full (env s).globals).act t) = .ok u := by
  have k := h.flat c
  have q := h.judges c v j
  obtain ⟨b,u,p⟩ := Compute.ends (h.strong c v .nil j).2
  have e := p b (Nat.le_refl _)
  have s := (Compute.correct e).1
  have r := multiType k.scopes q s
  exact ⟨b,u,Canonical.value r (completeForm e (Delta.noGlobals r rfl)),p⟩

/-- No closed term has the type of a family without constructors. -/
theorem Column.consistent (h : Column s) (c : Complete (env s)) (v : View (env s).globals θ) {key ix} {f : Family}
    (found : family (env s) key = .ok f) (empty : f.rows = []) : ¬Types (env s) θ [] t (.fam key ix) := by
  intro j
  obtain ⟨_,u,w,_⟩ := h.canonical c v j
  rw [SigMap.act,fullFam] at w
  obtain ⟨_,_,_,_,_,q,r,_⟩ := w.data
  cases (flatFound found).symm.trans q
  simp [flatFamily,empty] at r

#print axioms Column.flat
#print axioms Column.spends
#print axioms Column.strong
#print axioms Column.canonical
#print axioms Column.consistent
end Decl
