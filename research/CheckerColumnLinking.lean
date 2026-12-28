import research.CheckerColumnRenaming
import research.CheckerRuleWeave
import Std.Data.HashMap

/-! A column `d` linked into a column `e`: each declaration of `d` has its image
in `e`. A step either adds the image of the next declaration, which is accepted
because the original was (`Linked.item`), or finds it in `e`. -/
namespace Param
open UK2 UK3 Expr
open YutaUsage (Mode Fits D Rig)
open M1.Total (earlier)

/-! ## Terms depend only on the names that are declared -/

/-- Two readings of the names agree on what `d` declares. -/
structure Agree (d : Sig) (θ η : SigMap) : Prop where
  fams : ∀ k f, d.find k = some f → θ.fam k = η.fam k
  glob : ∀ k c, d.hole? k = some c → θ.glob k = η.glob k

section
variable {d : Sig} {θ η : SigMap}

theorem Types.agree (w : Agree d θ η) {g t a} (j : Types d g t a) : θ.act t = η.act t := by
  induction j using Types.rec
    (motive_2 := fun _ _ _ xs _ => xs.map θ.act = xs.map η.act)
    (motive_3 := fun _ _ _ _ _ _ cs _ => ∀ z ∈ cs, θ.act z.2.2 = η.act z.2.2) with
  | global h => rw [SigMap.act,SigMap.act,w.glob _ _ h]
  | var | univ => simp only [SigMap.act]
  | fam f _ ih | intro f _ _ ih => rw [SigMap.act,SigMap.act,w.fams _ _ f,ih]
  | elim f routes arms _ _ _ _ _ _ a b c =>
    rw [SigMap.act,SigMap.act,w.fams _ _ f,a,b]
    congr 1
    refine List.map_congr_left fun x mem => ?_
    obtain ⟨i,l,rfl⟩ := List.getElem_of_mem mem
    exact c _ (List.mem_of_getElem? (zipAt (i := i) (List.getElem?_eq_getElem (by simp; omega))
      (zipAt (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem l))))
  | branch _ _ _ _ a b =>
    rename_i z h
    rcases List.mem_cons.mp h with rfl | h
    · exact a
    · exact b z h
  | empty => rename_i h; cases h
  | _ => simp_all [SigMap.act]

theorem TypeOf.agree (w : Agree d θ η) {g a} (h : TypeOf d g a) : θ.act a = η.act a := h.elim fun _ j => Types.agree w j

theorem Insts.agree (w : Agree d θ η) {g seen bs xs} (j : Insts d g seen bs xs) : xs.map θ.act = xs.map η.act :=
  List.map_congr_left fun x m => (instHas j x m).elim fun _ j => j.agree w

theorem Tele.agree (w : Agree d θ η) {g bs} (h : Tele d g bs) : bs.map θ.binder = bs.map η.binder := by
  induction bs generalizing g with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons,List.map_cons,ih h.2]; simp only [SigMap.binder,h.1.agree w]

theorem Known.agree (K : Known d) (w : Agree d θ η) {k f} (found : d.find k = some f) :
    f.shape.indices.map θ.act = f.shape.indices.map η.act ∧ f.shape.rows.map θ.row = f.shape.rows.map η.row := by
  constructor
  · have := (K.indices k f found).agree w
    rw [List.map_map,List.map_map] at this
    exact indexInj (by rw [List.map_map,List.map_map]; exact this)
  · refine List.map_congr_left fun row mem => ?_
    obtain ⟨t,r⟩ := K.rows k f found row mem
    unfold SigMap.row
    rw [r.agree w]
    congr 1
    have := t.agree w
    simp only [List.map_map] at this
    refine List.map_congr_left fun a m => ?_
    have := List.map_inj_left.mp this a m
    cases a with
    | stored b => exact congrArg Field.stored this
    | child m ix =>
      simp only [Function.comp_def,Field.binding,SigMap.binder,SigMap.act,Binder.mk.injEq,Expr.fam.injEq] at this
      simp only [SigMap.field,this.2.2]
end

/-! ## The image of each declaration -/

/-- What `θ` makes of a term whose bodies are in place. -/
def image (e : Column) (θ : SigMap) : SigMap := ⟨θ.fam,fun k => e.view.act (θ.glob k)⟩

/-- The image of the family `f`, named `k`. One in `abs` is hidden in `d`. -/
def FamAt (e : Sig) (η : SigMap) (abs : String → Bool) (k : String) (f : Decl) : Prop :=
  ∃ f', e.find (η.fam k) = some f' ∧ f'.params = f.params ∧ f'.shape.indices = f.shape.indices.map η.act ∧
    (if abs k then f.shape.rows = [] else f'.shape.rows = f.shape.rows.map η.row) ∧
    ∀ S, f.share = some S → ∃ S', f'.share = some S' ∧ ∀ i ∈ S', i ∈ S

/-- The image of the constant `a`, whose body and type have all bodies in place. -/
def SlotAt (e : Column) (θ : SigMap) (abs : String → Bool) (a : Slot) : Prop :=
  ∃ k b, θ.glob a.name = .global k ∧ e.slot? k = some b ∧ (a.binding.mode.consumes = true → b.binding.mode = a.binding.mode) ∧
    match a.body with
    | some t => avoids abs t = true ∧ e.view.glob k = (image e θ).act t
    | none => a.share = none ∧ Types e.sig [] (e.view.glob k) ((image e θ).act a.binding.ty)

theorem imageFam {e θ k} : (image e θ).fam k = θ.fam k := rfl
theorem viewFam {c : Column} {k} : c.view.fam k = k := rfl

structure Linked (d e : Column) (θ : SigMap) (abs : String → Bool) : Prop where
  names : ∀ k, ∃ k', θ.glob k = .global k'
  fams : ∀ k f, d.sig.find k = some f → FamAt e.sig (image e θ) abs k f
  slots : ∀ k a, d.slot? k = some a → SlotAt e θ abs a

theorem slotName {c : Column} {k a} (h : c.slot? k = some a) : a.name = k :=
  eq_of_beq (List.find?_some (p := fun a : Slot => a.name == k) h)

theorem viewAt {c : Column} {k a} (h : c.slot? k = some a) : c.view.glob k = a.body.getD (.global k) := by
  simp only [Column.view,h,Option.bind_some]

/-- A closed term can be used in every context. -/
theorem Types.anywhere {d : Sig} (sig : Tidy d) {t a} (fix : fixedAt 0 a = true) (j : Types d [] t a) (s : Sub) (h : Ctx) :
    Types d h t (run s a) := by
  have := (Sends.unit sig).at sig j (s := s) (h := h) (by intro i b e; simp at e)
  rwa [SigMap.actUnit,id_eq,id_eq,typedFixed j s (by simp)] at this

section
variable {d e : Column} {θ : SigMap} {abs : String → Bool}

/-- A hole of the signature is a constant without a body. -/
theorem Built.holeAt {d : Column} (h : Built d) : ∀ {k c}, d.sig.hole? k = some c →
    ∃ a, d.slot? k = some a ∧ a.body = none ∧ a.toConst = c := by
  induction h with
  | nil => intro k c h; simp [Sig.hole?] at h
  | @push d i h ok ih =>
    intro k c found
    cases i with
    | data f => exact ih found
    | const s =>
      have ok : ConstOK d s := ok
      have old : ∀ {k c}, d.sig.hole? k = some c → s.name ≠ k := by
        rintro k c h rfl
        obtain ⟨a,f,_⟩ := ih h
        rw [ok.1.2.2] at f; contradiction
      have slot : ∀ k, s.name ≠ k → (d.push (.const s)).slot? k = d.slot? k := fun k ne => by
        simp only [Column.slot?,Column.push,List.find?_cons]
        rw [show ((s.sight d.view).name == k) = false from beq_eq_false_iff_ne.mpr ne]
      cases b : s.body with
      | some t =>
        have found : d.sig.hole? k = some c := by simpa [Column.push,Slot.sight,b] using found
        rw [slot k (old found)]; exact ih found
      | none =>
        have found : (d.sig.const (s.sight d.view).toConst).hole? k = some c := by simpa [Column.push,Slot.sight,b] using found
        by_cases e : s.name = k
        · subst e
          refine ⟨s.sight d.view,by simp [Column.slot?,Column.push,Slot.sight],by simp [Slot.sight,b],?_⟩
          simpa [Sig.hole?,Sig.const,Slot.sight] using found
        · rw [slot k e]
          refine ih ?_
          simpa [Sig.hole?,Sig.const,Slot.sight,List.find?_cons,beq_eq_false_iff_ne.mpr e] using found

theorem Built.distinct {d : Column} (h : Built d) : Distinct d := by
  induction h with
  | nil => exact List.nodup_nil
  | @push d i h ok ih =>
    cases i with
    | data f => exact ih
    | const s =>
      have ok : ConstOK d s := ok
      refine List.nodup_cons.mpr ⟨fun m => ?_,ih⟩
      obtain ⟨a,m,e⟩ := List.mem_map.mp m
      exact oldName ok.1.2.2 (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem (List.getElem_of_mem m).choose_spec.choose)) (by
        rw [(List.getElem_of_mem m).choose_spec.choose_spec]; exact e.symm)

theorem Built.ready {d : Column} (h : Built d) : d.Ready := h.declared.2
theorem Built.known {d : Column} (h : Built d) : Known d.sig := h.declared.1.known
theorem Built.tidy {d : Column} (h : Built d) : Tidy d.sig := h.declared.1.tidy

theorem Linked.renames (L : Linked d e θ abs) (D : Built d) (E' : Built e) :
    Renames d e θ (image e θ) abs := by
  have v := D.ready
  have E := E'.tidy
  have cl := E'.ready.closed
  have closed : (image e θ).Closed := by
    intro k s
    obtain ⟨k',h⟩ := L.names k
    simp only [image,h,SigMap.act]
    exact cl k' s
  have bodies : ∀ k, e.view.act (θ.glob k) = (image e θ).act (d.view.glob k) := by
    intro k
    cases f : d.slot? k with
    | none => simp only [Column.view,f,Option.bind_none,Option.getD_none]; rw [SigMap.act]; rfl
    | some a =>
      rw [viewAt f]
      cases b : a.body with
      | none => rw [Option.getD_none,SigMap.act]; rfl
      | some t =>
        obtain ⟨k',_,g,_,_,m⟩ := L.slots k a f
        rw [b] at m
        rw [slotName f] at g
        rw [g,SigMap.act,Option.getD_some]; exact m.2
  refine ⟨⟨⟨closed,?_,fun k f h => ?_⟩,?_,E,cl,rfl,?_⟩,L.names,?_,?_⟩
  · intro k c h s g
    obtain ⟨a,f,b,rfl⟩ := D.holeAt h
    obtain ⟨k',_,q,_,_,m⟩ := L.slots k a f
    rw [b] at m
    rw [slotName f] at q
    have := m.2.anywhere E (fixedAct closed (v.sig.tidy.consts k _ h)) s g
    simpa only [image,q,SigMap.act] using this
  · obtain ⟨f',a,b,c,r,_⟩ := L.fams k f h
    exact ⟨f',a,b,c,r⟩
  · intro k
    cases f : d.slot? k with
    | none => simp [Column.view,f,avoids]
    | some a =>
      rw [viewAt f]
      cases b : a.body with
      | none => simp [avoids]
      | some t =>
        obtain ⟨_,_,_,_,_,m⟩ := L.slots k a f
        rw [b] at m; exact m.1
  · intro t
    induction t using Expr.rec (motive_2 := fun xs => (xs.map θ.act).map e.view.act = (xs.map d.view.act).map (image e θ).act) with
    | global k => simp only [SigMap.act]; exact bodies k
    | nil => rfl
    | cons _ _ a b => simp only [List.map_cons,a,b]
    | _ => simp only [SigMap.act,imageFam,viewFam, *]
  · intro k f S h s
    obtain ⟨f',a,_,_,_,m⟩ := L.fams k f h
    obtain ⟨S',x,y⟩ := m S s
    exact ⟨f',S',a,x,y⟩
  · intro k c h
    obtain ⟨a,f,b,rfl⟩ := D.holeAt h
    obtain ⟨_,_,_,_,_,m⟩ := L.slots k a f
    rw [b] at m; exact m.1

/-! ## Columns grow -/

structure Grows (d e : Column) : Prop where
  slot : ∀ k a, d.slot? k = some a → e.slot? k = some a
  find : ∀ k f, d.sig.find k = some f → e.sig.find k = some f
  hole : ∀ k c, d.sig.hole? k = some c → e.sig.hole? k = some c

theorem Grows.view (G : Grows d e) {k a} (h : d.slot? k = some a) : e.view.glob k = d.view.glob k := by
  rw [viewAt h,viewAt (G.slot k a h)]

theorem Grows.typed (G : Grows d e) (K : Known d.sig) (E : Tidy e.sig) {g t a} (j : Types d.sig g t a) : Types e.sig g t a := by
  have := (K.sends (θ := {}) ⟨rfl,fun _ _ _ => rfl⟩ G.find G.hole).typed E j
  simpa only [SigMap.actUnit,SigMap.binderUnit,List.map_id,id_eq] using this
end

/-- Both columns may grow, as long as the old names keep their images. -/
theorem Linked.grow {d d' e e' : Column} {θ θ' abs} (L : Linked d e θ abs) (D : Built d) (E' : Built e) (E : Tidy e'.sig)
    (G : Grows e e') (names : ∀ k, ∃ k', θ'.glob k = .global k')
    (glob : ∀ k a, d.slot? k = some a → θ'.glob k = θ.glob k) (fam : ∀ k f, d.sig.find k = some f → θ'.fam k = θ.fam k)
    (slots : ∀ k a, d'.slot? k = some a → d.slot? k = some a ∨ SlotAt e' θ' abs a)
    (fams : ∀ k f, d'.sig.find k = some f → d.sig.find k = some f ∨ FamAt e'.sig (image e' θ') abs k f) : Linked d' e' θ' abs := by
  have K := D.known
  have v := D.ready
  have F := E'.known
  have same : ∀ k a, d.slot? k = some a → (image e θ).glob k = (image e' θ').glob k := by
    intro k a h
    obtain ⟨k',b,q,f,_⟩ := L.slots k a h
    rw [slotName h] at q
    simp only [image,glob k a h,q,SigMap.act]
    exact (G.view f).symm
  have A : Agree d.sig (image e θ) (image e' θ') :=
    ⟨fun k f h => (fam k f h).symm,fun k c h => by obtain ⟨a,f,_⟩ := D.holeAt h; exact same k a f⟩
  refine ⟨names,fun k f h => ?_,fun k a h => ?_⟩
  · rcases fams k f h with h | h
    · obtain ⟨f',a,b,c,r,m⟩ := L.fams k f h
      obtain ⟨x,y⟩ := K.agree A h
      refine ⟨f',?_,b,c.trans x,?_,m⟩
      · rw [← A.fams k f h]; exact G.find _ _ a
      · split at r
        · rename_i h; rw [ite_eq_left h]; exact r
        · rename_i h; rw [ite_eq_right h]; exact r.trans y
    · exact h
  · rcases slots k a h with h | h
    · obtain ⟨k',b,q,f,m,r⟩ := L.slots k a h
      obtain ⟨ty,fit⟩ := v.slots k a h
      refine ⟨k',b,?_,G.slot _ _ f,m,?_⟩
      · rw [slotName h] at q ⊢; rw [glob k a h]; exact q
      · unfold Slot.Fits at fit
        split at r
        · rename_i t b
          rw [b] at fit
          exact ⟨r.1,by rw [G.view f,r.2]; exact fit.agree A⟩
        · refine ⟨r.1,?_⟩
          rw [G.view f,← ty.agree A]
          exact G.typed F E r.2
    · exact h

/-! ## The account moves -/

/-- Uses of the old names, as uses of the names that they become. -/
theorem gather {e : Column} {θ : SigMap} (as : List Slot)
    (at_ : ∀ a ∈ as, ∃ (j : Nat) (b : Slot), e.slots[j]? = some b ∧ θ.glob a.name = .global b.name ∧
      (a.binding.mode.consumes = true → b.binding.mode = a.binding.mode)) :
    ∃ F, Linear F ∧ (∀ u, Capture (as.map (·.binding)) u → Capture (resources e []) (F u)) ∧
      (∀ u, Reusable (as.map (·.binding)) u → Reusable (resources e []) (F u)) ∧
      ∀ (i : Nat) a, as[i]? = some a → ∃ j b, (b,j) ∈ e.slots.zipIdx ∧ θ.glob a.name = .global b.name ∧ F (delta i) = delta j := by
  induction as with
  | nil =>
    refine ⟨fun _ => zero,⟨rfl,fun _ _ => (zeroPlus _).symm,fun a _ => funext fun _ => (show a * 0 = 0 by rw [Rig.mc,Rig.zm]).symm,fun _ _ _ => Fair.zero⟩,
      fun _ _ _ _ _ => .inr rfl,fun _ _ => reusableZero,fun i a h => by simp at h⟩
  | cons a as ih =>
    obtain ⟨F,lin,cap,reu,im⟩ := ih fun x m => at_ x (List.mem_cons_of_mem _ m)
    obtain ⟨j,b,g,name,mode⟩ := at_ a (List.mem_cons_self ..)
    have one : ∀ (x : D) k, times x (delta j) k = if j = k then x else 0 := by
      intro x k
      unfold times delta
      by_cases h : j = k
      · simp only [h,beq_self_eq_true,ite_true]; rw [Rig.mc]; exact Rig.om x
      · simp only [beq_eq_false_iff_ne.mpr h,ite_eq_right h]; rw [Rig.mc]; exact Rig.zm x
    refine ⟨pay (delta j) F,payLinear lin,fun u h => ?_,fun u h => ?_,fun i c f => ?_⟩
    · intro k c f
      rcases cap (tail u) (fun i c f => h (i+1) c (by simpa using f)) k c f with z | z
      · exact .inl z
      · change c.mode.weight.get 0 = .many ∨ (times (u 0) (delta j) k + F (tail u) k).get 0 = 0
        rw [noPaid z,Rig.ac,Rig.za,one]
        split
        · rename_i e; subst e
          have : c = b.binding := by simpa [resources,g] using f.symm
          subst this
          rcases h 0 a.binding rfl with w | w
          · cases m : a.binding.mode with
            | index | copied => rw [m] at w; cases w
            | pass => rw [mode (by rw [m]; rfl)]; exact .inl w
          · exact .inr w
        · exact .inr rfl
    · refine Reusable.add (fun k c f n => ?_) (reu (tail u) fun i c f => h (i+1) c (by simpa using f))
      rw [one] at n ⊢
      split at n
      · rename_i e; subst e
        have : c = b.binding := by simpa [resources,g] using f.symm
        subst this
        obtain ⟨w,z⟩ := h 0 a.binding rfl n
        rw [ite_eq_left rfl]
        cases m : a.binding.mode with
        | index | copied => rw [m] at w; cases w
        | pass => rw [mode (by rw [m]; rfl)]; exact ⟨w,z⟩
      · exact absurd rfl n
    · cases i with
      | zero =>
        cases f
        refine ⟨j,b,List.mem_zipIdx_iff_getElem?.mpr g,name,?_⟩
        have z : tail (delta 0) = zero := by funext i; simp [delta,tail,zero]
        unfold pay
        rw [z,lin.empty,plusZero]
        funext i; exact Rig.om _
      | succ i =>
        obtain ⟨j',c,x,y,z⟩ := im i _ (by simpa using f)
        refine ⟨j',c,x,y,?_⟩
        rw [deltaSucc]; unfold pay
        change plus (times 0 (delta j)) (F (delta i)) = _
        rw [show times 0 (delta j) = zero from funext fun _ => Rig.zm _,zeroPlus,z]

theorem reusableWithin {r u v} (h : Reusable r v) (w : Within u v) : Reusable r u := by
  intro i b e n
  obtain ⟨m,f⟩ := h i b e fun z => n (((w i 0).2 (by rw [z]; decide)).trans z)
  exact ⟨m,Usage.fits w i f⟩

section
variable {d e : Column} {θ : SigMap} {abs : String → Bool}

/-! ## What was accepted stays accepted -/

theorem Links.typed {d e : Sig} {η : SigMap} (w : Links abs d e η) (sig : Tidy e) {g t a} (ok : avoids abs t = true)
    (j : Types d g t a) : Types e (g.map η.binder) (η.act t) (η.act a) := by
  have m : Maps e Expr.var (g.map η.binder) (g.map η.binder) := by
    intro i b f; rw [idRun]; exact .var f
  simpa only [idRun,id_eq] using w.at sig j ok m

section
variable {η : SigMap} (R : Renames d e θ η abs) (E : Built e)
include R E

theorem Renames.moved {g t a} (ok : avoids abs t = true) (j : Types d.sig g (d.view.act t) a) :
    Types e.sig (g.map η.binder) (e.view.act (θ.act t)) (η.act a) := by
  rw [R.over]; exact R.sends.typed E.tidy (avoidsView R.clean ok) j

theorem Renames.allowed {g t a l u} (w : Formed e.sig (g.map η.binder)) (ok : avoids abs t = true)
    (j : Types d.sig g (d.view.act t) a) (p : Allow d g l t u) : Priced e (g.map η.binder) (θ.act t) :=
  R.price E.ready E.distinct (evidentOf p) w (R.moved E ok j)

theorem Renames.typeOK {g a} (w : Formed e.sig (g.map η.binder)) (ok : avoids abs a = true) (h : TypeOK d g a) :
    TypeOK e (g.map η.binder) (θ.act a) := by
  obtain ⟨⟨l,j⟩,_,p⟩ := h
  exact ⟨⟨l,by simpa only [SigMap.act] using R.moved E ok j⟩,(R.allowed E w ok j p).1⟩

theorem Renames.smallOK {g a} (w : Formed e.sig (g.map η.binder)) (ok : avoids abs a = true) (h : SmallOK d g a) :
    SmallOK e (g.map η.binder) (θ.act a) := by
  obtain ⟨j,_,p⟩ := h
  exact ⟨by simpa only [SigMap.act] using R.moved E ok j,(R.allowed E w ok j p).1⟩

theorem Renames.paramsOK {as g} (w : Formed e.sig (g.map η.binder)) (ok : ∀ a ∈ as, avoids abs a = true) (h : ParamsOK d g as) :
    ParamsOK e (g.map η.binder) (as.map θ.act) := by
  induction as generalizing g with
  | nil => trivial
  | cons a as ih =>
    have x := R.typeOK E w (ok a (List.mem_cons_self ..)) h.1
    have eq : (.index (e.view.act (θ.act a))::g.map η.binder : Ctx) = (.index (d.view.act a)::g : Ctx).map η.binder := by
      rw [R.over]; rfl
    refine ⟨x,?_⟩
    rw [eq]
    refine ih ?_ (fun a m => ok a (List.mem_cons_of_mem _ m)) h.2
    rw [← eq]
    exact .cons (b := .index _) w x.1.choose_spec

theorem Renames.indexOK {as g} (w : Formed e.sig (g.map η.binder)) (ok : ∀ a ∈ as, avoids abs a = true) (h : IndexOK d g as) :
    IndexOK e (g.map η.binder) (as.map θ.act) := by
  induction as generalizing g with
  | nil => trivial
  | cons a as ih =>
    have x := R.smallOK E w (ok a (List.mem_cons_self ..)) h.1
    have eq : (.index (e.view.act (θ.act a))::g.map η.binder : Ctx) = (.index (d.view.act a)::g : Ctx).map η.binder := by
      rw [R.over]; rfl
    refine ⟨x,?_⟩
    rw [eq]
    refine ih ?_ (fun a m => ok a (List.mem_cons_of_mem _ m)) h.2
    rw [← eq]
    exact .cons (b := .index _) w x.1

omit E in
theorem Renames.overBinder (b : Binder) : e.view.binder (θ.binder b) = η.binder (d.view.binder b) := by
  simp only [SigMap.binder,R.over]
omit E in
theorem Renames.overList (xs : List Expr) : (xs.map θ.act).map e.view.act = (xs.map d.view.act).map η.act := by
  simp only [List.map_map]; exact List.map_congr_left fun x _ => R.over x
omit E in
theorem Renames.overRow (r : Row) : e.view.row (θ.row r) = η.row (d.view.row r) := by
  unfold SigMap.row
  congr 1
  · simp only [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    cases a with
    | stored b => exact congrArg Field.stored (R.overBinder b)
    | child m ix => exact congrArg (Field.child m) (R.overList ix)
  · exact R.overList _

theorem Renames.shareOK {g} {b : Binder} (w : Formed e.sig (g.map η.binder)) (ok : avoids abs b.ty = true)
    (ty : TypeOf d.sig g (d.view.act b.ty)) (h : MayShare d.sig g (d.view.binder b)) :
    MayShare e.sig (g.map η.binder) (e.view.binder (θ.binder b)) := by
  obtain ⟨l,j⟩ := ty
  exact R.share E.ready w ⟨l,by simpa only [SigMap.act] using R.moved E ok j⟩ (sharesOf (b := b.mode) (a := b.ty) h)
end

/-- The declaration that the family becomes. -/
def dataOf (θ : SigMap) (f : Decl) : Decl :=
  ⟨θ.fam f.name,f.params,f.share,f.shape.indices.map θ.act,f.shape.rows.map θ.row⟩
def constOf (θ : SigMap) (k : String) (s : Slot) : Slot :=
  {s with name := k, binding := θ.binder s.binding, body := s.body.map θ.act}

def fieldAvoids (abs : String → Bool) : Field → Bool
  | .stored b => avoids abs b.ty
  | .child _ ix => ix.all (avoids abs)
/-- No term of the declaration eliminates a family in `abs`. -/
def dataAvoids (abs : String → Bool) (f : Decl) : Bool :=
  f.shape.indices.all (avoids abs) && f.shape.rows.all fun r => r.fields.all (fieldAvoids abs) && r.result.all (avoids abs)

theorem bindingAvoids {a : Field} {k} (h : fieldAvoids abs a = true) : avoids abs (a.binding k).ty = true := by
  cases a with
  | stored => exact h
  | child m ix => simpa [fieldAvoids,Field.binding,avoids] using h

theorem uniformAct {η : SigMap} {n : Nat} {xs : List Expr} {rows : List Row} (h : uniform n ⟨xs,rows⟩ = true) :
    uniform n ⟨xs.map η.act,rows.map η.row⟩ = true := by
  have vars : ∀ n k, (paramVars n k).map η.act = paramVars n k := by
    intro n k; simp [paramVars,List.map_map,Function.comp_def,SigMap.act]
  have ps : ∀ (as : List Expr) (fs : List Field), isParams as fs = true → isParams (as.map η.act) (fs.map η.field) = true := by
    intro as
    induction as with
    | nil => intro fs h; cases fs <;> simp_all [isParams]
    | cons a as ih =>
      intro fs h
      cases fs with
      | nil => simp [isParams] at h
      | cons f fs =>
        cases f with
        | child => simp [isParams] at h
        | stored b =>
          simp only [isParams,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.map_cons,SigMap.field,SigMap.binder] at h ⊢
          exact ⟨⟨h.1.1,by rw [h.1.2]⟩,ih fs h.2⟩
  have us : ∀ (fs : List Field) k, uniformFields n k fs = true → uniformFields n k (fs.map η.field) = true := by
    intro fs
    induction fs with
    | nil => intros; rfl
    | cons f fs ih =>
      intro k h
      cases f with
      | stored => exact ih _ h
      | child m ix =>
        simp only [uniformFields,Bool.and_eq_true,beq_iff_eq,List.map_cons,SigMap.field] at h ⊢
        exact ⟨by rw [← List.map_take,h.1,vars],ih _ h.2⟩
  simp only [uniform,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.length_map,beq_iff_eq,List.mem_map,
    forall_exists_index,and_imp,forall_apply_eq_imp_iff₂] at h ⊢
  refine ⟨h.1,fun r m => ?_⟩
  obtain ⟨⟨a,b⟩,c⟩ := h.2 r m
  simp only [SigMap.row,List.length_map,← List.map_take,← List.map_drop]
  exact ⟨⟨ps _ _ a,us _ _ b⟩,by rw [c,vars]⟩

theorem telAct {ρ : SigMap} (cl : ρ.Closed) : ∀ {bs n}, scopedTel n bs = true → scopedTel n (bs.map ρ.binder) = true
  | [],_,_ => rfl
  | b::bs,n,h => by
    simp only [scopedTel,Bool.and_eq_true,List.map_cons] at h ⊢
    exact ⟨fixedAct cl h.1,telAct cl h.2⟩

theorem scopedAct {ρ : SigMap} (cl : ρ.Closed) {key f} (h : familyScoped key f = true) :
    familyScoped (ρ.fam key) ⟨f.indices.map ρ.act,f.rows.map ρ.row⟩ = true := by
  simp only [familyScoped,Bool.and_eq_true,List.all_eq_true] at h ⊢
  obtain ⟨⟨a,b⟩,c⟩ := h
  refine ⟨⟨?_,?_⟩,?_⟩
  · have := fixedAct cl a
    rwa [UK3.SigMap.onMotive (f' := ⟨f.indices.map ρ.act,f.rows.map ρ.row⟩) rfl] at this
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
      have := fixedAct cl (n := r.fields.length) (x t n)
      simpa [SigMap.row,fixedAt] using this
    · have := telAct cl y
      simpa [SigMap.row,List.map_map,Function.comp_def,← SigMap.fieldBinding] using this

theorem contextAct {η : SigMap} {n : Nat} {xs : List Expr} {rows rows'} :
    context n ⟨xs.map η.act,rows'⟩ = (context n ⟨xs,rows⟩).map η.binder := by
  simp [context,← List.map_take,List.map_map,Function.comp_def,SigMap.binder,Binder.index]
/-! ## Families -/

theorem familyThere {c : Column} {f : Decl} : (c.push (.data f)).sig.find f.name = some (SigMap.decl c.view f) := by
  simp [Column.push,Sig.find,Table.find,Sig.data,SigMap.decl]

theorem familyGrows {c : Column} {f : Decl} (v : c.Ready) (fresh : c.Fresh f.name) : Grows c (c.push (.data f)) :=
  ⟨fun _ _ h => h,fun _ _ => findNew (fresh.old v).2.1,fun _ _ h => h⟩

theorem HeadOK.item {c : Column} {f : Decl} (h : HeadOK c f) : ItemOK c (.data f.header) := by
  obtain ⟨a,b,s,m,p,i⟩ := h
  refine ⟨⟨a,?_,?_,m,p,i⟩,by simp [Decl.header]⟩
  · simp only [uniform,Bool.and_eq_true] at b ⊢
    exact ⟨b.1,rfl⟩
  · simp only [familyScoped,Bool.and_eq_true] at s ⊢
    exact ⟨s.1,rfl⟩

theorem FamAt.new {e : Sig} {η : SigMap} {k} {f f' : Decl} (found : e.find (η.fam k) = some f') (n : f'.params = f.params)
    (i : f'.shape.indices = f.shape.indices.map η.act) (r : f'.shape.rows = f.shape.rows.map η.row) (s : f'.share = f.share)
    (seen : abs k = false) : FamAt e η abs k f :=
  ⟨f',found,n,i,by rw [seen]; exact r,fun S h => ⟨S,s.trans h,fun _ m => m⟩⟩

/-- The next family of `d` has an image that is already there. -/
theorem Linked.meetData (L : Linked d e θ abs) (D : Built d) (E : Built e) {f : Decl}
    (h : FamAt e.sig (image e θ) abs f.name (SigMap.decl d.view f)) : Linked (d.push (.data f)) e θ abs := by
  refine L.grow D E E.tidy ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩ L.names (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ h => .inl h) fun k g found => ?_
  rcases Table.findCons found with ⟨rfl,rfl⟩ | ⟨_,found⟩
  · exact .inr h
  · exact .inl found

/-- `e` gets a declaration that `d` does not know. -/
theorem Linked.push (L : Linked d e θ abs) (D : Built d) (E : Built e) {i} (ok : ItemOK e i) : Linked d (e.push i) θ abs := by
  have g : Grows e (e.push i) := by
    cases i with
    | data f => exact familyGrows E.ready ok.1.1
    | const s =>
      have ok : ConstOK e s := ok
      have slot : ∀ k a, e.slot? k = some a → (e.push (.const s)).slot? k = some a := by
        intro k a h
        have ne : s.name ≠ k := by rintro rfl; rw [ok.1.2.2] at h; cases h
        simp only [Column.slot?,Column.push,List.find?_cons]
        rw [show ((s.sight e.view).name == k) = false from beq_eq_false_iff_ne.mpr ne]; exact h
      refine ⟨slot,fun k f h => ?_,fun k c h => ?_⟩
      · cases b : s.body <;> simpa [Column.push,Slot.sight,b,Sig.find,Sig.const] using h
      · have ne : s.name ≠ k := by rintro rfl; obtain ⟨a,f,_⟩ := E.holeAt h; rw [ok.1.2.2] at f; cases f
        cases b : s.body with
        | some => simpa [Column.push,Slot.sight,b] using h
        | none => simpa [Column.push,Slot.sight,b,Sig.hole?,Sig.const,List.find?_cons,beq_eq_false_iff_ne.mpr ne] using h
  exact L.grow D E (Built.push E ok).tidy g L.names (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ h => .inl h) fun _ _ h => .inl h

section
variable {η : SigMap}

theorem Renames.away (R : Renames d e θ η abs) (E : Built e) {f : Decl} {k'} (fresh : e.Fresh k') {g t a}
    (ok : avoids abs t = true) (j : Types (d.push (.data f)).sig g (d.view.act t) a) (no : M1.Total.avoids f.name (d.view.act t) = true) :
    M1.Total.avoids k' (e.view.act (θ.act t)) = true :=
  noForward (fresh.old E.ready).2.1 (R.moved E ok (forget (f := SigMap.decl d.view f) j no))

theorem Renames.awayAll (R : Renames d e θ η abs) (E : Built e) {f : Decl} {k'} (fresh : e.Fresh k') {g ix}
    (ok : ix.all (avoids abs) = true) (j : ∃ a, Types (d.push (.data f)).sig g (d.view.act (.fam f.name ix)) a)
    (no : earlier f.name (ix.map d.view.act) = true) : earlier k' ((ix.map θ.act).map e.view.act) = true := by
  rw [SigMap.act] at j
  obtain ⟨_,_,args⟩ := declNeeds j
  simp only [earlier,List.all_eq_true,List.mem_map,id_eq,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂] at no ok ⊢
  intro x m
  obtain ⟨_,j⟩ := instHas args _ (List.mem_map_of_mem m)
  exact R.away E fresh (ok x m) j (no x m)

/-- The rows, where `R` renames below the family and `S` renames with its header. -/
theorem Renames.rowOK {f : Decl} (R : Renames d e θ η abs) (E : Built e) (fresh : e.Fresh (θ.fam f.name))
    (S : Renames (d.push (.data f.header)) (e.push (.data (dataOf θ f).header)) θ η abs) (E' : Built (e.push (.data (dataOf θ f).header)))
    {res} (okr : res.all (avoids abs) = true) : ∀ {fs i g}, fs.all (fieldAvoids abs) = true →
    Formed (d.push (.data f.header)).sig g → Formed (e.push (.data (dataOf θ f).header)).sig (g.map η.binder) →
    RowOK (d.push (.data f.header)) f res i g fs →
    RowOK (e.push (.data (dataOf θ f).header)) (dataOf θ f) (res.map θ.act) i (g.map η.binder) (fs.map θ.field) := by
  intro fs
  induction fs with
  | nil =>
    intro i g _ _ w h
    have ok : avoids abs (.fam f.name res) = true := by simpa [avoids] using okr
    have s := S.smallOK E' w ok h.2
    rw [SigMap.act] at s
    exact ⟨R.awayAll E (f := f.header) fresh okr ⟨_,h.2.1⟩ h.1,s⟩
  | cons a fs ih =>
    intro i g oks wd w h
    simp only [List.all_cons,Bool.and_eq_true] at oks
    obtain ⟨q,s,⟨m,c⟩,r⟩ := h
    have ok := bindingAvoids (k := f.name) oks.1
    have s' := S.smallOK E' w ok s
    have name : (θ.field a).binding (dataOf θ f).name = θ.binder (a.binding f.name) := SigMap.fieldBinding a f.name
    have step : ((e.push (.data (dataOf θ f).header)).view.binder (θ.binder (a.binding f.name))::g.map η.binder : Ctx) =
        ((d.push (.data f.header)).view.binder (a.binding f.name)::g : Ctx).map η.binder := by
      rw [S.overBinder]; rfl
    rw [List.map_cons]
    refine ⟨?_,by rw [name]; exact s',⟨?_,fun on live => ?_⟩,?_⟩
    · cases a with
      | stored b => exact R.away E (f := f.header) fresh oks.1 s.1 q
      | child m ix => exact R.awayAll E (f := f.header) fresh oks.1 ⟨_,s.1⟩ q
    · rw [name]; exact S.shareOK E' w ok ⟨_,s.1⟩ m
    · rw [name] at live ⊢
      obtain ⟨n,x,y⟩ := c on live
      obtain ⟨n',z,st⟩ := termNormal E'.ready.sig w ⟨_,s'.1⟩
      refine ⟨n',z,?_⟩
      refine S.copies y ?_ st
      have := SigMap.join S.sends.closed x.2.2.1.join
      rw [← S.over] at this
      exact this.symm.trans z.2.2.1.join
    · rw [name,step]
      exact ih oks.2 (.cons (b := (d.push (.data f.header)).view.binder (a.binding f.name)) wd s.1) (by rw [← step]; exact .cons (b := (e.push (.data (dataOf θ f).header)).view.binder (θ.binder (a.binding f.name))) w s'.1) r
end

/-- The image of an accepted family is accepted, under a fresh name. -/
theorem Linked.data (L : Linked d e θ abs) (D : Built d) (E : Built e) {f : Decl} (ok : FamilyOK d f)
    (pure : dataAvoids abs f = true) (seen : abs f.name = false) (fresh : e.Fresh (θ.fam f.name)) :
    FamilyOK e (dataOf θ f) ∧ Linked (d.push (.data f)) (e.push (.data (dataOf θ f))) θ abs := by
  have R := L.renames D E
  have cl := R.sends.closed
  simp only [dataAvoids,Bool.and_eq_true] at pure
  have indices := List.all_eq_true.mp pure.1
  have rows := List.all_eq_true.mp pure.2
  have shape : (SigMap.decl e.view (dataOf θ f)).shape =
      ⟨(SigMap.decl d.view f).shape.indices.map (image e θ).act,(SigMap.decl d.view f).shape.rows.map (image e θ).row⟩ := by
    have a := R.overList f.shape.indices
    have b : (f.shape.rows.map θ.row).map e.view.row = (f.shape.rows.map d.view.row).map (image e θ).row := by
      simp only [List.map_map]; exact List.map_congr_left fun r _ => R.overRow r
    simp only [SigMap.decl,dataOf,a,b]
  have ctx : context f.params (SigMap.decl e.view (dataOf θ f)).shape =
      (context f.params (SigMap.decl d.view f).shape).map (image e θ).binder := by rw [shape]; exact contextAct
  obtain ⟨⟨fr,un,sc,ms,ps,is⟩,rs⟩ := ok
  have head : HeadOK e (dataOf θ f) := by
    have ps' : ParamsOK e [] ((dataOf θ f).shape.indices.take f.params) := by
      have := R.paramsOK E (g := []) .nil (fun a m => indices a (List.mem_of_mem_take m)) ps
      simpa [dataOf,List.map_take] using this
    refine ⟨fresh,by rw [shape]; exact uniformAct un,by rw [shape]; exact scopedAct cl sc,ms,ps',?_⟩
    have w : Formed e.sig ((context f.params (SigMap.decl d.view f).shape).map (image e θ).binder) := by
      rw [← ctx]; exact ParamsOK.formed (f := dataOf θ f) ps'
    have := R.indexOK E w (fun a m => indices a (List.mem_of_mem_drop m)) is
    show IndexOK e (context f.params (SigMap.decl e.view (dataOf θ f)).shape) _
    rw [ctx]
    simpa [dataOf,List.map_drop] using this
  have headD : HeadOK d f := ⟨fr,un,sc,ms,ps,is⟩
  have openD : Built (d.push (.data f.header)) := .push D headD.item
  have openE : Built (e.push (.data (dataOf θ f).header)) := .push E head.item
  have inside : Linked (d.push (.data f.header)) (e.push (.data (dataOf θ f).header)) θ abs := by
    refine (L.push D E head.item).meetData D openE ?_
    exact .new (f' := SigMap.decl e.view (dataOf θ f).header) familyThere rfl (R.overList _) rfl rfl seen
  have S := inside.renames openD openE
  have good : FamilyOK e (dataOf θ f) := by
    refine ⟨head,fun r' m' => ?_⟩
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp m'
    have pr := rows r m
    simp only [Bool.and_eq_true] at pr
    have := R.rowOK (f := f) E fresh S openE pr.2 (fs := r.fields.drop f.params) (i := f.params)
      (g := context f.params (SigMap.decl d.view f).shape)
      (List.all_eq_true.mpr fun a m => List.all_eq_true.mp pr.1 a (List.mem_of_mem_drop m)) (headD.formed D.declared.1 D.ready)
      (by rw [← ctx]; exact head.formed E.declared.1 E.ready) (rs r m)
    show RowOK (e.open (dataOf θ f)) (dataOf θ f) (r.result.map θ.act) f.params (context f.params (SigMap.decl e.view (dataOf θ f)).shape)
      ((r.fields.map θ.field).drop f.params)
    rw [ctx,← List.map_drop]
    exact this
  refine ⟨good,(L.push D E (i := .data (dataOf θ f)) good).meetData D (.push (i := .data (dataOf θ f)) E good) ?_⟩
  exact .new familyThere rfl (congrArg Family.indices shape) (congrArg Family.rows shape) rfl seen

/-! ## Constants -/

theorem slotFound {c : Column} {s : Slot} : (c.push (.const s)).slot? s.name = some (s.sight c.view) := by
  simp [Column.slot?,Column.push,Slot.sight]

/-- The next constant of `d` has an image that is already there. -/
theorem Linked.meetConst (L : Linked d e θ abs) (D : Built d) (E : Built e) {s : Slot}
    (h : SlotAt e θ abs (s.sight d.view)) : Linked (d.push (.const s)) e θ abs := by
  refine L.grow D E E.tidy ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩ L.names (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun k a found => ?_) fun k g found => .inl ?_
  · by_cases n : s.name = k
    · subst n; rw [slotFound] at found; cases found; exact .inr h
    · simp only [Column.slot?,Column.push,List.find?_cons] at found
      rw [show ((s.sight d.view).name == k) = false from beq_eq_false_iff_ne.mpr n] at found
      exact .inl found
  · cases b : s.body <;> simpa [Column.push,Slot.sight,b,Sig.find,Sig.const] using found

theorem Linked.bodyOK (L : Linked d e θ abs) (D : Built d) (E : Built e) {m a t} (pure : avoids abs t = true) (ok : BodyOK d m a t) :
    BodyOK e m (θ.act a) (θ.act t) := by
  have R := L.renames D E
  obtain ⟨j,u,p,cap⟩ := ok
  have j' := R.moved E (g := []) pure j
  have pr := R.allowed E (g := []) .nil pure j p
  refine ⟨by rw [R.over a]; exact j',?_⟩
  cases m with
  | index | copied => obtain ⟨v,q⟩ := pr.1; exact ⟨v,q,fun h => by contradiction⟩
  | pass z =>
    obtain ⟨F,lin,capt,reu,im⟩ := gather (e := e) (θ := θ) d.slots fun a mem => by
      obtain ⟨i,l⟩ := List.mem_iff_getElem?.mp mem
      have f := position D.distinct 0 (List.mem_zipIdx_iff_getElem?.mpr l)
      have f : d.slot? a.name = some a := by
        cases h : d.slot? a.name with
        | none => exact absurd (List.find?_eq_none.mp h a mem) (by simp)
        | some b =>
          obtain ⟨i',l'⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some h)
          have x := position D.distinct 0 (List.mem_zipIdx_iff_getElem?.mpr l')
          rw [slotName h,f] at x
          cases x; rfl
      obtain ⟨k,b,name,g,mode,_⟩ := L.slots _ a f
      obtain ⟨j,r⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some g)
      exact ⟨j,b,r,by rw [name,slotName g],mode⟩
    have re : Reusable (resources d []) u := by
      intro i b e n
      simp only [resources,List.nil_append,List.getElem?_map,Option.map_eq_some_iff] at e
      obtain ⟨a,e,rfl⟩ := e
      obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
      exact cap rfl ⟨i,l⟩ n
    have c : Carries d e θ (image e θ) Expr.var [] [] F (fun _ => True) := by
      refine ⟨fun i b e => by simp at e,lin,fun u h => capt u (by simpa [resources] using h),fun i b e => by simp at e,fun a i mem _ => ?_⟩
      obtain ⟨j,b,x,y,z⟩ := im i a (List.mem_zipIdx_iff_getElem?.mp mem)
      rw [y,runGlobal,List.length_nil,Nat.zero_add,z]
      simpa using Spends.global (g := []) x rfl
    have sp := c.spends R.toMoves R.closed (Param.spends p) pure Live.all
    rw [idRun,id_eq] at sp
    obtain ⟨w,q,le⟩ := pr.2 sp
    refine ⟨w,q,fun _ i n => ?_⟩
    have := reusableWithin (reu u (by simpa [resources] using re)) le i (e.slots.get i).binding (by simp [resources]) n
    exact this

/-- The image of an accepted constant is accepted, under a fresh name. -/
theorem Linked.const (L : Linked d e θ abs) (D : Built d) (E : Built e) {s : Slot} {k} (ok : ConstOK d s) (name : θ.glob s.name = .global k)
    (pure : avoids abs s.binding.ty = true) (pureBody : ∀ t, s.body = some t → avoids abs t = true) (claim : s.share = none)
    (fresh : e.Fresh k) :
    ConstOK e (constOf θ k s) ∧ Linked (d.push (.const s)) (e.push (.const (constOf θ k s))) θ abs := by
  have R := L.renames D E
  obtain ⟨_,fix,ty,_,body⟩ := ok
  have good : ConstOK e (constOf θ k s) := by
    refine ⟨fresh,?_,R.typeOK E (g := []) .nil pure ty,fun n h => ?_,fun t h => ⟨?_,claim⟩⟩
    · show fixedAt 0 (e.view.act (θ.act s.binding.ty)) = true
      rw [R.over]; exact fixedAct R.sends.closed fix
    · rw [show (constOf θ k s).share = s.share from rfl,claim] at h; cases h
    · obtain ⟨t,b,rfl⟩ := Option.map_eq_some_iff.mp h
      exact L.bodyOK D E (pureBody t b) (body t b).1
  have E' := Built.push (i := .const (constOf θ k s)) E good
  have L' := L.push D E (i := .const (constOf θ k s)) good
  have R' := L'.renames D E'
  refine ⟨good,L'.meetConst D E' ⟨k,_,name,slotFound,fun _ => rfl,?_⟩⟩
  have at_ : (e.push (.const (constOf θ k s))).view.glob k = (s.body.map fun t => e.view.act (θ.act t)).getD (.global k) := by
    rw [show (e.push (.const (constOf θ k s))).view.glob k = _ from viewAt (slotFound (s := constOf θ k s))]
    simp [Slot.sight,constOf,Option.map_map,Function.comp_def]
  -- The type and the body of `s` do not mention the new name.
  have old : ∀ {t a}, Types d.sig [] (d.view.act t) a → e.view.act (θ.act t) = (image (e.push (.const (constOf θ k s))) θ).act (d.view.act t) := by
    intro t a j
    rw [R.over]
    refine Types.agree (θ := image e θ) (η := image (e.push (.const (constOf θ k s))) θ) ⟨fun _ _ _ => rfl,fun l c h => ?_⟩ j
    obtain ⟨a,f,_⟩ := D.holeAt h
    obtain ⟨k',b,q,g,_⟩ := L.slots l a f
    rw [slotName f] at q
    simp only [image,q,SigMap.act]
    have ne : k ≠ k' := by rintro rfl; rw [fresh.2.2] at g; cases g
    rw [slotNew,ite_eq_right (show (constOf θ k s).name ≠ k' from ne)]
  show match (s.body.map d.view.act) with | some t => _ | none => _
  cases b : s.body with
  | some t =>
    refine ⟨avoidsView R.clean (pureBody t b),?_⟩
    rw [at_,b]
    exact old (body t b).1.1
  | none =>
    refine ⟨claim,?_⟩
    rw [at_,b]
    show Types _ [] (.global k) ((image (e.push (.const (constOf θ k s))) θ).act (d.view.act s.binding.ty))
    rw [← old ty.1.choose_spec]
    have : (e.push (.const (constOf θ k s))).sig.hole? k = some ((constOf θ k s).sight e.view).toConst := by
      simp [Column.push,Slot.sight,constOf,b,Sig.hole?,Sig.const]
    exact .global this

#print axioms Linked.data
#print axioms Linked.const
end

/-! ## Linking -/

deriving instance ReflBEq, LawfulBEq for Const
deriving instance ReflBEq, LawfulBEq for Slot
deriving instance ReflBEq, LawfulBEq for Decl
deriving instance BEq, ReflBEq, LawfulBEq for Sig
deriving instance BEq, ReflBEq, LawfulBEq for Column

/-- What the names of a column have become. The others stay as they are. -/
structure Names where
  fams : Std.HashMap String String := {}
  consts : Std.HashMap String String := {}

def Names.map (n : Names) : SigMap := ⟨fun k => n.fams.getD k k,fun k => .global (n.consts.getD k k)⟩
def Names.fam (n : Names) (k l : String) : Names := {n with fams := n.fams.insert k l}
def Names.const (n : Names) (k l : String) : Names := {n with consts := n.consts.insert k l}

/-- `d` is linked into `e`, as far as `d` goes. The families in `abs` are hidden in `d`. -/
structure Placing (abs : String → Bool) (d e : Column) where
  names : Names := {}
  ok : Linked d e names.map abs

namespace Placing
variable {abs : String → Bool} {d e : Column}

def start : Placing abs {} e := ⟨{},fun _ => ⟨_,rfl⟩,by simp [Sig.find,Table.find],by simp [Column.slot?]⟩

theorem aimFam (p : Placing abs d e) (D : Built d) (E : Built e) {k} (l : String) (fresh : d.sig.find k = none) :
    Linked d e (p.names.fam k l).map abs := by
  refine p.ok.grow D E E.tidy ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩ (fun _ => ⟨_,rfl⟩) (fun _ _ _ => rfl) (fun j f h => ?_)
    (fun _ _ h => .inl h) fun _ _ h => .inl h
  have ne : k ≠ j := by rintro rfl; rw [fresh] at h; cases h
  simp only [Names.map,Names.fam,Std.HashMap.getD_insert,beq_eq_false_iff_ne.mpr ne]; rfl

theorem aimConst (p : Placing abs d e) (D : Built d) (E : Built e) {k} (l : String) (fresh : d.slot? k = none) :
    Linked d e (p.names.const k l).map abs := by
  refine p.ok.grow D E E.tidy ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩ (fun _ => ⟨_,rfl⟩) (fun j f h => ?_) (fun _ _ _ => rfl)
    (fun _ _ h => .inl h) fun _ _ h => .inl h
  have ne : k ≠ j := by rintro rfl; rw [fresh] at h; cases h
  simp only [Names.map,Names.const,Std.HashMap.getD_insert,beq_eq_false_iff_ne.mpr ne]; rfl

instance (S : Option (List Nat)) (f' : Decl) : Decidable (∀ T, S = some T → ∃ S', f'.share = some S' ∧ ∀ i ∈ S', i ∈ T) :=
  option S fun T => match h : f'.share with
    | none => .isFalse (by simp)
    | some S' => decidable_of_iff (∀ i ∈ S', i ∈ T) (by simp)

instance famR (e : Sig) (η : SigMap) (k : String) (f : Decl) : Decidable (FamAt e η abs k f) :=
  match h : e.find (η.fam k) with
  | none => .isFalse (by rintro ⟨_,x,_⟩; rw [h] at x; cases x)
  | some f' =>
    letI same : ∀ (xs ys : List Expr), Decidable (xs = ys) := fun xs ys => decidable_of_iff _ (beq_iff_eq (a := xs) (b := ys))
    letI rows : ∀ (xs ys : List Row), Decidable (xs = ys) := fun xs ys => decidable_of_iff _ (beq_iff_eq (a := xs) (b := ys))
    decidable_of_iff (f'.params = f.params ∧ f'.shape.indices = f.shape.indices.map η.act ∧
      (if abs k then f.shape.rows = [] else f'.shape.rows = f.shape.rows.map η.row) ∧
      ∀ S, f.share = some S → ∃ S', f'.share = some S' ∧ ∀ i ∈ S', i ∈ S)
      ⟨fun x => ⟨f',h,x⟩,fun ⟨_,a,x⟩ => by rw [h] at a; cases a; exact x⟩

/-- The next family of `d` is the family `k` of `e`. -/
def meetData (p : Placing abs d e) (D : Built d) (E : Built e) (f : Decl) (ok : FamilyOK d f) (k : String) :
    Option (Placing abs (d.push (.data f)) e) :=
  let n := p.names.fam f.name k
  if h : FamAt e.sig (image e n.map) abs f.name (SigMap.decl d.view f) then
    some ⟨n,(p.aimFam D E k (ok.1.1.old D.ready).2.1).meetData D E h⟩
  else none

/-- A declaration of `e` that needs no check, and `d` linked up to its origin. -/
structure Next (abs : String → Bool) (d e : Column) where
  item : Item
  ok : ItemOK e item
  placing : Placing abs d (e.push item)

/-- The next family of `d` is declared in `e`, with the name `k`. -/
def addData (p : Placing abs d e) (D : Built d) (E : Built e) (f : Decl) (ok : FamilyOK d f) (k : String) :
    Option (Next abs (d.push (.data f)) e) :=
  let n := p.names.fam f.name k
  have name : n.map.fam f.name = k := by simp [n,Names.map,Names.fam]
  if h : dataAvoids abs f = true ∧ abs f.name = false ∧ e.Fresh k then
    have both := (p.aimFam D E k (ok.1.1.old D.ready).2.1).data D E ok h.1 h.2.1 (by rw [name]; exact h.2.2)
    some ⟨.data (dataOf n.map f),both.1,n,both.2⟩
  else none

def slotR (E : Built e) (n : Names) (s : Slot) (ty : TypeOf e.sig [] ((image e n.map).act s.binding.ty)) :
    Option (PLift (SlotAt e n.map abs s)) :=
  let k := n.consts.getD s.name s.name
  match f : e.slot? k with
  | none => none
  | some b =>
    if m : s.binding.mode.consumes = true → b.binding.mode = s.binding.mode then
      match body : s.body with
      | some t =>
        if h : avoids abs t = true ∧ (e.view.glob k == (image e n.map).act t) = true then
          some ⟨k,b,rfl,f,m,by rw [body]; exact ⟨h.1,eq_of_beq h.2⟩⟩
        else none
      | none =>
        if c : s.share = none then
          match against E.ready.sig .nil ty (nameAnswer E.ready k) with
          | .isTrue j => some ⟨k,b,rfl,f,m,by rw [body]; exact ⟨c,by rwa [SigMap.act] at j⟩⟩
          | .isFalse _ => none
        else none
    else none

/-- The next constant of `d` is the constant `k` of `e`. -/
def meetConst (p : Placing abs d e) (D : Built d) (E : Built e) (s : Slot) (ok : ConstOK d s) (k : String) :
    Option (Placing abs (d.push (.const s)) e) :=
  let n := p.names.const s.name k
  have L := p.aimConst D E k ok.1.2.2
  if pure : avoids abs s.binding.ty = true then
    have R := L.renames D E
    have ty : TypeOf e.sig [] ((image e n.map).act (d.view.act s.binding.ty)) := by
      obtain ⟨l,j⟩ := ok.2.2.1.1
      have := R.sends.typed E.tidy (avoidsView R.clean pure) j
      rw [SigMap.act] at this; exact ⟨l,this⟩
    (slotR (abs := abs) E n (s.sight d.view) ty).map fun h => ⟨n,L.meetConst D E h.down⟩
  else none

/-- The next constant of `d` is declared in `e`, with the name `k`. -/
def addConst (p : Placing abs d e) (D : Built d) (E : Built e) (s : Slot) (ok : ConstOK d s) (k : String) :
    Option (Next abs (d.push (.const s)) e) :=
  let n := p.names.const s.name k
  have name : n.map.glob s.name = .global k := by simp [n,Names.map,Names.const]
  letI : Decidable (∀ t, s.body = some t → avoids abs t = true) := option _ fun _ => inferInstance
  if h : avoids abs s.binding.ty = true ∧ (∀ t, s.body = some t → avoids abs t = true) ∧ s.share = none ∧ e.Fresh k then
    have both := (p.aimConst D E k ok.1.2.2).const D E ok name h.1 h.2.1 h.2.2.1 h.2.2.2
    some ⟨.const (constOf n.map k s),both.1,n,both.2⟩
  else none

/-- `e` was extended meanwhile. The columns are compared by address, as `e` is
still part of the history. -/
def follow (p : Placing abs d e) (D : Built d) : {e' : Column} → History e' → Option (Placing abs d e')
  | e',h =>
    if e'.sig.fams.length+e'.slots.length ≤ e.sig.fams.length+e.slots.length then
      if same : (withPtrEq e e' (fun _ => e == e') fun h => by subst h; simp) = true then some ((eq_of_beq (a := e) (b := e') same) ▸ p) else none
    else match h with
      | .nil => none
      | .push h i ok => (p.follow D h).map fun q => ⟨q.names,q.ok.push D h.built ok⟩
end Placing
end Param
