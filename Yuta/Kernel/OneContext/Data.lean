import Yuta.Kernel.OneContext.Walk
import Yuta.Kernel.Parameters.Audit

/-! Families. A declaration is closed: what it uses of a Spec is a parameter,
and a parameter may be marked. The fields are checked with the family known by
its header, as in `Param`. -/
namespace OneContext
open UK2 UK3 Expr Param
open YutaUsage (Mode Fits Calls)
open M1.Total (both allR earlier)

/-- A type as it is stored, with every visible body in its place. -/
def still (a : Expr) : Expr := place .var a

/-- A context without bodies. -/
def over (g : Ctx) : Scope := ⟨g.map Binder.mode,g,.var⟩

theorem upVar : up .var = .var := by funext i; cases i <;> simp [up,lift,mapVars]
theorem overBind (g : Ctx) (b : Binder) : (over g).bind b = over (b::g) := by simp only [over,Scope.bind,upVar]; rfl

def TypeW (D : Fams) (g : Ctx) (a : Expr) := TypeOf D.sig g (still a) ∧ ∃ u, Admit D (over g) false a u
def SmallW (D : Fams) (g : Ctx) (a : Expr) := Types D.sig g (still a) (.univ 0) ∧ ∃ u, Admit D (over g) false a u

def pmode (need : List Nat) (i : Nat) : Mode := if i ∈ need then .copied else .index

def ParamsW (D : Fams) (need : List Nat) : Nat → Ctx → List Expr → Prop
  | _,_,[] => True
  | i,g,a::as => TypeW D g a ∧ ParamsW D need (i+1) (⟨pmode need i,still a⟩::g) as
def IndexW (D : Fams) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => SmallW D g a ∧ IndexW D (.index (still a)::g) as

/-- The parameters, in `context`, with their marks. -/
def paramCtx (need : List Nat) : Nat → Ctx → List Expr → Ctx
  | _,g,[] => g
  | i,g,a::as => paramCtx need (i+1) (⟨pmode need i,still a⟩::g) as

def Field.still : Field → Field
  | .stored b => .stored ⟨b.mode,OneContext.still b.ty⟩
  | .child m ix => .child m (ix.map OneContext.still)
def rowStill (r : Row) : Row := {r with fields := r.fields.map Field.still, result := r.result.map still}
/-- The declaration as it is stored. -/
def declStill (f : Decl) : Decl := {f with shape := ⟨f.shape.indices.map still,f.shape.rows.map rowStill⟩}

/-- Under `i` binders parameter `j` is variable `i-1-j`. A family that claims
`share = some S` assumes this much of its parameters, and what is marked. -/
def allowed (f : Decl) (i : Nat) (g : Ctx) (v : Nat) : Bool := granted f i v || marks g v

def FieldW (D : Fams) (f : Decl) (i : Nat) (g : Ctx) (b : Binder) :=
  Asks D.sig g ⟨b.mode,still b.ty⟩ ∧ (f.share.isSome = true → b.mode.consumes = true → Copyable D.sig (allowed f i g) (still b.ty))

/-- A field does not name the family other than as the type of a child, and a
child is never marked. -/
def QuietW (k : String) : Field → Prop
  | .stored b => M1.Total.avoids k (still b.ty) = true
  | .child m ix => earlier k (ix.map still) = true ∧ m ≠ .copied

def RowW (D : Fams) (f : Decl) (result : List Expr) : Nat → Ctx → List Field → Prop
  | _,g,[] => earlier f.name (result.map still) = true ∧ SmallW D g (.fam f.name result)
  | i,g,a::fs => QuietW f.name a ∧ SmallW D g (a.binding f.name).ty ∧ FieldW D f i g (a.binding f.name) ∧
      RowW D f result (i+1) (⟨(a.binding f.name).mode,still (a.binding f.name).ty⟩::g) fs

/-- The table while the fields of `f` are checked, and after. -/
def Fams.opened (D : Fams) (f : Decl) (need : List Nat) : Fams :=
  ⟨D.sig.data (declStill f).header,fun k => if k = f.name then need else D.need k⟩
def Fams.push (D : Fams) (f : Decl) (need : List Nat) : Fams :=
  ⟨D.sig.data (declStill f),fun k => if k = f.name then need else D.need k⟩

def HeadW (D : Fams) (f : Decl) (need : List Nat) :=
  Fresh D.sig f.name ∧ uniform f.params (declStill f).shape = true ∧ familyScoped f.name (declStill f).shape = true ∧
  (∀ s, f.share = some s → ∀ i ∈ s, i < f.params) ∧ (∀ i ∈ need, i < f.params) ∧
  ParamsW D need 0 [] (f.shape.indices.take f.params) ∧
  IndexW D (paramCtx need 0 [] (f.shape.indices.take f.params)) (f.shape.indices.drop f.params)

def DataOK (D : Fams) (f : Decl) (need : List Nat) := HeadW D f need ∧
  ∀ r ∈ f.shape.rows, RowW (D.opened f need) f r.result f.params (paramCtx need 0 [] (f.shape.indices.take f.params)) (r.fields.drop f.params)

/-! ## Modes do not matter for types -/

def Alike (g h : Ctx) := g.map Binder.ty = h.map Binder.ty

theorem Alike.at (e : Alike g h) {i : Nat} {b : Binder} (f : g[i]? = some b) : ∃ m, h[i]? = some ⟨m,b.ty⟩ := by
  have : (h.map Binder.ty)[i]? = some b.ty := by rw [← e,List.getElem?_map,f]; rfl
  rw [List.getElem?_map,Option.map_eq_some_iff] at this
  obtain ⟨⟨m,_⟩,x,rfl⟩ := this
  exact ⟨m,x⟩

theorem Alike.types {d : Sig} (sig : Tidy d) {g h : Ctx} (e : Alike g h) {t a} (j : Types d g t a) : Types d h t a := by
  have m : Param.Maps d Expr.var g h := by
    intro i b f
    obtain ⟨m,x⟩ := e.at f
    rw [idRun,id_eq]; exact .var (b := ⟨m,b.ty⟩) x
  simpa only [idRun,id_eq] using substitution sig j m

theorem Alike.insts {d : Sig} (sig : Tidy d) {g h : Ctx} (e : Alike g h) {seen bs xs} (j : Insts d g seen bs xs) : Insts d h seen bs xs := by
  induction bs generalizing seen xs with
  | nil => cases j; exact .nil
  | cons b bs ih => cases j with | cons x r => exact .cons (e.types sig x) (ih r)

theorem Alike.cons (e : Alike g h) (m m' : Mode) (a : Expr) : Alike (⟨m,a⟩::g) (⟨m',a⟩::h) := congrArg (a::·) e

/-! ## The table gets the metatheory -/

section
variable {D : Fams} {f : Decl} {need : List Nat}

theorem paramLike {i g h as} (e : Alike g h) : Alike (paramCtx need i g as) (((as.map still).map Binder.index).reverse ++ h) := by
  induction as generalizing i g h with
  | nil => exact e
  | cons a as ih => simpa [paramCtx,Binder.index] using ih (e.cons (pmode need i) .index (still a))

theorem ParamsW.types (sig : Tidy D.sig) {i g h as} (p : ParamsW D need i g as) (e : Alike g h) : ParamTypes D.sig h (as.map still) := by
  induction as generalizing i g h with
  | nil => trivial
  | cons a as ih => exact ⟨p.1.1.elim fun l j => ⟨l,e.types sig j⟩,ih p.2 (e.cons _ _ _)⟩

theorem IndexW.types (sig : Tidy D.sig) {g h as} (p : IndexW D g as) (e : Alike g h) : IndexTypes D.sig h (as.map still) := by
  induction as generalizing g h with
  | nil => trivial
  | cons a as ih => exact ⟨e.types sig p.1.1,ih p.2 (e.cons _ _ _)⟩

theorem HeadW.like : Alike (paramCtx need 0 [] (f.shape.indices.take f.params)) (context f.params (declStill f).shape) := by
  simpa [context,declStill,List.map_take] using paramLike (need := need) (i := 0) (as := f.shape.indices.take f.params) (show Alike [] [] from rfl)

variable (K : Declared D.sig) (h : HeadW D f need)
include K h

theorem HeadW.params : ParamTypes D.sig [] ((declStill f).shape.indices.take f.params) := by
  have := h.2.2.2.2.2.1.types K.tidy (show Alike [] [] from rfl)
  simpa [declStill,List.map_take] using this
theorem HeadW.indices : IndexTypes D.sig (context f.params (declStill f).shape) ((declStill f).shape.indices.drop f.params) := by
  have := h.2.2.2.2.2.2.types K.tidy HeadW.like
  simpa [declStill,List.map_drop] using this
theorem HeadW.header : Declared (D.opened f need).sig :=
  Declared.header (f := declStill f) K h.1 (uniformLength h.2.1) h.2.2.1 (h.params K) (h.indices K)

theorem rowW {res i g g' fs} (r : RowW (D.opened f need) f res i g fs) (e : Alike (g.map (unknown f.name).binder) g') :
    RowTypes D.sig (declStill f).shape.indices (res.map still) g' (fs.map Field.still) := by
  have H := h.header K
  have find : (D.opened f need).sig.find f.name = some (declStill f).header := by
    simp [Fams.opened,Sig.find,Table.find,Sig.data,Decl.header,declStill]
  have back : ∀ {g g' xs}, Alike (g.map (unknown f.name).binder) g' → Types (D.opened f need).sig g (still (.fam f.name xs)) (.univ 0) → earlier f.name (xs.map still) = true →
      Insts D.sig g' [] ((declStill f).shape.indices.map Binder.index) (xs.map still) := by
    intro g g' xs e j no
    rw [show still (.fam f.name xs) = .fam f.name (xs.map still) by unfold still; rw [place,placeMap]] at j
    have a := K.unnameArgs (f := declStill f) h.1 H (h.params K) (h.indices K) (j.args find) no
    have keep : Keeps D.sig (unknown f.name) := ⟨rfl,fun k g e => ite_eq_right (by rintro rfl; rw [h.1.2.1] at e; contradiction)⟩
    have tele : Tele D.sig [] ((declStill f).shape.indices.map Binder.index) := by
      rw [← List.take_append_drop f.params (declStill f).shape.indices,List.map_append]
      exact (paramTele (h.params K)).append (by simpa [context] using indexTele (h.indices K))
    rw [show ((declStill f).header.shape.indices.map Binder.index).map (unknown (declStill f).name).binder = _ from tele.kept keep] at a
    exact e.insts K.tidy a
  induction fs generalizing i g g' with
  | nil => exact back e r.2.1 r.1
  | cons a fs ih =>
    obtain ⟨q,⟨j,_⟩,_,rest⟩ := r
    cases a with
    | stored b =>
      have x := K.unname (f := declStill f) h.1 H (h.params K) (h.indices K) j q
      rw [SigMap.act] at x
      refine ⟨e.types K.tidy x,ih rest ?_⟩
      have z : (unknown f.name).act (still b.ty) = still b.ty := actAvoids q
      simp only [List.map_cons,SigMap.binder,Field.binding,z]
      exact e.cons _ _ _
    | child m ix =>
      refine ⟨back e j q.1,ih rest ?_⟩
      have z : (ix.map still).map (unknown f.name).act = ix.map still := by
        refine (List.map_congr_left fun x m => ?_).trans (List.map_id _)
        exact actAvoids (List.all_eq_true.mp (show ((ix.map still).map (M1.Total.avoids f.name)).all id = true from q.1) _ (List.mem_map_of_mem m))
      have y : (unknown f.name).act (still (.fam f.name ix)) = .fam self (ix.map still) := by
        rw [show still (.fam f.name ix) = .fam f.name (ix.map still) by unfold still; rw [place,placeMap],SigMap.act,z]
        exact congrArg (fun k => Expr.fam k _) (ite_eq_left rfl)
      simp only [List.map_cons,SigMap.binder,Field.binding,y]
      exact e.cons _ _ _
end

theorem DataOK.declared {D : Fams} {f need} (K : Declared D.sig) (h : DataOK D f need) : Declared (D.push f need).sig := by
  obtain ⟨h,rows⟩ := h
  refine .data (f := declStill f) K h.1 h.2.1 h.2.2.1 (h.params K) (h.indices K) fun row mem => ?_
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp mem
  have keep : Keeps D.sig (unknown f.name) := ⟨rfl,fun k g e => ite_eq_right (by rintro rfl; rw [h.1.2.1] at e; contradiction)⟩
  have e : (context f.params (declStill f).shape).map (unknown f.name).binder = context f.params (declStill f).shape := by
    simp only [context,List.map_reverse,(paramTele (h.params K)).kept keep]
  have like : Alike ((paramCtx need 0 [] (f.shape.indices.take f.params)).map (unknown f.name).binder) (context f.params (declStill f).shape) := by
    have := HeadW.like (f := f) (need := need)
    rw [← e]
    unfold Alike at this ⊢
    rw [List.map_map,List.map_map]
    have q := congrArg (List.map (unknown f.name).act) this
    simpa [List.map_map,Function.comp_def,SigMap.binder] using q
  simpa [rowStill,List.map_drop,show (declStill f).params = f.params from rfl] using rowW K h (rows r m) like

/-- The table that was checked. -/
inductive Tabled : Fams → Prop where
  | nil : Tabled {sig := {}}
  | push : Tabled D → DataOK D f need → Tabled (D.push f need)

theorem quietPlain {O : Fams} {f : Decl} {res i g fs} (r : RowW O f res i g fs) : ∀ m ix, Field.child m ix ∈ fs.map Field.still → m ≠ .copied := by
  induction fs generalizing i g with
  | nil => simp
  | cons a fs ih =>
    intro m ix mem
    rcases List.mem_cons.mp mem with e | mem
    · cases a with
      | stored => cases e
      | child => cases e; exact r.1.2
    · exact ih r.2.2.2 m ix mem

theorem Tabled.table {D : Fams} (h : Tabled D) : Declared D.sig ∧ Table D := by
  induction h with
  | nil => exact ⟨.nil,Declared.nil.ready,(fun k f e => by simp [Sig.find,Table.find] at e),rfl⟩
  | @push D f need _ ok ih =>
    obtain ⟨K,T⟩ := ih
    have E := ok.declared K
    refine ⟨E,E.ready,fun k g e r mem m ix c => ?_,T.closed⟩
    by_cases n : (declStill f).name = k
    · have : declStill f = g := by simpa [Fams.push,Sig.find,Table.find,Sig.data,n] using e
      subst this
      obtain ⟨r,rm,rfl⟩ := List.mem_map.mp mem
      have kept := (uniformRow ok.1.2.1 (List.mem_map_of_mem rm)).fields
      have mem' : Field.child m ix ∈ (rowStill r).fields.take f.params ++ (rowStill r).fields.drop f.params := by rwa [List.take_append_drop]
      rcases List.mem_append.mp mem' with x | x
      · rw [kept] at x; obtain ⟨_,_,z⟩ := List.mem_map.mp x; cases z
      · exact quietPlain (ok.2 r rm) m ix (by simpa [rowStill,List.map_drop] using x)
    · refine T.plain k g ?_ r mem m ix c
      simpa [Fams.push,Sig.find,Table.find,Sig.data,List.find?_cons,n] using e

/-! ## The checker of families -/

section
variable {D : Fams} {f : Decl} {need : List Nat}

theorem formedTail {d : Sig} {g : Ctx} {b : Binder} (w : Formed d (b::g)) : Formed d g ∧ TypeOf d g b.ty := by
  cases w with | cons w j => exact ⟨w,_,j⟩

def overKnown (ok : Ready D.sig) : {g : Ctx} → Formed D.sig g → Known D (over g)
  | [],_ => .empty
  | b::g,w => overBind g b ▸ (overKnown ok (formedTail w).1).bind ok b (formedTail w).2

def typeWR (ok : Ready D.sig) {g : Ctx} (w : Formed D.sig g) (a : Expr) : Decidable (TypeW D g a) := typeR ok (overKnown ok w) a

def smallWR (ok : Ready D.sig) {g : Ctx} (w : Formed D.sig g) (a : Expr) : Decidable (SmallW D g a) :=
  match bodyR ok (overKnown ok w) (a := .univ 0) ⟨_,.univ⟩ false a (P := fun _ => True) (fun _ => inferInstance) with
  | .isTrue h => .isTrue ⟨h.1,h.2.elim fun u h => ⟨u,h.1⟩⟩
  | .isFalse bad => .isFalse fun h => bad ⟨h.1,h.2.elim fun u h => ⟨u,h,trivial⟩⟩

def paramsWR (ok : Ready D.sig) (need : List Nat) : (i : Nat) → {g : Ctx} → Formed D.sig g → (as : List Expr) → Decidable (ParamsW D need i g as)
  | _,_,_,[] => .isTrue trivial
  | i,_,w,a::as => both (typeWR ok w a) fun h => paramsWR ok need (i+1) (formedOn w (b := ⟨_,_⟩) h.1) as
def indexWR (ok : Ready D.sig) : {g : Ctx} → Formed D.sig g → (as : List Expr) → Decidable (IndexW D g as)
  | _,_,[] => .isTrue trivial
  | _,w,a::as => both (smallWR ok w a) fun h => indexWR ok (.cons (b := .index _) w h.1) as

theorem ParamsW.formed {i g as} (h : ParamsW D need i g as) (w : Formed D.sig g) : Formed D.sig (paramCtx need i g as) := by
  induction as generalizing i g with
  | nil => exact w
  | cons a as ih => exact ih h.2 (formedOn w (b := ⟨_,_⟩) h.1.1)

theorem ParamsW.opened (K : Declared D.sig) (h : HeadW D f need) : Formed (D.opened f need).sig (paramCtx need 0 [] (f.shape.indices.take f.params)) := by
  have one : Keeps D.sig {} := ⟨rfl,fun _ _ _ => rfl⟩
  have H := h.header K
  have w := K.known.sends (e := (D.opened f need).sig) one (fun _ _ => findNew (f := (declStill f).header) h.1.2.1) fun _ _ h => h
  have grow : ∀ {g : Ctx}, Formed D.sig g → Formed (D.opened f need).sig g := by
    intro g z
    induction z with
    | nil => exact .nil
    | cons _ j ih =>
      have := w.typed H.tidy j
      simp only [SigMap.actUnit,id_eq,SigMap.binderUnit,List.map_id] at this
      exact .cons ih this
  exact grow (h.2.2.2.2.2.1.formed .nil)

def fieldWR (ok : Ready D.sig) {g : Ctx} (w : Formed D.sig g) (f : Decl) (i : Nat) (b : Binder) (ty : TypeOf D.sig g (still b.ty)) : Decidable (FieldW D f i g b) :=
  both (asksR ok w ⟨b.mode,still b.ty⟩ ty) fun asks =>
    -- A successful check with just the context marks also covers the extra
    -- permissions of the family. Do not normalize the field a second time.
    if m : (b.mode == .pass .reuse || b.mode == .pass .ghostReuse) = true then
      .isTrue fun _ _ => (asks m).more (fun _ _ h => h) fun v h => by simp [allowed,h]
    else if h : f.share.isSome = true ∧ b.mode.consumes = true then
      match copyR (d := D.sig) (free := allowed f i g) (typeSN ok w ty) with
      | .isTrue c => .isTrue fun _ _ => c
      | .isFalse c => .isFalse fun a => c (a h.1 h.2)
    else .isTrue fun a b => (h ⟨a,b⟩).elim

instance (k : String) : (a : Field) → Decidable (QuietW k a)
  | .stored _ | .child .. => by unfold QuietW; infer_instance

def rowWR (ok : Ready D.sig) (f : Decl) (result : List Expr) : (i : Nat) → {g : Ctx} → Formed D.sig g → (fs : List Field) → Decidable (RowW D f result i g fs)
  | _,_,w,[] => both inferInstance fun _ => smallWR ok w (.fam f.name result)
  | i,_,w,a::fs => both inferInstance fun _ => both (smallWR ok w (a.binding f.name).ty) fun h =>
      both (fieldWR ok w f i (a.binding f.name) ⟨0,h.1⟩) fun _ => rowWR ok f result (i+1) (formedOn w (b := ⟨_,_⟩) ⟨0,h.1⟩) fs

def headWR (ok : Ready D.sig) (f : Decl) (need : List Nat) : Decidable (HeadW D f need) :=
  letI : Decidable (Fresh D.sig f.name) := by
    unfold Fresh
    letI : Decidable (D.sig.find f.name = none) := decidable_of_iff _ Option.isNone_iff_eq_none
    letI : Decidable (D.sig.hole? f.name = none) := decidable_of_iff _ Option.isNone_iff_eq_none
    infer_instance
  both inferInstance fun _ => both inferInstance fun _ => both inferInstance fun _ =>
    both (match f.share with
      | none => .isTrue (by simp)
      | some s => decidable_of_iff (∀ i ∈ s, i < f.params) (by simp)) fun _ => both inferInstance fun _ =>
    both (paramsWR ok need 0 .nil _) fun ps => indexWR ok (ps.formed .nil) _

def dataR (K : Declared D.sig) (f : Decl) (need : List Nat) : Decidable (DataOK D f need) :=
  both (headWR K.ready f need) fun h => allR (fun r => rowWR (h.header K).ready f r.result f.params (ParamsW.opened K h) _) f.shape.rows
end

#print axioms DataOK.declared
#print axioms Tabled.table
#print axioms dataR
end OneContext
