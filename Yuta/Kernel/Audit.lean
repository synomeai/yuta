import Yuta.Kernel.DataRules
import Yuta.Kernel.ColumnCheck
import Yuta.Kernel.Header

/-! The declarations of a column, checked by the one walk. `Good` says what
each kind of declaration must satisfy, `push_iff` that the checker decides
it, and `Built.declared` that the column then has the metatheory. -/
namespace Yuta.Typing
open Yuta.Term Expr
open Yuta.Metatheory hiding avoids
open YutaUsage (Grant Calls)
open Yuta.Decision.Total (avoids earlier both allR Real Rule require nf reaches StableForm stableOfSettled stableUnique)
open Yuta.Decision.Total.Real

/-! ## Reading a type at one named family and at the unknown one -/

section
variable {d : Sig} {g : Ctx} {k : String}

theorem forget {f : Decl} {t a} (j : Types (d.data f) g t a) : avoids f.name t = true → Types d g t a :=
  forgetData (fun _ _ => id) j

theorem forgetArgs {f : Decl} {seen bs xs} (a : Insts (d.data f) g seen bs xs) (h : earlier f.name xs = true) :
    Insts d g seen bs xs :=
  forgetDataArgs (fun _ _ => id) a h
end

/-- `k` read as the family of which nothing is known. -/
def unknown (k : String) : SigMap := {fam := fun l => if l = k then self else l}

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

theorem actAvoids {k t} (h : avoids k t = true) : (unknown k).act t = t := by
  induction t using Expr.rec (motive_2 := fun xs => (xs.map (avoids k)).all id = true → xs.map (unknown k).act = xs) with
  | nil => rfl
  | cons _ _ l r => simp_all
  | _ => simp_all [SigMap.act,avoids,unknown] <;> grind

theorem Declared.header {d : Sig} {f : Decl} (h : Declared d) (fresh : Fresh d f.name) (le : f.params ≤ f.shape.indices.length)
    (sc : familyScoped f.name f.shape = true) (ps : ParamTypes d [] (f.shape.indices.take f.params))
    (is : IndexTypes d (context f.params f.shape) (f.shape.indices.drop f.params)) : Declared (d.data f.header) := by
  refine .data (f := f.header) h fresh (by simp [uniform,Decl.header,le]) ?_ ps is (by simp [Decl.header])
  simp only [familyScoped,Bool.and_eq_true] at sc ⊢
  exact ⟨sc.1,rfl⟩

section
variable {d : Sig} {f : Decl}

/-- What is typed over the header, without naming the family, is typed over
the older declarations, where the children have an unknown type. -/
theorem Declared.unname (h : Declared d) (fresh : Fresh d f.name) (H : Declared (d.data f.header))
    (ps : ParamTypes d [] (f.shape.indices.take f.params))
    (is : IndexTypes d (context f.params f.shape) (f.shape.indices.drop f.params)) {g t a}
    (j : Types (d.data f.header) g t a) (no : avoids f.name t = true) :
    Types d (g.map (unknown f.name).binder) t ((unknown f.name).act a) := by
  let u : Decl := {f.header with name := self}
  have K := h.known
  have keep : Keeps d (unknown f.name) := ⟨rfl,fun k g e => ite_eq_right (by rintro rfl; rw [fresh.2.1] at e; contradiction)⟩
  have noSelf : d.find self = none := by
    cases e : d.find self with
    | none => rfl
    | some g => exact absurd rfl ((adequate h (T := d.fams) fun _ _ h => h).fams _ _ e).2.1
  have fam : ∀ k g, d.find k = some g → (d.data u).find k = some g := by
    intro k g e
    have ne : self ≠ k := by rintro rfl; rw [noSelf] at e; contradiction
    unfold Sig.find Table.find Sig.data at *
    rw [List.find?_cons,show (u.name == k) = false by simpa [u] using ne]; exact e
  have same := (ParamTypes.kept (Tele.indices f ps is) keep).symm
  have w0 := K.sends keep fam fun _ _ h => h
  have tu : Tidy (d.data u) := by
    refine ⟨fun k c e => h.tidy.consts k c e,fun k g e => ?_⟩
    rcases Table.findCons e with ⟨rfl,rfl⟩ | ⟨_,e⟩
    · have found : (d.data f.header).find f.name = some f.header := by simp [Sig.find,Table.find,Sig.data,Decl.header]
      have := H.tidy.fams f.name f.header found
      refine ⟨this.1,?_⟩
      have z := this.2
      simp only [familyScoped,Bool.and_eq_true] at z ⊢
      refine ⟨⟨?_,z.1.2⟩,rfl⟩
      have := fixedAct keep.closed z.1.1
      rwa [SigMap.onMotive (f := f.header.shape) (f' := u.shape) same,show (unknown f.name).fam f.name = self from ite_eq_left rfl] at this
    · exact h.tidy.fams k g e
  have w : Links nothing (d.data f.header) (d.data u) (unknown f.name) := by
    refine ⟨keep.closed,w0.consts,fun k g e => ?_⟩
    rcases Table.findCons e with ⟨rfl,rfl⟩ | ⟨_,e⟩
    · exact ⟨u,by simp [unknown,Sig.find,Table.find,Sig.data,u,Decl.header],rfl,same,rfl⟩
    · exact w0.families k g e
  have moved := w.typed tu j
  rw [actAvoids no] at moved
  exact forget moved (noForward (by
    unfold Sig.find Table.find Sig.data
    rw [List.find?_cons,show (f.header.name == self) = false by simpa [Decl.header] using fresh.1]; exact noSelf) j)

theorem Declared.unnameArgs (h : Declared d) (fresh : Fresh d f.name) (H : Declared (d.data f.header))
    (ps : ParamTypes d [] (f.shape.indices.take f.params))
    (is : IndexTypes d (context f.params f.shape) (f.shape.indices.drop f.params)) {g seen bs xs}
    (a : Insts (d.data f.header) g seen bs xs) (no : earlier f.name xs = true) :
    Insts d (g.map (unknown f.name).binder) (seen.map (unknown f.name).act) (bs.map (unknown f.name).binder) xs := by
  have keep : Keeps d (unknown f.name) := ⟨rfl,fun k g e => ite_eq_right (by rintro rfl; rw [fresh.2.1] at e; contradiction)⟩
  induction bs generalizing seen xs with
  | nil => cases a; exact .nil
  | cons b bs ih =>
    cases a with
    | cons j r =>
      simp only [earlier,List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at no
      have x := h.unname fresh H ps is j no.1
      rw [SigMap.actSub keep.closed] at x
      have y := ih r no.2
      rw [List.map_cons,actAvoids no.1] at y
      exact .cons x y
end
/-! ## The declarations of a column -/

/-- The older bodies are put in place when a declaration is added. -/
def SigMap.decl (θ : SigMap) (f : Decl) : Decl :=
  {f with shape := ⟨f.shape.indices.map θ.act,f.shape.rows.map θ.row⟩}

/-- What a column is made of, newest first in `List Item`. -/
inductive Item where
  | data (f : Decl)
  | const (s : Slot)
  deriving BEq

def Slot.sight (θ : SigMap) (s : Slot) : Slot :=
  {s with binding := θ.binder s.binding, body := s.body.map θ.act}

def Column.push (c : Column) : Item → Column
  | .data f => {c with sig := c.sig.data (SigMap.decl c.view f)}
  | .const s =>
    let s := s.sight c.view
    ⟨if s.body.isSome then c.sig else c.sig.const s.toConst,s::c.slots⟩

section
variable {c : Column} {g : Ctx}

/-- Check the resolved type at the requested universe (any if omitted).
Usage is still measured on the source expression in the erased position. -/
def TypeOK (c : Column) (g : Ctx) (a : Expr) (level : Option Nat := none) :=
  level.elim (TypeOf c.sig g (c.view.act a)) (fun l => Types c.sig g (c.view.act a) (.univ l)) ∧
  ∃ u, Allow c g false a u

def typeR (v : c.Ready) (w : Formed c.sig g) (a : Expr) : Decidable (TypeOK c g a) :=
  let r := Column.check v w a
  both (match r.sort v.sig w with
      | .yes i j => .isTrue (r.eq ▸ ⟨i,j⟩)
      | .no bad => .isFalse (r.eq ▸ bad))
    fun ty => existsR (r.use (by obtain ⟨_,j⟩ := ty; rw [r.eq]; exact ⟨_,j⟩) false)

def smallR (v : c.Ready) (w : Formed c.sig g) (a : Expr) : Decidable (TypeOK c g a (some 0)) :=
  @decidable_of_iff _ _ (by simp only [TypeOK,Option.elim,exists_and_left])
    (existsR (Column.demand v w a (a := .univ 0) ⟨1,.univ⟩ false))

/-- The types of the parameters may be of any size, those of the indices are small. -/
def IndexOK (c : Column) (level : Option Nat) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => TypeOK c g a level ∧ IndexOK c level (.index (c.view.act a)::g) as

def paramsR (v : c.Ready) {g : Ctx} (w : Formed c.sig g) : (as : List Expr) → Decidable (IndexOK c none g as)
  | [] => .isTrue trivial
  | a::as => both (typeR v w a) fun h => paramsR v (h.1.elim fun _ j => .cons (b := .index _) w j) as
def indexR (v : c.Ready) {g : Ctx} (w : Formed c.sig g) : (as : List Expr) → Decidable (IndexOK c (some 0) g as)
  | [] => .isTrue trivial
  | a::as => both (smallR v w a) fun h => indexR v (.cons (b := .index _) w h.1) as

theorem IndexOK.types {level as} (h : IndexOK c level g as) :
    TeleFor (fun g a => level.elim (TypeOf c.sig g a) (fun l => Types c.sig g a (.univ l)))
      g ((as.map c.view.act).map Binder.index) := by
  induction as generalizing g with
  | nil => trivial
  | cons _ _ ih => exact ⟨h.1.1,ih h.2⟩

/-- A field over the header. The claim of the family is not used for the mode
of the binder, only for what the values may hold. -/
def FieldOK (c : Column) (f : Decl) (i : Nat) (g : Ctx) (b : Binder) :=
  MayShare (Types c.sig) (Yuta.Admission.copies c.sig (fun _ => false) · .normal = true) g (c.view.binder b) ∧
  (f.share.isSome = true → b.mode ≠ .index → ∃ n, Normal (Types c.sig) g (c.view.act b.ty) n ∧ Yuta.Admission.copies c.sig (granted f i) n .normal = true)

/-- A field does not name the family other than as the type of a child. -/
def Quiet (θ : SigMap) (k : String) : Field → Prop
  | .stored b => avoids k (θ.act b.ty) = true
  | .child _ ix => earlier k (ix.map θ.act) = true

def RowOK (c : Column) (f : Decl) (result : List Expr) : Nat → Ctx → List Field → Prop
  | _,g,[] => earlier f.name (result.map c.view.act) = true ∧ TypeOK c g (.fam f.name result) (some 0)
  | i,g,a::fs => Quiet c.view f.name a ∧ TypeOK c g (a.binding f.name).ty (some 0) ∧ FieldOK c f i g (a.binding f.name) ∧
      RowOK c f result (i+1) (c.view.binder (a.binding f.name)::g) fs

def fieldR (v : c.Ready) (w : Formed c.sig g) (f : Decl) (i : Nat) (b : Binder) (ty : TypeOf c.sig g (c.view.act b.ty)) :
    Decidable (FieldOK c f i g b) :=
  both (shareR v.sig w (c.view.binder b) ty) fun _ =>
    if h : f.share.isSome = true ∧ b.mode ≠ .index then
      @decidable_of_iff _ _ ⟨fun e _ _ => e,fun e => e h.1 h.2⟩
        (satisfies (normalR v.sig w ty) fun n => (inferInstance : Decidable (Yuta.Admission.copies c.sig (granted f i) n .normal = true)))
    else .isTrue fun a b => (h ⟨a,b⟩).elim

instance (θ : SigMap) (k : String) : (a : Field) → Decidable (Quiet θ k a)
  | .stored _ | .child .. => by unfold Quiet; infer_instance

def rowR (v : c.Ready) (f : Decl) (result : List Expr) : (i : Nat) → {g : Ctx} → Formed c.sig g →
    (fs : List Field) → Decidable (RowOK c f result i g fs)
  | _,_,w,[] => both inferInstance fun _ => smallR v w (.fam f.name result)
  | i,_,w,a::fs => both inferInstance fun _ => both (smallR v w (a.binding f.name).ty) fun h =>
      both (fieldR v w f i (a.binding f.name) ⟨0,h.1⟩) fun _ =>
      rowR v f result (i+1) (.cons (b := c.view.binder (a.binding f.name)) w h.1) fs

def Column.Fresh (c : Column) (k : String) := k ≠ self ∧ c.sig.find k = none ∧ c.slot? k = none
instance (c : Column) (k : String) : Decidable (c.Fresh k) := by
  unfold Column.Fresh
  letI : Decidable (c.sig.find k = none) := decidable_of_iff _ Option.isNone_iff_eq_none
  letI : Decidable (c.slot? k = none) := decidable_of_iff _ Option.isNone_iff_eq_none
  infer_instance

/-- The column while the fields of `f` are checked. -/
def Column.open (c : Column) (f : Decl) : Column := {c with sig := c.sig.data (SigMap.decl c.view f).header}

/-- The declaration without its constructors. -/
def HeadOK (c : Column) (f : Decl) :=
  c.Fresh f.name ∧ uniform f.params (SigMap.decl c.view f).shape = true ∧ familyScoped f.name (SigMap.decl c.view f).shape = true ∧
  (∀ s, f.share = some s → ∀ i ∈ s, i < f.params) ∧
  IndexOK c none [] (f.shape.indices.take f.params) ∧
  IndexOK c (some 0) (context f.params (SigMap.decl c.view f).shape) (f.shape.indices.drop f.params)

def FamilyOK (c : Column) (f : Decl) := HeadOK c f ∧
  ∀ r ∈ f.shape.rows, RowOK (c.open f) f r.result f.params (context f.params (SigMap.decl c.view f).shape) (r.fields.drop f.params)

/-- With `n` more arguments, `t` is a type whose values can be copied. A hole
that claims so may only be filled by such a term. A visible body answers for
itself, so its constant claims nothing. -/
def everywhere (d : Sig) : Nat → Expr → Bool
  | 0,t => Yuta.Admission.copies d (fun _ => false) t .normal
  | n+1,.lam _ _ _ t => everywhere d n t
  | n,t => claimed d n t

/-- Decide on the existing slot list without constructing a resource frame. -/
theorem Column.reusable_iff {c : Column} {u : Uses} :
    Reusable (resources c []) u ↔ ∀ i : Fin c.slots.length, ∀ ch,
      (u i.val).get ch ≠ 0 → (c.slots.get i).binding.mode.weight.get ch = .many := by
  simp only [Reusable,Absorbs,id_eq,Usage.absorb_channels,resources,List.nil_append,List.getElem?_map]
  constructor
  · exact fun h i => h i.val _ (by simp)
  · intro h i b e
    obtain ⟨a,get,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp get
    exact h ⟨i,l⟩

/-- A body is checked as an argument of the mode that the constant has. With
`index` it consumes nothing, and no term that runs can use the name. -/
def BodyOK (c : Column) (m : Grant) (a t : Expr) :=
  Types c.sig [] (c.view.act t) (c.view.act a) ∧ ∃ u, Allow c [] m.consumes t u ∧ (m.consumes = true → Reusable (resources c []) u)

/-- A constant names a closed term that is made afresh at each mention, so its
mode does not ask whether values of its type can be copied. -/
def ConstOK (c : Column) (s : Slot) :=
  c.Fresh s.name ∧ fixedAt 0 (c.view.act s.binding.ty) = true ∧ TypeOK c [] s.binding.ty ∧
  (∀ n, s.share = some n → ∃ a, Normal (Types c.sig) [] (c.view.act s.binding.ty) a ∧ former n a = true) ∧
  ∀ t, s.body = some t → BodyOK c s.binding.mode s.binding.ty t ∧ s.share = none

def ItemOK (c : Column) : Item → Prop
  | .data f => FamilyOK c f
  | .const s => ConstOK c s

end

/-- Newest first. -/
inductive Built : Column → Prop where
  | nil : Built {}
  | push {c i} : Built c → ItemOK c i → Built (c.push i)

/-- How a column was made, newest first. The older columns are still there. -/
inductive History : Column → Type where
  | nil : History {}
  | push (h : History c) (i : Item) (ok : ItemOK c i) : History (c.push i)

theorem History.built {c} : History c → Built c
  | .nil => .nil
  | .push h _ ok => .push h.built ok

section
variable {c : Column} {g : Ctx}

/-! ## The column gets the metatheory -/

theorem Column.Fresh.old {k} (v : c.Ready) (h : c.Fresh k) : Yuta.Typing.Fresh c.sig k := ⟨h.1,h.2.1,v.rest k h.2.2⟩

theorem Column.Ready.into {d : Sig} (v : c.Ready) (D : Declared c.sig) (E : Declared d)
    (fam : ∀ k f, c.sig.find k = some f → d.find k = some f) (hole : ∀ k, d.hole? k = c.sig.hole? k) :
    Column.Ready ⟨d,c.slots⟩ := by
  have one : Keeps c.sig {} := ⟨rfl,fun _ _ _ => rfl⟩
  have w := D.known.sends one fam fun k _ h => (hole k).trans h
  refine ⟨E.ready,fun k s h => ?_,fun k h => (hole k).trans (v.rest k h)⟩
  obtain ⟨a,b⟩ := v.slots k s h
  refine ⟨a.sent w E.tidy one,?_⟩
  unfold Slot.Fits at b ⊢
  split at b
  · have := w.typed E.tidy b
    rwa [SigMap.actUnit] at this
  · exact (hole _).trans b

theorem findNew {d : Sig} {f : Decl} {k g} (fresh : d.find f.name = none) (h : d.find k = some g) : (d.data f).find k = some g := by
  have : f.name ≠ k := by rintro rfl; rw [fresh] at h; cases h
  unfold Sig.find Table.find Sig.data at *
  rw [List.find?_cons,show (f.name == k) = false by simpa using this]; exact h

section
variable {f : Decl} (D : Declared c.sig) (v : c.Ready) (h : HeadOK c f)
include h

theorem HeadOK.params : ParamTypes c.sig [] ((SigMap.decl c.view f).shape.indices.take f.params) := by
  simp only [SigMap.decl,← List.map_take]
  exact h.2.2.2.2.1.types
theorem HeadOK.indices : IndexTypes c.sig (context f.params (SigMap.decl c.view f).shape)
    ((SigMap.decl c.view f).shape.indices.drop f.params) := by
  simp only [SigMap.decl,← List.map_drop]
  exact h.2.2.2.2.2.types
include D v
theorem HeadOK.header : Declared (c.open f).sig :=
  Declared.header (f := SigMap.decl c.view f) D (h.1.old v) (uniformLength h.2.1) h.2.2.1 h.params h.indices
theorem HeadOK.opened : (c.open f).Ready :=
  v.into D (h.header D v) (fun _ _ => findNew (h.1.old v).2.1) fun _ => rfl

theorem rowTypesOf {res i g fs} (r : RowOK (c.open f) f res i g fs) :
    RowTypes c.sig (SigMap.decl c.view f).shape.indices (res.map c.view.act) (g.map (unknown f.name).binder) (fs.map c.view.field) := by
  have H := h.header D v
  have fresh := h.1.old v
  have find : (c.open f).sig.find f.name = some (SigMap.decl c.view f).header := by
    simp [Column.open,Sig.find,Table.find,Sig.data,Decl.header,SigMap.decl]
  have back : ∀ {g xs}, Types (c.open f).sig g (c.view.act (.fam f.name xs)) (.univ 0) → earlier f.name (xs.map c.view.act) = true →
      Insts c.sig (g.map (unknown f.name).binder) [] ((SigMap.decl c.view f).shape.indices.map Binder.index) (xs.map c.view.act) := by
    intro g xs j no
    rw [SigMap.act] at j
    have a := D.unnameArgs (f := SigMap.decl c.view f) fresh H h.params h.indices (j.args find) no
    have keep : Keeps c.sig (unknown f.name) := ⟨rfl,fun k g e => ite_eq_right (by rintro rfl; rw [fresh.2.1] at e; contradiction)⟩
    have tele := Tele.indices (SigMap.decl c.view f) h.params h.indices
    rw [show ((SigMap.decl c.view f).header.shape.indices.map Binder.index).map (unknown (SigMap.decl c.view f).name).binder = _ from tele.kept keep] at a
    exact a
  induction fs generalizing i g with
  | nil => exact back r.2.1 r.1
  | cons a fs ih =>
    obtain ⟨q,⟨j,_⟩,_,rest⟩ := r
    have tail := ih rest
    cases a with
    | stored b =>
      have x := D.unname (f := SigMap.decl c.view f) fresh H h.params h.indices j q
      rw [SigMap.act] at x
      refine ⟨x,?_⟩
      have e : (unknown f.name).binder (c.view.binder b) = c.view.binder b := by
        simp only [SigMap.binder,actAvoids (show avoids f.name (c.view.act b.ty) = true from q)]
      rw [List.map_cons,show (c.open f).view = c.view from rfl,show (Field.stored b).binding f.name = b from rfl,e] at tail
      exact tail
    | child m ix =>
      refine ⟨back j q,?_⟩
      have e : (unknown f.name).binder (c.view.binder ((Field.child m ix).binding f.name)) = ⟨m,.fam self (ix.map c.view.act)⟩ := by
        have z : (ix.map c.view.act).map (unknown f.name).act = ix.map c.view.act := by
          refine (List.map_congr_left fun x m => ?_).trans (List.map_id _)
          exact actAvoids (List.all_eq_true.mp (show ((ix.map c.view.act).map (avoids f.name)).all id = true from q) _ (List.mem_map_of_mem m))
        simp only [Field.binding,SigMap.binder,SigMap.act]
        rw [show (ix.map c.view.act).map (unknown f.name).act = _ from z]
        exact congrArg (fun k => Binder.mk m (.fam k _)) (show (unknown f.name).fam f.name = self from ite_eq_left rfl)
      rw [List.map_cons,show (c.open f).view = c.view from rfl,e] at tail
      exact tail

end

section
variable {f : Decl} (D : Declared c.sig) (v : c.Ready) (h : FamilyOK c f)
include D v h

theorem FamilyOK.declared : Declared (c.push (.data f)).sig := by
  obtain ⟨h,rows⟩ := h
  refine .data D (h.1.old v) h.2.1 h.2.2.1 h.params h.indices fun row mem => ?_
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp mem
  have := rowTypesOf D v h (rows r m)
  have keep : Keeps c.sig (unknown f.name) := ⟨rfl,fun k g e => ite_eq_right (by rintro rfl; rw [(h.1.old v).2.1] at e; contradiction)⟩
  have e : (context f.params (SigMap.decl c.view f).shape).map (unknown f.name).binder = context f.params (SigMap.decl c.view f).shape := by
    simp only [context,List.map_reverse,Tele.kept h.params keep]
  rw [e] at this
  simpa [SigMap.row,List.map_drop,show (SigMap.decl c.view f).params = f.params from rfl] using this

theorem FamilyOK.ready : (c.push (.data f)).Ready :=
  v.into D (h.declared D v) (fun _ _ => findNew (h.1.1.old v).2.1) fun _ => rfl
end

section
variable {s : Slot} (D : Declared c.sig) (v : c.Ready) (h : ConstOK c s)
include D v h

theorem ConstOK.declared : Declared (c.push (.const s)).sig := by
  simp only [Column.push]
  split
  · exact D
  · obtain ⟨_,ty⟩ := h.2.2.1.1
    exact .const D (h.1.old v) h.2.1 ty

theorem ConstOK.ready : (c.push (.const s)).Ready := by
  have E := h.declared D v
  obtain ⟨fresh,_,ty,_,body⟩ := h
  have old := fresh.old v
  have slot : ∀ k, (c.push (.const s)).slot? k = if s.name = k then some (s.sight c.view) else c.slot? k := by
    intro k
    simp only [Column.slot?,Column.push,List.find?_cons]
    by_cases e : s.name = k
    · simp [e,Slot.sight]
    · simp [e,Slot.sight,beq_eq_false_iff_ne.mpr e]
  cases b : s.body with
  | some t =>
    have sig : (c.push (.const s)).sig = c.sig := by simp [Column.push,Slot.sight,b]
    refine ⟨sig ▸ v.sig,fun k a e => ?_,fun k e => ?_⟩
    · rw [slot] at e
      rw [sig]
      split at e
      · cases e
        refine ⟨ty.1,?_⟩
        simp only [Slot.Fits,Slot.sight,b,Option.map_some]
        exact (body t b).1.1
      · exact v.slots k a e
    · rw [slot] at e
      rw [sig]
      split at e
      · cases e
      · exact v.rest k e
  | none =>
    have sig : (c.push (.const s)).sig = c.sig.const (s.sight c.view).toConst := by simp [Column.push,Slot.sight,b]
    rw [sig] at E
    have hole : ∀ k, (c.sig.const (s.sight c.view).toConst).hole? k = if s.name = k then some (s.sight c.view).toConst else c.sig.hole? k := by
      intro k
      simp only [Sig.hole?,Sig.const,List.find?_cons]
      by_cases e : s.name = k
      · simp [e,Slot.sight]
      · simp [e,Slot.sight,beq_eq_false_iff_ne.mpr e]
    have one : Keeps c.sig {} := ⟨rfl,fun _ _ _ => rfl⟩
    have w := D.known.sends (e := c.sig.const (s.sight c.view).toConst) one (fun _ _ h => h) fun k a h => by
      rw [hole,ite_eq_right]; exact h
      rintro rfl; rw [old.2.2] at h; contradiction
    refine ⟨sig ▸ E.ready,fun k a e => ?_,fun k e => ?_⟩
    · rw [slot] at e
      rw [sig]
      split at e
      · rename_i n
        cases e
        refine ⟨TypeOf.sent (g := []) w E.tidy one ty.1,?_⟩
        have : (s.sight c.view).body = none := by simp [Slot.sight,b]
        unfold Slot.Fits
        rw [this]
        exact (hole s.name).trans (ite_eq_left rfl)
      · rename_i n
        obtain ⟨x,y⟩ := v.slots k a e
        refine ⟨x.sent (g := []) w E.tidy one,?_⟩
        have name : a.name = k := by unfold Column.slot? at e; have := List.find?_some e; exact eq_of_beq this
        unfold Slot.Fits at y ⊢
        split at y
        · have := w.typed E.tidy y
          rwa [SigMap.actUnit] at this
        · rw [hole,ite_eq_right (by rw [name]; exact n)]; exact y
    · rw [slot] at e
      rw [sig,hole]
      split at e
      · cases e
      · rename_i n; rw [ite_eq_right n]; exact v.rest k e
end

theorem emptyReady : Column.Ready {} :=
  ⟨Declared.nil.ready,by simp [Column.slot?],by simp [Sig.hole?]⟩

theorem Built.declared {c} (h : Built c) : Declared c.sig ∧ c.Ready := by
  induction h with
  | nil => exact ⟨.nil,emptyReady⟩
  | @push c i _ ok ih =>
    cases i with
    | data f => exact ⟨FamilyOK.declared ih.1 ih.2 ok,FamilyOK.ready ih.1 ih.2 ok⟩
    | const s => exact ⟨ConstOK.declared ih.1 ih.2 ok,ConstOK.ready ih.1 ih.2 ok⟩

/-! ## The checker -/

theorem Tele.formed {d g bs} (w : Formed d g) (h : Tele d g bs) : Formed d (bs.reverse ++ g) := by
  induction bs generalizing g with
  | nil => exact w
  | cons b bs ih =>
    obtain ⟨⟨_,j⟩,r⟩ := h
    simpa using ih (.cons w j) r

theorem IndexOK.formed {f : Decl} (h : IndexOK c none [] (f.shape.indices.take f.params)) :
    Formed c.sig (context f.params (SigMap.decl c.view f).shape) := by
  have := Tele.formed .nil h.types
  simpa [context,SigMap.decl,List.map_take] using this

theorem HeadOK.formed {f : Decl} (D : Declared c.sig) (v : c.Ready) (h : HeadOK c f) :
    Formed (c.open f).sig (context f.params (SigMap.decl c.view f).shape) := by
  have one : Keeps c.sig {} := ⟨rfl,fun _ _ _ => rfl⟩
  have H := h.header D v
  have w := D.known.sends (e := (c.open f).sig) one (fun _ _ => findNew (h.1.old v).2.1) fun _ _ h => h
  have := (Tele.sent w H.tidy one h.params).1.formed .nil
  simpa [context] using this

def headDec (v : c.Ready) (f : Decl) : Decidable (HeadOK c f) :=
  both inferInstance fun _ => both inferInstance fun _ => both inferInstance fun _ =>
    both (match f.share with
      | none => .isTrue (by simp)
      | some s => decidable_of_iff (∀ i ∈ s, i < f.params) (by simp)) fun _ =>
    both (paramsR v .nil _) fun ps => indexR v ps.formed _

def familyR (D : Declared c.sig) (v : c.Ready) (f : Decl) : Decidable (FamilyOK c f) :=
  both (headDec v f) fun h => allR (fun r => rowR (h.opened D v) f r.result f.params (h.formed D v) _) f.shape.rows

/-- What is asked of the normal form of a term that is typed. -/
def onNormal {t : Expr} (sn : SN t) (P : Expr → Prop) (p : ∀ x, Decidable (P x)) :
    Decidable (∃ a, Star t a ∧ StableForm a ∧ P a) := by
  obtain ⟨r,s⟩ := reaches sn
  exact match p (nf t sn) with
    | .isTrue h => .isTrue ⟨_,r,stableOfSettled s,h⟩
    | .isFalse bad => .isFalse fun ⟨a,q,n,h⟩ => bad (stableUnique (r.join.symm.trans q.join) (stableOfSettled s) n ▸ h)

def bodyR (v : c.Ready) {m : Grant} {a : Expr} (ty : TypeOf c.sig [] (c.view.act a)) (t : Expr) : Decidable (BodyOK c m a t) :=
  @decidable_of_iff _ _ (by simp only [BodyOK,and_assoc,exists_and_left])
    (satisfies (Column.demand v .nil t ty m.consumes)
      (test := fun u => m.consumes = true → Reusable (resources c []) u) fun _ => by rw [Column.reusable_iff]; infer_instance)

def option {α : Type} (o : Option α) {P : α → Prop} (p : ∀ x, Decidable (P x)) : Decidable (∀ x, o = some x → P x) :=
  match o with
  | none => .isTrue (by simp)
  | some x => @decidable_of_iff _ (P x) (by simp) (p x)

def constR (v : c.Ready) (s : Slot) : Decidable (ConstOK c s) :=
  both inferInstance fun _ => both inferInstance fun _ => both (typeR v .nil _) fun ty =>
  both (option _ fun _ => satisfies (normalR v.sig .nil ty.1) fun _ => inferInstance) fun _ =>
  option _ fun t => both (bodyR v ty.1 t) fun _ => inferInstance

def itemR (D : Declared c.sig) (v : c.Ready) : (i : Item) → Decidable (ItemOK c i)
  | .data f => familyR D v f
  | .const s => constR v s

/-! ## A term in a context -/

/-- The context with the visible bodies in place. -/
def Column.ctx (c : Column) (g : Ctx) : Ctx := g.map c.view.binder

def FrameOK (c : Column) : Ctx → Prop
  | [] => True
  | b::g => FrameOK c g ∧ TypeOK c (c.ctx g) b.ty ∧
      MayShare (Types c.sig) (Yuta.Admission.copies c.sig (fun _ => false) · .normal = true) (c.ctx g) (c.view.binder b)

theorem FrameOK.formed {g} (h : FrameOK c g) : Formed c.sig (c.ctx g) := by
  induction g with
  | nil => exact .nil
  | cons b g ih => obtain ⟨f,⟨⟨_,j⟩,_⟩,_⟩ := h; exact .cons (ih f) j

def frameR (v : c.Ready) : (g : Ctx) → Decidable (FrameOK c g)
  | [] => .isTrue trivial
  | b::g => both (frameR v g) fun f => both (typeR v f.formed b.ty) fun ty => shareR v.sig f.formed (c.view.binder b) ty.1

/-- A column that was checked. The evidence is erased when it runs. -/
abbrev Checked := {c : Column // Built c}

def Checked.push (p : Checked) (i : Item) : Option Checked :=
  match itemR p.2.declared.1 p.2.declared.2 i with
  | .isTrue h => some ⟨p.1.push i,.push p.2 h⟩
  | .isFalse _ => none

theorem push_iff (p : Checked) (i : Item) : (p.push i).isSome = true ↔ ItemOK p.1 i := by
  unfold Checked.push; split <;> simp_all

/-- Oldest first. -/
def acceptAll (is : List Item) : Option Checked := is.foldlM Checked.push ⟨{},.nil⟩

theorem Built.strong {c : Column} (h : Built c) {g t a} (w : Formed c.sig g) (j : Types c.sig g (c.view.act t) a) :
    SN (c.view.act t) := h.declared.2.sig.strong w j

#print axioms push_iff
#print axioms Built.strong
end
end Yuta.Typing
