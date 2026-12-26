import Yuta.Kernel.Parameters.Infer
import Yuta.Kernel.M1.FamilyAudit

/-! The declarations of a column, checked by the one walk. `Good` says what
each kind of declaration must satisfy, `push_iff` that the checker decides
it, and `Built.declared` that the column then has the metatheory. -/
namespace Param
open UK2 Expr
open UK3 hiding avoids
open YutaUsage (Mode Calls)
open M1.Total (avoids earlier both allR Real Rule require nf reaches StableForm stableOfSettled stableUnique)
open M1.Total.Real

/-! ## Reading a type at one named family and at the unknown one -/

section
variable {d : Sig} {g : Ctx} {k : String}

theorem noForward (fresh : d.find k = none) {t a} (j : Types d g t a) : avoids k t = true := by
  have ne : ∀ {l f}, d.find l = some f → (k != l) = true := by
    intro l f h; apply bne_iff_ne.mpr; rintro rfl; rw [fresh] at h; contradiction
  induction j using Types.rec
    (motive_2 := fun _ _ _ xs _ => earlier k xs = true)
    (motive_3 := fun _ _ _ _ _ _ cs _ => ∀ z ∈ cs, avoids k z.2.2 = true) with
  | fam h _ r | intro h _ _ r => simpa [earlier,avoids,ne h] using r
  | elim h routes arms _ _ _ _ _ _ x m w =>
    rw [avoids,ne h,m,x]
    simp only [Bool.true_and,Bool.and_true,List.all_eq_true,List.mem_map,id_eq,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    intro b mem
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
    exact w _ (List.mem_of_getElem? (zipAt (i := i) (List.getElem?_eq_getElem (by simp; omega))
      (zipAt (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem lt))))
  | branch _ _ _ _ a b =>
    rename_i z h
    rcases List.mem_cons.mp h with rfl | h
    · exact a
    · exact b z h
  | empty => rename_i h; cases h
  | _ => simp_all only [earlier,avoids,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,Bool.and_eq_true] <;> grind

/-- A family that a term does not name can be taken away. -/
theorem forget {f : Decl} {t a} (j : Types (d.data f) g t a) : avoids f.name t = true → Types d g t a := by
  have back : ∀ {l h}, (d.data f).find l = some h → (f.name != l) = true → d.find l = some h := by
    intro l h e ne
    rcases Table.findCons e with ⟨rfl,_⟩ | ⟨_,h⟩
    · simp at ne
    · exact h
  induction j using Types.rec
    (motive_2 := fun g seen bs xs _ => earlier f.name xs = true → Insts d g seen bs xs)
    (motive_3 := fun g n Ps l ps m cs _ => (∀ z ∈ cs, avoids f.name z.2.2 = true) → Arms d g n Ps l ps m cs) with
  | var h => exact fun _ => .var h
  | global h => exact fun _ => .global h
  | univ => exact fun _ => .univ
  | pi _ _ l r | sigma _ _ l r | lam _ _ l r =>
    simp only [avoids,Bool.and_eq_true]
    rintro ⟨u,v⟩
    first | exact .pi (l u) (r v) | exact .sigma (l u) (r v) | exact .lam (l u) (r v)
  | app _ v _ l r =>
    simp only [avoids,Bool.and_eq_true]
    rintro ⟨a,b⟩
    exact .app (l a) v (r (by simp [earlier,b]))
  | pack _ v _ l r =>
    simp only [avoids,Bool.and_eq_true]
    rintro ⟨⟨a,b⟩,c⟩
    exact .pack (l a) v (r (by simp [earlier,b,c]))
  | split _ v _ _ x m e =>
    simp only [avoids,Bool.and_eq_true]
    rintro ⟨⟨a,b⟩,c⟩
    exact .split (x a) v (m b) (e c)
  | fam h _ r =>
    simp only [avoids,Bool.and_eq_true]
    exact fun z => .fam (back h z.1) (r z.2)
  | intro h i _ r =>
    simp only [avoids,Bool.and_eq_true]
    exact fun z => .intro (back h z.1) i (r z.2)
  | elim h l r _ v len i _ _ x m a =>
    simp only [avoids,Bool.and_eq_true]
    rintro ⟨⟨⟨n,p⟩,q⟩,z⟩
    refine .elim (back h n) l r (x z) v len i (m p) (a ?_)
    intro y mem
    exact List.all_eq_true.mp q _ (List.mem_map_of_mem (List.of_mem_zip (List.of_mem_zip mem).2).2)
  | conv _ v r => exact fun h => .conv (r h) v
  | nil => exact .nil
  | cons _ _ l r =>
    rename_i h
    simp only [earlier,List.map_cons,List.all_cons,Bool.and_eq_true,id_eq] at *
    exact .cons (l h.1) (r h.2)
  | empty => exact .empty
  | branch h i _ _ l r =>
    rename_i z
    exact .branch h i (l (z _ (List.mem_cons_self ..))) (r fun _ m => z _ (List.mem_cons_of_mem _ m))

theorem forgetArgs {f : Decl} {seen bs xs} (a : Insts (d.data f) g seen bs xs) (h : earlier f.name xs = true) :
    Insts d g seen bs xs := by
  induction bs generalizing seen xs with
  | nil => cases a; exact .nil
  | cons _ _ ih =>
    cases a with
    | cons j r =>
      simp only [earlier,List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at h
      exact .cons (forget j h.1) (ih r h.2)
end

/-- The family without its constructors, while its own fields are checked. -/
def Decl.header (f : Decl) : Decl := {f with shape := ⟨f.shape.indices,[]⟩}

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

theorem Tele.kept {d θ g bs} (h : Tele d g bs) (k : Keeps d θ) : bs.map θ.binder = bs := by
  induction bs generalizing g with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons,h.1.bound k,ih h.2]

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
  have same : f.shape.indices = f.shape.indices.map (unknown f.name).act := by
    have tele : Tele d [] (f.shape.indices.map Binder.index) := by
      rw [← List.take_append_drop f.params f.shape.indices,List.map_append]
      exact (paramTele ps).append (by simpa [context] using indexTele is)
    have := tele.kept keep
    rw [List.map_map] at this
    exact indexInj (by rw [List.map_map]; exact this.symm)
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
  have w : Sends (d.data f.header) (d.data u) (unknown f.name) := by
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

/-- A type may be formed and charged nothing. -/
def TypeOK (c : Column) (g : Ctx) (a : Expr) := TypeOf c.sig g (c.view.act a) ∧ ∃ u, Allow c g false a u
def SmallOK (c : Column) (g : Ctx) (a : Expr) := Types c.sig g (c.view.act a) (.univ 0) ∧ ∃ u, Allow c g false a u

def existsUse {t a} (w : Walk c g t) (j : Types c.sig g w.out a) : Decidable (∃ u, Allow c g false t u) :=
  existsR (w.use ⟨_,j⟩ false)

def typeR (v : c.Ready) (w : Formed c.sig g) (a : Expr) : Decidable (TypeOK c g a) :=
  let r := walk v w a
  both (match r.sort v.sig w with
      | .yes i j => .isTrue (r.eq ▸ ⟨i,j⟩)
      | .no bad => .isFalse (r.eq ▸ bad))
    fun ty => existsR (r.use (by obtain ⟨_,j⟩ := ty; rw [r.eq]; exact ⟨_,j⟩) false)

def smallR (v : c.Ready) (w : Formed c.sig g) (a : Expr) : Decidable (SmallOK c g a) :=
  let r := walk v w a
  both (match against v.sig w ⟨1,.univ⟩ r.ans with
      | .isTrue j => .isTrue (r.eq ▸ j)
      | .isFalse bad => .isFalse (r.eq ▸ bad))
    fun j => existsR (r.use (by rw [r.eq]; exact ⟨_,j⟩) false)

/-- The types of the parameters may be of any size, those of the indices are small. -/
def ParamsOK (c : Column) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => TypeOK c g a ∧ ParamsOK c (.index (c.view.act a)::g) as
def IndexOK (c : Column) : Ctx → List Expr → Prop
  | _,[] => True
  | g,a::as => SmallOK c g a ∧ IndexOK c (.index (c.view.act a)::g) as

def paramsR (v : c.Ready) {g : Ctx} (w : Formed c.sig g) : (as : List Expr) → Decidable (ParamsOK c g as)
  | [] => .isTrue trivial
  | a::as => both (typeR v w a) fun h => paramsR v (h.1.elim fun _ j => .cons (b := .index _) w j) as
def indexR (v : c.Ready) {g : Ctx} (w : Formed c.sig g) : (as : List Expr) → Decidable (IndexOK c g as)
  | [] => .isTrue trivial
  | a::as => both (smallR v w a) fun h => indexR v (.cons (b := .index _) w h.1) as

theorem ParamsOK.types {as} (h : ParamsOK c g as) : ParamTypes c.sig g (as.map c.view.act) := by
  induction as generalizing g with
  | nil => trivial
  | cons _ _ ih => exact ⟨h.1.1,ih h.2⟩
theorem IndexOK.types {as} (h : IndexOK c g as) : IndexTypes c.sig g (as.map c.view.act) := by
  induction as generalizing g with
  | nil => trivial
  | cons _ _ ih => exact ⟨h.1.1,ih h.2⟩

/-- Under `i` binders, parameter `j` is variable `i-1-j`. A family that claims
`share = some S` assumes this much of its parameters. -/
def granted (f : Decl) (i v : Nat) : Bool :=
  v < i && i-1-v < f.params && (f.share.getD []).contains (i-1-v)

/-- A field over the header. The claim of the family is not used for the mode
of the binder, only for what the values may hold. -/
def FieldOK (c : Column) (f : Decl) (i : Nat) (g : Ctx) (b : Binder) :=
  MayShare c.sig g (c.view.binder b) ∧
  (f.share.isSome = true → b.mode ≠ .index → ∃ n, Normal c.sig g (c.view.act b.ty) n ∧ copies c.sig (granted f i) n = true)

/-- A field does not name the family other than as the type of a child. -/
def Quiet (θ : SigMap) (k : String) : Field → Prop
  | .stored b => avoids k (θ.act b.ty) = true
  | .child _ ix => earlier k (ix.map θ.act) = true

def RowOK (c : Column) (f : Decl) (result : List Expr) : Nat → Ctx → List Field → Prop
  | _,g,[] => earlier f.name (result.map c.view.act) = true ∧ SmallOK c g (.fam f.name result)
  | i,g,a::fs => Quiet c.view f.name a ∧ SmallOK c g (a.binding f.name).ty ∧ FieldOK c f i g (a.binding f.name) ∧
      RowOK c f result (i+1) (c.view.binder (a.binding f.name)::g) fs

def fieldR (v : c.Ready) (w : Formed c.sig g) (f : Decl) (i : Nat) (b : Binder) (ty : TypeOf c.sig g (c.view.act b.ty)) :
    Decidable (FieldOK c f i g b) :=
  both (shareR v.sig w (c.view.binder b) ty) fun _ =>
    if h : f.share.isSome = true ∧ b.mode ≠ .index then
      @decidable_of_iff _ _ ⟨fun e _ _ => e,fun e => e h.1 h.2⟩
        (satisfies (normalR v.sig w ty) fun n => (inferInstance : Decidable (copies c.sig (granted f i) n = true)))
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
  ParamsOK c [] (f.shape.indices.take f.params) ∧
  IndexOK c (context f.params (SigMap.decl c.view f).shape) (f.shape.indices.drop f.params)

def FamilyOK (c : Column) (f : Decl) := HeadOK c f ∧
  ∀ r ∈ f.shape.rows, RowOK (c.open f) f r.result f.params (context f.params (SigMap.decl c.view f).shape) (r.fields.drop f.params)

/-- With `n` more arguments, `t` is a type whose values can be copied. A hole
that claims so may only be filled by such a term. A visible body answers for
itself, so its constant claims nothing. -/
def everywhere (d : Sig) : Nat → Expr → Bool
  | 0,t => copies d (fun _ => false) t
  | n+1,.lam _ _ _ t => everywhere d n t
  | n,t => claimed d n t

/-- The constants that a body may use: those that can be used any number of times. -/
def Captures (c : Column) (u : Uses) :=
  ∀ i : Fin c.slots.length, (u i.val).get 0 ≠ 0 →
    (c.slots.get i).binding.mode.weight.get 0 = .many ∧ YutaUsage.Fits (c.slots.get i).binding.mode (u i.val)

/-- A body is checked as an argument of the mode that the constant has. With
`index` it consumes nothing, and no term that runs can use the name. -/
def BodyOK (c : Column) (m : Mode) (a t : Expr) :=
  Types c.sig [] (c.view.act t) (c.view.act a) ∧ ∃ u, Allow c [] m.consumes t u ∧ (m.consumes = true → Captures c u)

/-- A constant names a closed term that is made afresh at each mention, so its
mode does not ask whether values of its type can be copied. -/
def ConstOK (c : Column) (s : Slot) :=
  c.Fresh s.name ∧ fixedAt 0 (c.view.act s.binding.ty) = true ∧ TypeOK c [] s.binding.ty ∧
  (∀ n, s.share = some n → ∃ a, Normal c.sig [] (c.view.act s.binding.ty) a ∧ former n a = true) ∧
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

theorem Column.Fresh.old {k} (v : c.Ready) (h : c.Fresh k) : Param.Fresh c.sig k := ⟨h.1,h.2.1,v.rest k h.2.2⟩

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
include D v h

theorem HeadOK.params : ParamTypes c.sig [] ((SigMap.decl c.view f).shape.indices.take f.params) := by
  have := h.2.2.2.2.1.types
  simpa [SigMap.decl,List.map_take] using this
theorem HeadOK.indices : IndexTypes c.sig (context f.params (SigMap.decl c.view f).shape)
    ((SigMap.decl c.view f).shape.indices.drop f.params) := by
  have := h.2.2.2.2.2.types
  simpa [SigMap.decl,List.map_drop] using this
theorem HeadOK.header : Declared (c.open f).sig :=
  Declared.header (f := SigMap.decl c.view f) D (h.1.old v) (uniformLength h.2.1) h.2.2.1 (h.params D v) (h.indices D v)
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
    have a := D.unnameArgs (f := SigMap.decl c.view f) fresh H (h.params D v) (h.indices D v) (j.args find) no
    have keep : Keeps c.sig (unknown f.name) := ⟨rfl,fun k g e => ite_eq_right (by rintro rfl; rw [fresh.2.1] at e; contradiction)⟩
    have tele : Tele c.sig [] ((SigMap.decl c.view f).shape.indices.map Binder.index) := by
      rw [← List.take_append_drop f.params (SigMap.decl c.view f).shape.indices,List.map_append]
      exact (paramTele (h.params D v)).append (by simpa [context] using indexTele (h.indices D v))
    rw [show ((SigMap.decl c.view f).header.shape.indices.map Binder.index).map (unknown (SigMap.decl c.view f).name).binder = _ from tele.kept keep] at a
    exact a
  induction fs generalizing i g with
  | nil => exact back r.2.1 r.1
  | cons a fs ih =>
    obtain ⟨q,⟨j,_⟩,_,rest⟩ := r
    have tail := ih rest
    cases a with
    | stored b =>
      have x := D.unname (f := SigMap.decl c.view f) fresh H (h.params D v) (h.indices D v) j q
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
  refine .data D (h.1.old v) h.2.1 h.2.2.1 (h.params D v) (h.indices D v) fun row mem => ?_
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp mem
  have := rowTypesOf D v h (rows r m)
  have keep : Keeps c.sig (unknown f.name) := ⟨rfl,fun k g e => ite_eq_right (by rintro rfl; rw [(h.1.old v).2.1] at e; contradiction)⟩
  have e : (context f.params (SigMap.decl c.view f).shape).map (unknown f.name).binder = context f.params (SigMap.decl c.view f).shape := by
    simp only [context,List.map_reverse,(paramTele (h.params D v)).kept keep]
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

theorem ParamsOK.formed {f : Decl} (h : ParamsOK c [] (f.shape.indices.take f.params)) :
    Formed c.sig (context f.params (SigMap.decl c.view f).shape) := by
  have := (paramTele h.types).formed .nil
  simpa [context,SigMap.decl,List.map_take] using this

theorem HeadOK.formed {f : Decl} (D : Declared c.sig) (v : c.Ready) (h : HeadOK c f) :
    Formed (c.open f).sig (context f.params (SigMap.decl c.view f).shape) := by
  have one : Keeps c.sig {} := ⟨rfl,fun _ _ _ => rfl⟩
  have H := h.header D v
  have w := D.known.sends (e := (c.open f).sig) one (fun _ _ => findNew (h.1.old v).2.1) fun _ _ h => h
  have := ((paramTele (h.params D v)).sent w H.tidy one).1.formed .nil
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

def bodyR (v : c.Ready) {m : Mode} {a : Expr} (ty : TypeOf c.sig [] (c.view.act a)) (t : Expr) : Decidable (BodyOK c m a t) :=
  let r := walk v .nil t
  both (match against v.sig .nil ty r.ans with
      | .isTrue j => .isTrue (r.eq ▸ j)
      | .isFalse bad => .isFalse (r.eq ▸ bad))
    fun j => satisfies (r.use (by rw [r.eq]; exact ⟨_,j⟩) _) fun u => by unfold Captures; infer_instance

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
  | b::g => FrameOK c g ∧ TypeOK c (c.ctx g) b.ty ∧ MayShare c.sig (c.ctx g) (c.view.binder b)

theorem FrameOK.formed {g} (h : FrameOK c g) : Formed c.sig (c.ctx g) := by
  induction g with
  | nil => exact .nil
  | cons b g ih => obtain ⟨f,⟨⟨_,j⟩,_⟩,_⟩ := h; exact .cons (ih f) j

def RequestOK (c : Column) (q : Request) (t : Expr) :=
  FrameOK c q.ctx ∧ TypeOK c (c.ctx q.ctx) q.expected ∧
  Types c.sig (c.ctx q.ctx) (c.view.act t) (c.view.act q.expected) ∧
  ∃ u, Allow c (c.ctx q.ctx) true t u ∧ InBudget (resources c (c.ctx q.ctx)) u

def frameR (v : c.Ready) : (g : Ctx) → Decidable (FrameOK c g)
  | [] => .isTrue trivial
  | b::g => both (frameR v g) fun f => both (typeR v f.formed b.ty) fun ty => shareR v.sig f.formed (c.view.binder b) ty.1

def requestR (v : c.Ready) (q : Request) (t : Expr) : Decidable (RequestOK c q t) :=
  both (frameR v q.ctx) fun f => both (typeR v f.formed q.expected) fun ty =>
  let r := walk v f.formed t
  both (match against v.sig f.formed ty.1 r.ans with
      | .isTrue j => .isTrue (r.eq ▸ j)
      | .isFalse bad => .isFalse (r.eq ▸ bad))
    fun j => satisfies (r.use (by rw [r.eq]; exact ⟨_,j⟩) _) fun u => by unfold InBudget; infer_instance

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
end Param
