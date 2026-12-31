import research.Memory.Binder
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Fits)

inductive FieldsAt (b : Book) : List YutaUsage.Grant → Stack → List Expr → Prop where
  | nil : FieldsAt b [] [] []
  | skip : m.live = false → FieldsAt b ms fs xs → FieldsAt b (m::ms) fs (x::xs)
  | keep : m.live = true → Points b v x → FieldsAt b ms fs xs →
      FieldsAt b (m::ms) (⟨m,v⟩::fs) (x::xs)

inductive Source (s : Yuta.Typing.Sig) (b : Book) : Object → Expr → Prop where
  | fn {σ : Sub} {g : Ctx} {u : Uses} {caps : Rho} :
      Yuta.Typing.Maps s σ g [] →
      Paid (Yuta.Typing.flat s) (⟨m,A⟩::g) src body u → Fits m (u 0) →
      Stock s b g σ caps (tail u) (fun i => body.reads (i+1)) →
      Clear (burn (fun i => body.reads (i+1)) caps) →
      (∀ i x, caps[i]? = some (some x) → body.reads (i+1) = true) →
      Source s b (.fn k m A src body caps) (.lam k m (Yuta.Metatheory.run σ A) (Yuta.Metatheory.run (up σ) src))
  | pair : Join S (.sigma m n A B) → FieldsAt b [m,n] fs [x,y] →
      Source s b (.pair m n fs) (.pack S x y)
  | node : s.find k = some f → f.shape.rows[j]? = some row →
      FieldsAt b ((row.fields.map (Field.binding k)).map Binder.mode) fs xs →
      Source s b (.node k j ((row.fields.map (Field.binding k)).map Binder.mode) fs) (.intro k j xs)

def SoundBook (s : Yuta.Typing.Sig) (b : Book) :=
  ∀ i o, b.objs[i]? = some o → Source s b o (b.terms i) ∧ Yuta.Typing.Types s [] (b.terms i) (b.ty i)

variable {s : Yuta.Typing.Sig} {b c : Book} {o : Object} {t A : Expr} {v : Value}
  {ms : List YutaUsage.Grant} {fs : Stack} {ts : List Expr} {names ty : Names}

theorem FieldsAt.ext (q : FieldsAt b ms fs ts) (e : Ext b c) : FieldsAt c ms fs ts := by
  induction q with
  | nil => exact .nil
  | skip off _ ih => exact .skip off ih
  | keep on p _ ih => exact .keep on (p.ext e) ih

theorem FieldsAt.contents (q : FieldsAt b ms fs ts) (eq : Agrees b names ty) :
    Contents names ms fs ts := by
  induction q with
  | nil => exact .nil
  | skip off _ ih => exact .skip off ih
  | keep on p _ ih => exact .keep on (p.says eq) ih

theorem Source.ext (q : Source s b o t) (e : Ext b c) : Source s c o t := by
  cases q with
  | fn m p f st cl req => exact .fn m p f (st.ext e) cl req
  | pair v z => exact .pair v (z.ext e)
  | node k j z => exact .node k j (z.ext e)

theorem Source.describe (q : Source s b o t) : Describes s b.terms o t := by
  cases q with
  | pair v z => exact .pair v (z.contents (.refl _))
  | node k j z => exact .node k j (z.contents (.refl _))
  | fn m p f st cl req =>
    refine .fn (.lam (by rw [Yuta.Typing.flatAct]; exact p.tree)) st.size ?_ ?_
    · intro i x e
      obtain ⟨_,_,z,_,_,_,pt,_⟩ := st.read i (req i x e)
      cases e.symm.trans z
      exact pt.1
    · intro i _ h
      obtain ⟨x,_,z,_⟩ := st.read i h
      exact ⟨x,z⟩

theorem SoundBook.typed (ok : SoundBook s b) : TypedWorld s b.objs b.terms b.ty :=
  fun i o z => ⟨(ok i o z).1.describe,(ok i o z).2⟩

theorem SoundBook.add (ok : SoundBook s b) (info : Source s b o t) (j : Yuta.Typing.Types s [] t A) :
    SoundBook s (b.add o t A) := by
  intro i z m
  change (b.objs ++ [o])[i]? = _ at m
  by_cases lt : i < b.objs.length
  · rw [List.getElem?_append_left lt] at m
    obtain ⟨src,tp⟩ := ok _ _ m
    have eq : Ext b (b.add o t A) := Book.extendsAdd
    rw [(eq.2 i lt).1,(eq.2 i lt).2]
    exact ⟨src.ext eq,tp⟩
  rw [List.getElem?_append_right (by omega)] at m
  cases e : i - b.objs.length with
  | succ => simp [e] at m
  | zero =>
    simp [e] at m
    subst z
    have eq := (Agrees.refl (b.add o t A)).last
    rw [show i = b.objs.length by omega,eq.1,eq.2]
    exact ⟨info.ext Book.extendsAdd,j⟩

theorem Points.new : Points (b.add o t A) (.ptr b.objs.length) t :=
  ⟨by simpa only [(Agrees.refl (b.add o t A)).last.1] using (Says.address (terms := (b.add o t A).terms) (i := b.objs.length)),fun i e => by cases e; simp [Book.add]⟩

theorem Points.lookup {i} (pt : Points b (.ptr i) t) (ok : SoundBook s b) :
    ∃ o, b.objs[i]? = some o ∧ Source s b o t ∧ Yuta.Typing.Types s [] t (b.ty i) := by
  obtain ⟨say,lt⟩ := pt
  have key := List.getElem?_eq_getElem (lt i rfl)
  cases say
  exact ⟨_,key,ok _ _ key⟩

theorem Points.copy (pt : Points b v t) (ok : SoundBook s b)
    (j : Yuta.Typing.Types s [] t A) (cp : Copyable s (marks []) A) (eq : Agrees b names ty) :
    ∀ i, v = .ptr i → shareAt s ty i := by
  rintro i rfl
  obtain ⟨_,_,_,tp⟩ := pt.lookup ok
  unfold shareAt
  rw [(eq _ (pt.2 _ rfl)).2]
  exact cp.join (Yuta.Typing.typeUnique j tp)

def Outer : Expr → Prop
  | .univ _ | .pi .. | .sigma .. | .fam .. | .lam .. | .pack .. | .intro .. => True
  | _ => False

theorem Points.head (pt : Points b v t) (ok : SoundBook s b) (j : Yuta.Typing.Types s [] t A) :
    Yuta.Typing.Value s A t := by
  have form : ∀ {g t A}, Yuta.Typing.Types s g t A → g = [] → Outer t → Yuta.Typing.Value s A t := by
    intro g t A tp
    induction tp using Yuta.Typing.Types.induct
      (motive_2 := fun _ _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
    | univ => exact fun _ _ => .univ (.refl _)
    | pi => exact fun _ _ => .pi (.refl _)
    | sigma => exact fun _ _ => .sigma (.refl _)
    | fam => exact fun _ _ => .fam (.refl _)
    | lam _ t _ _ => rintro rfl _; exact .lam t (.refl _)
    | pack _ v p _ _ => rintro rfl _; exact .pack v p (.refl _)
    | intro f r p _ => rintro rfl _; exact .intro f r p (.refl _)
    | conv _ v ih => exact fun e h => (ih e h).convert v
    | _ => first | trivial | intro _ h; cases h
  apply form j rfl
  cases v with
  | ptr i => obtain ⟨_,_,src,_⟩ := pt.lookup ok; cases src <;> trivial
  | _ => cases pt.1 <;> trivial

end Yuta.Memory
