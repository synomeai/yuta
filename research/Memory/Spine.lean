import research.Memory.Route
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Mode)

def Offers (D : Fams) (k : String) (p : Routes) (bs : List Expr) (arms : Methods)
    (g : Ctx) (σ : Sub) (u : Uses) :=
  ∃ f src ps, Yuta.Typing.Maps D.sig σ g [] ∧ D.sig.find k = some f ∧
    PaidArms (Yuta.Typing.flat D.sig) g f.params k (f.shape.rows.zipIdx.zip (p.zip src)) arms ps ∧
    Bill ps u ∧ bs = src.map (Yuta.Metatheory.run σ)

def Selected (D : Fams) (T : Expr) (k : String) (arms : Methods) (b : Book) (r : Rho) (v : Value) :=
  ∃ c y w, Ext b c ∧ SoundBook D.sig c ∧ Star T w ∧ Points c y w ∧
    Future c (fun ty => Select (shareAt D.sig ty) k arms b.objs (selectEnv arms.reads r) v c.objs y)

def Selection (D : Fams) (T : Expr) :=
  ∀ ⦃k p m bs x arms b g σ r u v⦄, Expr.elim k p m bs x = T →
    Offers D k p bs arms g σ u → Stock D.sig b g σ r u arms.reads →
    Points b v x → SoundBook D.sig b → Checked D T → Selected D T k arms b r v

def Full (D : Fams) (T : Expr) := Task D T ∧ Selection D T
def Under (D : Fams) (T : Expr) := ∀ U, Relation.TransGen Below U T → Full D U

variable {D : Fams} {t x w : Expr} {ms : List Mode} {xs : List Expr} {m : Mode}
  {b : Book} {v : Value} {vs : List Value}

theorem Under.small (h : Under D t) : Smaller D t := fun _ p => (h _ p).1
theorem Under.star (h : Under D t) (st : Star t w) : Under D w := fun _ p => h _ ((Compute.Upto.star st).over p)
theorem Under.down (h : Under D t) (p : Relation.TransGen Below w t) : Under D w :=
  fun _ q => h _ (q.trans p)

theorem appsStar (st : Star t w) (xs : List Expr) : Star (apps t xs) (apps w xs) :=
  st.map (apps · xs) (fun h => h.spine (.same _))

theorem focus (ck : Checked D (apps t xs)) (h : Under D (apps t xs)) :
    Checked D t ∧ Under D t ∧ (Full D (apps t xs) → Full D t) := by
  induction xs generalizing t with
  | nil => exact ⟨ck,h,id⟩
  | cons x xs ih =>
    obtain ⟨a,d,_⟩ := ih (t := .app t x) ck h
    obtain ⟨_,_,_,_,_,_,cf,_⟩ := a.app
    exact ⟨cf,d.down (.single (.inr .appL)),fun _ => d _ (.single (.inr .appL))⟩

structure Spine (D : Fams) (t : Expr) (xs : List Expr) (ms : List Mode) : Prop where
  check : Checked D (apps t xs)
  deep : Under D (apps t xs)
  typed : ∃ A, Yuta.Typing.Types D.sig [] t A ∧ Pis A ms

theorem Spine.star (q : Spine D t xs ms) (tab : Tabled D) (st : Star t w) : Spine D w xs ms := by
  obtain ⟨A,j,z⟩ := q.typed
  exact ⟨q.check.star tab (appsStar st _),q.deep.star (appsStar st _),
    A,Yuta.Typing.multiType tab.table.2.ready.tidy j st,z⟩

theorem Spine.arg (q : Spine D t (x::xs) ms) (tab : Tabled D) (st : Star x w) :
    Spine D t (w::xs) ms := by
  have red := appsStar (Compute.starApp (show Star t t from .refl) st) xs
  exact ⟨q.check.star tab red,q.deep.star red,q.typed⟩

theorem permission {k A B} (fn : Points b v t) (arg : Argument b m x vs)
    (tp : Yuta.Typing.Types D.sig [] t (.pi k m A B)) (ok : SoundBook D.sig b)
    (check : Checked D (.app t x)) :
    Future b (fun ty => ∀ val ∈ vs, Allows (shareAt D.sig ty) m val) := by
  obtain ⟨C,e,rfl⟩ := (fn.head ok tp).function
  obtain ⟨_,_,_,_,funTy,argTy,cf,_⟩ := check.app
  obtain ⟨_,_,domain,_⟩ := (Yuta.Typing.typeUnique funTy tp).pi
  obtain ⟨_,_,view⟩ := tp.form
  obtain ⟨_,_,ann,_⟩ := view.pi
  cases cf.shown with
  | lam ask _ _ =>
    obtain ⟨_,_,_,_,allow⟩ := arg.bound ok (argTy.conv (domain.trans ann.symm)) ask
    exact allow

theorem Spine.fire (q : Spine D t (x::xs) (m::ms)) (tab : Tabled D)
    (ok : SoundBook D.sig b) (fn : Points b v t) (a : Argument b m x vs) :
    Future b (fun ty => ∀ val ∈ vs, Allows (shareAt D.sig ty) m val) ∧
    ∃ c y w, Ext b c ∧ SoundBook D.sig c ∧ Star (.app t x) w ∧ Points c y w ∧
      Future c (fun ty => Apply (shareAt D.sig ty) b.objs v vs c.objs y) ∧ Spine D w xs ms := by
  obtain ⟨ck,deep,_⟩ := focus (t := .app t x) (xs := xs) q.check q.deep
  obtain ⟨_,j,z⟩ := q.typed
  cases z with
  | cons tail =>
    obtain ⟨_,_,_,_,f,arg,_⟩ := ck.app
    obtain ⟨_,_,dom,_⟩ := (Yuta.Typing.typeUnique f j).pi
    have tp := Yuta.Typing.Derivation.app (conversion := true) j (.refl _) (x := x) (.cons (by simpa using arg.conv dom) .nil)
    have rest := tail.run (plug [x])
    rw [runPlug] at rest
    have next : Spine D (.app t x) xs ms := ⟨q.check,q.deep,_,tp,rest⟩
    obtain ⟨c,y,w,e,s,r,p,h⟩ := evalApply tab deep.small fn a j ok ck
    exact ⟨permission fn a j ok ck,c,y,w,e,s,r,p,h,next.star tab r⟩

end Yuta.Memory
