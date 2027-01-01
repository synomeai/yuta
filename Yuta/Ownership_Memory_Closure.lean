import Yuta.Ownership_Memory_Induction
namespace Yuta.Memory
open Yuta.Term Yuta.Metatheory Yuta.Admission
open YutaUsage (Fits)

variable {D : Fams} {g : Ctx} {σ : Sub} {b c : Book} {r : Rho} {u : Uses}
  {t x A B : Expr} {m : YutaUsage.Grant} {k : YutaUsage.Calls} {v : Value} {body : Tree}

theorem evalLambda (tab : Tabled D)
    (p : Paid (Yuta.Typing.flat D.sig) (⟨m,A⟩::g) t body u) (fit : Fits m (u 0))
    (cap : k = .many → Capture (Yuta.Typing.resources (Yuta.Typing.flat D.sig) g) (tail u))
    (maps : Yuta.Typing.Maps D.sig σ g []) (st : Stock D.sig b g σ r (tail u) (fun i => body.reads (i+1)))
    (ok : SoundBook D.sig b) (check : Checked D (Yuta.Metatheory.run σ (.lam k m A t))) :
    ResultOf D (Yuta.Metatheory.run σ (.lam k m A t)) b r (.fn k m A t body) := by
  rw [runLam] at check ⊢
  let f := fun i => body.reads (i+1)
  let o := Object.fn k m A t body (selectEnv f r)
  obtain ⟨T,j⟩ := check.has
  have src : Source D.sig b o (.lam k m (Yuta.Metatheory.run σ A) (Yuta.Metatheory.run (up σ) t)) :=
    .fn maps p fit st.selected st.clear (fun _ _ e => (selected e).1)
  refine ⟨_,_,_,Book.extendsAdd,ok.add src j,.refl,.new,?_⟩
  intro names ty eq
  refine .fn st.capture ?_
  intro z mem cp i atI
  obtain ⟨a,mem,e⟩ := List.mem_filterMap.mp mem
  change a = some z at e
  subst a
  obtain ⟨l,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨a,lookup,mode,live,points,allow,_⟩ := st.captured get
  have cp' : Copyable D.sig (marks []) T := by
    change Copyable _ _ (ty b.objs.length) at cp
    rwa [eq.last.2] at cp
  have many : k = .many := payload tab .nil j check.shown cp'
  have h := cap many l a (by simpa [Yuta.Typing.resources,Yuta.Typing.flat,tab.table.2.closed] using lookup)
  have hit := (selected get).1
  have nonzero : (u (l+1)).get 0 ≠ 0 := by
    intro zero
    have le := (u (l+1)).ordered 0 1 (by decide)
    rw [zero] at le
    have zero' : (u (l+1)).get 1 = 0 := by
      generalize (u (l+1)).get 1 = q at *
      cases q <;> first | rfl | contradiction
    exact Bool.noConfusion (hit.symm.trans ((p.tracks _).1 zero'))
  have weight := ((Usage.absorb_iff ..).mp h).resolve_right nonzero
  rw [← mode,YutaUsage.Grant.logical_eq] at weight
  exact points.allow (Book.extendsAdd.prev eq) allow weight i atI

inductive Argument (b : Book) (m : YutaUsage.Grant) (x : Expr) : List Value → Prop where
  | off : m.live = false → Argument b m x []
  | on {v : Value} : m.live = true → Points b v x → Argument b m x [v]

theorem Argument.ext {vs} (arg : Argument b m x vs) (e : Ext b c) : Argument c m x vs := by
  cases arg with
  | off z => exact .off z
  | on z p => exact .on z (p.ext e)

theorem Argument.bound {vs} (arg : Argument b m x vs) (ok : SoundBook D.sig b)
    (j : Yuta.Typing.Types D.sig [] x A) (ask : Asks D.sig [] ⟨m,A⟩) :
    ∃ o, Bound D.sig b m x o ∧ vs.length = ([m].filter YutaUsage.Grant.live).length ∧
      Expand [m] (paintValues [m] vs) [o] ∧
      Future b (fun ty => ∀ v ∈ vs, Allows (shareAt D.sig ty) m v) := by
  cases arg with
  | off z =>
    refine ⟨none,.skip z,by simp [z],?_,by simp [Future]⟩
    simp only [paintValues,List.filter_cons,z,Bool.false_eq_true,↓reduceIte]
    exact .skip z .nil
  | @on v z pt =>
    have a : Future b (fun ty => Shareable (shareAt D.sig ty) m v) := by
      intro names ty eq reuseEq
      exact pt.copy ok j (ask (by simpa using reuseEq)) eq
    refine ⟨_,.keep z pt (a _ _ (.refl _)),by simp [z],?_,?_⟩
    · simp only [paintValues,List.filter_cons,z,↓reduceIte]
      exact .keep z .nil
    · intro names ty eq val mem
      simp at mem; subst val; exact (a _ _ eq).allows

/-- The closure's own domain determines typing and copying of the argument. -/
theorem Points.argument (fn : Points b v t) (tp : Yuta.Typing.Types D.sig [] t (.pi k m A B))
    (ok : SoundBook D.sig b) (check : Checked D (.app t x)) :
    ∃ C e, t = .lam k m C e ∧ Yuta.Typing.Types D.sig [] x C ∧ Asks D.sig [] ⟨m,C⟩ := by
  obtain ⟨C,e,rfl,ann,_⟩ := (fn.head ok tp).function
  obtain ⟨_,_,_,_,funTy,argTy,cf,_⟩ := check.app
  obtain ⟨_,_,domain,_⟩ := (Yuta.Typing.typeUnique funTy tp).pi
  cases cf.shown with
  | lam ask _ _ => exact ⟨C,e,rfl,argTy.conv (domain.trans ann.symm),ask⟩

def Applied (D : Fams) (b : Book) (f : Value) (vs : List Value) (t : Expr) :=
  ∃ c v w, Ext b c ∧ SoundBook D.sig c ∧ Star t w ∧ Points c v w ∧
    Future c (fun ty => Apply (shareAt D.sig ty) b.objs f vs c.objs v)

theorem evalApply {vs} (tab : Tabled D) (sm : Smaller D (.app t x))
    (fn : Points b v t) (arg : Argument b m x vs)
    (tp : Yuta.Typing.Types D.sig [] t (.pi k m A B)) (ok : SoundBook D.sig b)
    (check : Checked D (.app t x)) : Applied D b v vs (.app t x) := by
  obtain ⟨C,e,rfl,actual,ask⟩ := fn.argument tp ok check
  obtain ⟨o,bound,len,expand,allow⟩ := arg.bound ok actual ask
  cases v with
  | unit | moved => cases fn.1
  | ptr i =>
    obtain ⟨_,get,src,_⟩ := fn.lookup ok
    cases src with
    | @fn _ a src tree _ sub ctx uses caps maps paid fit st clear all =>
      have step : Red (.app (.lam k m (Yuta.Metatheory.run sub a) (Yuta.Metatheory.run (up sub) src)) x)
          (Yuta.Metatheory.run (Yuta.Metatheory.Sub.put sub x) src) := by rw [← Compute.beta]; exact .beta
      have stock := bound.push (A := a) paid.tracks fit st
      obtain ⟨c,val,w,ext,sound,red,pt,ev⟩ :=
        sm _ (.single (.inl step)) rfl paid (Yuta.Metatheory.ContextMap.snoc maps actual) stock ok
          (check.star tab (.cons step.par .refl))
      refine ⟨c,val,w,ext,sound,.cons step.par red,pt,?_⟩
      intro names ty eq
      have old := ext.prev eq
      have capOK : SlotsOK (shareAt D.sig ty) (caps.filterMap id) := by
        intro z mem
        obtain ⟨a',m',eq'⟩ := List.mem_filterMap.mp mem
        change a' = some z at eq'
        subst a'
        obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp m'
        obtain ⟨_,_,p,_,_,_,point,per,_⟩ := st.read j (all _ _ h)
        cases h.symm.trans p
        exact (point.allow old per).allows
      refine .call get len capOK expand (allow _ _ old) (ev _ _ eq) ?_
      intro z mem
      rw [burn] at mem
      rcases List.mem_cons.mp mem with first | rest
      · exact bound.clear paid.tracks fit z (by simp [first])
      · exact clear z rest

end Yuta.Memory
