import research.ConvertAgreement
import research.Simulation

/-! R4b reuses the R3 execution relations and term encoding. Each projection
    premise referring to typing now permits arbitrary conversion chains. -/
namespace Yuta.Pilot.R4
open Expr Gates Gate
open Conversion (position Hidden wrap oneField twoFields zeroFields passZero passOne passBoth)
open Simulation (Gone Move weaken Steps EvalStep Runs Value charged occurs slotInfo underBinder)

inductive Projected : Ctx → Expr → Expr → Prop where
  | var : position g i = some j → Projected g (.var i) (.var j)
  | lam {b : Binder} : b.phase = .exist → Projected ((b,a)::g) e t →
      Projected g (.lam b a e) (.lam ⟨.exist,.unrestricted,{}⟩ (.const "Nat") t)
  | ghost {b : Binder} : b.phase = .erase → Projected ((b,a)::g) e t → Projected g (.lam b a e) t
  | app : Deriv g f (.pi k b a t) d → b.phase = .exist →
      Projected g f u → Projected g x v → Projected g (.app f x) (.app u v)
  | skip : Deriv g f (.pi k b a t) d → b.phase = .erase → Deriv g x a r → Hidden g r →
      Projected g f u → Projected g (.app f x) u

  | both {b s : Binder} : b.phase = .exist → s.phase = .exist →
      Projected g x u → Projected g y v → Projected g (.pair (.sigma b s a t) x y) (twoFields u v)
  | first {b s : Binder} : b.phase = .exist → s.phase = .erase →
      Projected g x u → Deriv g y (instantiate t x) r → Hidden g r →
      Projected g (.pair (.sigma b s a t) x y) (oneField u)
  | second {b s : Binder} : b.phase = .erase → s.phase = .exist →
      Deriv g x a d → Hidden g d → Projected g y v →
      Projected g (.pair (.sigma b s a t) x y) (oneField v)
  | neither {b s : Binder} : b.phase = .erase → s.phase = .erase →
      Deriv g x a d → Hidden g d → Deriv g y (instantiate t x) r → Hidden g r →
      Projected g (.pair (.sigma b s a t) x y) zeroFields
  | unpack : Deriv g x (.sigma b s a t) d → Projected g x u →
      Projected g (.lam b a (.lam s t e)) v → Projected g (.unpack x e) (.app u v)

inductive Canonical : Expr → Expr → Prop where
  | typeVal : Canonical e (.sort v)
  | fn : Canonical (.lam b a e) (.pi k b a t)
  | pkg : Canonical (.pair (.sigma b s a t) x y) (.sigma b s a t)

variable {g h : Ctx} {a t e u x y : Expr} {b : Binder} {d : Bag}
  {ρ τ : Ren} {σ δ : Sub} {m : Nat → Bag}

theorem unique (p : Projected g e x) (q : Projected g e y) : x = y := by
  induction p generalizing y with
  | var h =>
    cases q with
    | var w => rw [h] at w; rw [Option.some.inj w]
  | lam h _ ih =>
    cases q with
    | lam _ w => rw [ih w]
    | ghost w _ => rw [w] at h; contradiction
  | ghost h _ ih =>
    cases q with
    | lam w _ => rw [w] at h; contradiction
    | ghost _ w => exact ih w
  | app f h _ _ l r =>
    cases q with
    | app _ _ v w => rw [l v,r w]
    | skip f' w _ _ _ => rw [binderUnique f f',w] at h; contradiction
  | skip f h _ _ _ ih =>
    cases q with
    | app f' w _ _ => rw [binderUnique f f',w] at h; contradiction
    | skip _ _ _ _ u => exact ih u

  | both h w _ _ l r =>
    cases q <;> simp_all
    all_goals congr 1 <;> first | apply l; assumption | apply r; assumption
  | first h w _ _ _ l =>
    cases q <;> simp_all
    all_goals congr 1; apply l; assumption
  | second h w _ _ _ r =>
    cases q <;> simp_all
    all_goals congr 1; apply r; assumption
  | neither => cases q <;> simp_all
  | unpack p _ _ l r =>
    cases q with
    | unpack f u v =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := (agreement p f).sigmaEq
      rw [l u,r v]

theorem move (v : Projected g e u) (p : Move g h ρ τ) :
    Projected h (rename ρ e) (rename τ u) := by
  induction v generalizing h ρ τ with
  | var z => exact .var (p.live _ _ z)
  | @lam a _ _ _ b z _ ih => exact .lam z (ih (by simpa [z] using p.lift (b := b) (a := a)))
  | @ghost a _ _ _ b z _ ih => exact .ghost z (ih (by simpa [z] using p.lift (b := b) (a := a)))
  | app f z _ _ l r => exact .app (f.ren p.ok) z (l p) (r p)
  | skip f z v w _ l => exact .skip (f.ren p.ok) z (v.ren p.ok) (p.hidden w) (l p)
  | both z q _ _ l r => rw [renTwo]; exact .both z q (l p) (r p)
  | first z q _ v w l =>
    rw [renOne]
    have k := v.ren p.ok
    rw [rename_open] at k
    exact .first z q (l p) k (p.hidden w)
  | second z q v w _ r =>
    rw [renOne]
    exact .second z q (v.ren p.ok) (p.hidden w) (r p)
  | neither z q v w f j =>
    have k := f.ren p.ok
    rw [rename_open] at k
    exact .neither z q (v.ren p.ok) (p.hidden w) k (p.hidden j)
  | unpack f _ _ l r => exact .unpack (f.ren p.ok) (l p) (r p)

structure Inst (g h : Ctx) (σ δ : Sub) (m : Nat → Bag) : Prop where
  ok : Images g h σ m
  live : ∀ i j, position g i = some j → Projected h (σ i) (δ j)
  gone : ∀ i, Gone g i → Hidden h (m i)

theorem Inst.lift (p : Inst g h σ δ m) :
    Inst ((b,a)::g) ((b,subst σ a)::h) (upSub σ)
      (if b.phase = .exist then upSub δ else δ) (extend m) := by
  refine ⟨Images.lift p.ok,?_,?_⟩
  · intro i j v
    cases i with
    | zero =>
      cases z : b.phase <;> simp [position,z] at v
      subst j
      simp [upSub]
      exact .var (by simp [position,z])
    | succ i =>
      cases z : b.phase <;> simp [position,z] at v ⊢
      · obtain ⟨k,r,rfl⟩ := v
        simpa [z,upSub] using move (p.live _ _ r) (weaken b (subst σ a))
      · simpa [z,upSub] using move (p.live _ _ v) (weaken b (subst σ a))
  · intro i v
    cases i with
    | zero =>
      intro j hj
      simp [extend] at hj
      subst j
      simpa [Gone] using v
    | succ i => exact (weaken b _).hidden (p.gone _ v)

theorem Inst.hidden (p : Inst g h σ δ m) (v : Hidden g d) : Hidden h (d.flatMap m) := by
  intro j hj
  obtain ⟨i,hi,w⟩ := List.mem_flatMap.mp hj
  exact p.gone i (v i hi) _ w

theorem substitute (v : Projected g e u) (p : Inst g h σ δ m) :
    Projected h (subst σ e) (subst δ u) := by
  induction v generalizing h σ δ m with
  | var z => exact (p.live _ _ z)
  | @lam a _ _ _ b z _ ih => exact .lam z (ih (by simpa [z] using p.lift (b := b) (a := a)))
  | @ghost a _ _ _ b z _ ih => exact .ghost z (ih (by simpa [z] using p.lift (b := b) (a := a)))
  | app f z _ _ l r => exact .app (f.sub p.ok) z (l p) (r p)
  | skip f z v w _ l => exact .skip (f.sub p.ok) z (v.sub p.ok) (p.hidden w) (l p)
  | both z q _ _ l r => rw [subTwo]; exact .both z q (l p) (r p)
  | first z q _ v w l =>
    rw [subOne]
    have k := v.sub p.ok
    rw [subst_instantiate] at k
    exact .first z q (l p) k (p.hidden w)
  | second z q v w _ r =>
    rw [subOne]
    exact .second z q (v.sub p.ok) (p.hidden w) (r p)
  | neither z q v w f j =>
    have k := f.sub p.ok
    rw [subst_instantiate] at k
    exact .neither z q (v.sub p.ok) (p.hidden w) k (p.hidden j)
  | unpack f _ _ l r => exact .unpack (f.sub p.ok) (l p) (r p)

theorem keep (body : Projected g (.lam b a e) u) (z : b.phase = .exist)
    (arg : Deriv g x a d) (safeArg : safe b.usage d) (cap : Supply g b x) (v : Projected g x y) :
    ∃ r, Steps (.app u y) r ∧ Projected g (instantiate e x) r := by
  cases body with
  | ghost eq => simp [z] at eq
  | lam _ out =>
    refine ⟨_,.more .beta .done,substitute out (m := replace d) ⟨plug arg safeArg cap,?_,?_⟩⟩
    · intro i j w
      cases i with
      | zero => simp [position,z] at w; subst j; exact v
      | succ i =>
        simp [position,z] at w
        obtain ⟨k,hk,rfl⟩ := w
        exact .var hk
    · intro i w
      cases i with
      | zero => simp [Gone,z] at w
      | succ i =>
        intro j hj
        simp [replace] at hj
        subst j
        exact w

theorem drop (body : Projected g (.lam b a e) u) (z : b.phase = .erase)
    (arg : Deriv g x a d) (safeArg : safe b.usage d) (cap : Supply g b x) (hid : Hidden g d) :
    Projected g (instantiate e x) u := by
  cases body with
  | lam eq => simp [z] at eq
  | ghost _ out =>
    have q : Inst ((b,a)::g) g (single x) var (replace d) := by
      refine ⟨plug arg safeArg cap,?_,?_⟩
      · intro i j w
        cases i with
        | zero => simp [position,z] at w
        | succ i => simp [position,z] at w; exact .var w
      · intro i w
        cases i with
        | zero => exact hid
        | succ i =>
          intro j hj
          simp [replace] at hj
          subst j
          exact w
    simpa [instantiate] using substitute out q

-- Different typing witnesses for the same term may order demands differently.
theorem usage (p : Deriv g e t d) (i : Nat) : i ∈ d ↔ occurs e i ∧ charged g i := by
  induction p generalizing i with
  | var v =>
    obtain ⟨_,eq⟩ := slotInfo v
    simp only [occurs,charge]
    split <;> simp [eq_comm] <;> intro h <;> subst i <;> simp_all [charged]
  | lam _ _ _ _ _ _ _ ih =>
    simpa [underBinder,occurs,charged] using ih (i+1)
  | app _ _ _ _ l r | pair _ _ _ _ _ _ _ _ l r =>
    simp only [List.mem_append,l,r,occurs,or_and_right]
  | unpack _ _ _ l _ r =>
    have aux := r (i+2)
    simp only [underBinder,charged,List.getElem?_cons_succ] at aux
    simp only [List.mem_append,l,aux,occurs,charged,or_and_right]
  | conv _ _ _ _ ih _ _ => exact ih i
  | perm _ v ih => exact v.mem_iff.symm.trans (ih i)
  | _ => simp [occurs]

theorem rehide (p : Deriv g e a d) (q : Deriv g e t r) (w : Hidden g d) : Hidden g r :=
  fun i hi => w i ((usage p i).mpr ((usage q i).mp hi))

theorem unpack (p : Projected g (.unpack (.pair a x y) e) u) :
    ∃ r, Steps u r ∧ Projected g (openPair e x y) r := by
  cases p with
  | unpack pkg pair cont =>
    obtain ⟨rfl,_,_,l,sl,cl,r,sr,cr,_⟩ := pairView pkg ⟨_,.refl,.refl⟩
    cases pair with
    | both z q i j =>
      obtain ⟨_,one,first⟩ := keep cont z l sl cl i
      obtain ⟨_,two,second⟩ := keep first q r sr cr j
      exact ⟨_,.more (passBoth _ _ _) (one.left.thenDo two),second⟩
    | first z q i v w =>
      obtain ⟨_,one,first⟩ := keep cont z l sl cl i
      exact ⟨_,.more (passOne _ _) one,drop first q r sr cr (rehide v r w)⟩
    | second z q v w j =>
      have first := drop cont z l sl cl (rehide v l w)
      obtain ⟨_,two,second⟩ := keep first q r sr cr j
      exact ⟨_,.more (passOne _ _) two,second⟩
    | neither z q v w f j =>
      have first := drop cont z l sl cl (rehide v l w)
      exact ⟨_,.more (passZero _) .done,drop first q r sr cr (rehide f r j)⟩


theorem typed (step : EvalStep e x) (v : Deriv g e a d) : Deriv g x a d := by
  induction step generalizing g a d with
  | beta => exact preserve v
  | split => exact preserveUnpack v
  | fn _ ih =>
    generalize eq : Expr.app _ _ = z at v
    induction v <;> cases eq
    case app.refl s f _ arg c _ => exact .app (ih f) arg s c
    case conv.refl l r w _ _ _ rec => exact .conv (rec rfl) l r w
    case perm.refl p _ rec => exact (rec rfl).perm p
  | pkg _ ih =>
    generalize eq : Expr.unpack _ _ = z at v
    induction v <;> cases eq
    case unpack.refl ret _ p _ body _ => exact .unpack (ih p) ret body
    case conv.refl l r w _ _ _ rec => exact .conv (rec rfl) l r w
    case perm.refl p _ rec => exact (rec rfl).perm p

theorem simulate (step : EvalStep e x) (v : Deriv g e a d) (p : Projected g e u) :
    ∃ r, Steps u r ∧ Projected g x r := by
  induction step generalizing g a d u with
  | split => exact unpack p
  | beta =>
    generalize eq : Expr.app _ _ = z at v p
    induction v <;> cases eq
    case conv.refl rec => exact rec rfl p
    case perm.refl _ _ rec => exact rec rfl p
    case app.refl s f _ arg c _ =>
      obtain ⟨rfl,rfl,_⟩ := invert f ⟨_,.refl,.refl⟩
      cases p with
      | app hf z body i =>
        obtain ⟨rfl,_,_⟩ := invert hf ⟨_,.refl,.refl⟩
        exact keep body z arg s c i
      | skip hf z h w body =>
        obtain ⟨rfl,_,_⟩ := invert hf ⟨_,.refl,.refl⟩
        exact ⟨_,.done,drop body z arg s c (rehide h arg w)⟩
  | fn step ih =>
    cases p with
    | app f z l r =>
      obtain ⟨_,path,q⟩ := ih f l
      exact ⟨_,path.left,.app (typed step f) z q r⟩
    | skip f z h w l =>
      obtain ⟨_,path,q⟩ := ih f l
      exact ⟨_,path,.skip (typed step f) z h w q⟩
  | pkg step ih =>
    cases p with
    | unpack f l r =>
      obtain ⟨_,path,q⟩ := ih f l
      exact ⟨_,path.left,.unpack (typed step f) q r⟩

theorem forward (run : Runs e x) (v : Deriv g e a d) (p : Projected g e u) :
    Deriv g x a d ∧ ∃ r, Steps u r ∧ Projected g x r := by
  induction run generalizing u with
  | done => exact ⟨v,_,.done,p⟩
  | more s _ ih =>
    obtain ⟨_,first,out⟩ := simulate s v p
    obtain ⟨q,_,rest,lastOut⟩ := ih (typed s v) out
    exact ⟨q,_,first.thenDo rest,lastOut⟩

-- Different source substitutions agreeing on emitted variables cannot
-- change the target. Neither substitution may redirect live linear demand
-- through erased slots.
theorem erasedAgreement {σ τ δ : Sub} {m n : Nat → Bag}
    (body : Projected g e u)
    (left : Inst g h σ δ m) (right : Inst g h τ δ n)
    (outL : Projected h (subst σ e) l) (outR : Projected h (subst τ e) r) :
    l = r :=
  (unique outL (substitute body left)).trans (unique (substitute body right) outR)


-- Combine forward simulation and uniqueness, with no shared choice
-- of typing witness for the end term.
theorem endpoints (run : Runs e x) (v : Deriv g e a d)
    (p : Projected g e u) (q : Projected g x y) : Steps u y := by
  obtain ⟨_,_,s,w⟩ := forward run v p
  rwa [unique q w]


-- Types are allowed to be hidden by conversions when introducing a value.
theorem canonical (p : Deriv g e t d) (w : Value e) (m : Meet t z) (rig : Rigid z) :
    Canonical e z := by
  induction p with
  | conv _ _ _ h ih _ _ => exact ih w (trans h m)
  | perm _ _ ih => exact ih w m
  | var | app | unpack => cases w
  | sort | nat | pi | sigma | lam | pair =>
    have eq := rigidMeet (by intro _ r; cases r) rig m
    subst z
    constructor

theorem progress (v : Deriv [] e a d) : Value e ∨ ∃ z, EvalStep e z := by
  generalize eq : ([] : Ctx) = ctx at v
  induction v with
  | sort => exact .inl .sort
  | nat => exact .inl .nat
  | var s => cases eq; cases s
  | pi => exact .inl .pi
  | sigma => exact .inl .sigma
  | lam => exact .inl .lam
  | pair => exact .inl .pair
  | perm _ _ ih => exact ih eq
  | conv _ _ _ _ ih _ _ => exact ih eq
  | app f _ _ _ ih _ =>
    right
    rcases ih eq with w | ⟨_,step⟩
    · cases canonical f w ⟨_,.refl,.refl⟩ (by intro _ r; cases r)
      exact ⟨_,.beta⟩
    · exact ⟨_,.fn step⟩
  | unpack p _ _ ih _ _ =>
    right
    rcases ih eq with w | ⟨_,step⟩
    · cases canonical p w ⟨_,.refl,.refl⟩ (by intro _ r; cases r)
      exact ⟨_,.split⟩
    · exact ⟨_,.pkg step⟩

end Yuta.Pilot.R4
