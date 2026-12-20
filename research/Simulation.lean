import Candidate.Sigma
import research.Conversion
import Candidate.Elaborate

/-! R3. Forward simulation for pure weak-head evaluation of Π and Σ.
    No termination assumption and no reduction under a binder. -/

namespace Yuta.Pilot.Simulation
open Expr Conversion Gates

variable {g h : Ctx} {a t e u x y : Expr} {b : Binder} {d : Bag}
  {ρ τ : Ren} {σ δ : Sub} {m : Nat → Bag}

def Gone (g : Ctx) (i : Nat) := ∃ b a, g[i]? = some (b,a) ∧ b.phase = .erase

structure Move (g h : Ctx) (ρ τ : Ren) : Prop where
  ok : RenOK g h ρ
  live : ∀ i j, position g i = some j → position h (ρ i) = some (τ j)
  gone : ∀ i, Gone g i → Gone h (ρ i)

theorem Move.lift (p : Move g h ρ τ) :
    Move ((b,a)::g) ((b,rename ρ a)::h) (upRen ρ)
      (if b.phase = .exist then upRen τ else τ) := by
  refine ⟨RenOK.lift p.ok,?_,?_⟩
  · intro i j v
    cases i with
    | zero => cases z : b.phase <;> simp [position,z,upRen] at v ⊢; subst j; rfl
    | succ i =>
      cases z : b.phase <;> simp [position,z,upRen] at v ⊢
      · obtain ⟨k,r,rfl⟩ := v
        simp [p.live _ _ r]
      · exact p.live _ _ v
  · intro i v
    cases i with
    | zero => simpa [Gone,upRen] using v
    | succ i => exact p.gone _ v

theorem Move.hidden (p : Move g h ρ τ) (v : Hidden g d) : Hidden h (d.map ρ) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  exact p.gone i (v i hi)

theorem move (v : Emit g e u) (p : Move g h ρ τ) :
    Emit h (rename ρ e) (rename τ u) := by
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
  ok : SubOK g h σ m
  live : ∀ i j, position g i = some j → Emit h (σ i) (δ j)
  gone : ∀ i, Gone g i → Hidden h (m i)

theorem weaken (b : Binder) (a : Expr) :
    Move g ((b,a)::g) Nat.succ (if b.phase = .exist then Nat.succ else id) := by
  refine ⟨fun v => .there v,?_,fun _ v => v⟩
  intro i j v
  cases z : b.phase <;> simp [position,z,v]

theorem Inst.lift (p : Inst g h σ δ m) :
    Inst ((b,a)::g) ((b,subst σ a)::h) (upSub σ)
      (if b.phase = .exist then upSub δ else δ) (extend m) := by
  refine ⟨SubOK.lift p.ok,?_,?_⟩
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

theorem substitute (v : Emit g e u) (p : Inst g h σ δ m) :
    Emit h (subst σ e) (subst δ u) := by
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

inductive Steps : Expr → Expr → Prop where
  | done {x : Expr} : Steps x x
  | more {x y z : Expr} : Head x y → Steps y z → Steps x z

theorem Steps.thenDo (p : Steps x y) (q : Steps y t) : Steps x t := by
  induction p with
  | done => exact q
  | more v _ ih => exact .more v (ih q)

theorem Steps.left (p : Steps x y) : Steps (.app x t) (.app y t) := by
  induction p with
  | done => exact .done
  | more v _ ih => exact .more (.left v) ih

theorem keep (body : Emit g (.lam b a e) u) (z : b.phase = .exist)
    (arg : Has g x a d) (safeArg : safe b.usage d) (cap : Supply g b x) (v : Emit g x y) :
    ∃ r, Steps (.app u y) r ∧ Emit g (instantiate e x) r := by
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

theorem drop (body : Emit g (.lam b a e) u) (z : b.phase = .erase)
    (arg : Has g x a d) (safeArg : safe b.usage d) (cap : Supply g b x) (hid : Hidden g d) :
    Emit g (instantiate e x) u := by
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
def occurs : Expr → Nat → Prop
  | .var j, i => j = i
  | .app f x, i | .pair _ f x, i => occurs f i ∨ occurs x i
  | .lam _ _ e, i => occurs e (i+1)
  | .unpack x e, i => occurs x i ∨ occurs e (i+2)
  | _, _ => False

def charged (g : Ctx) (i : Nat) := ∃ b a, g[i]? = some (b,a) ∧ b.usage = .linear

theorem slotInfo (s : Slot g i b a) : ∃ t, g[i]? = some (b,t) := by
  induction s with
  | here => exact ⟨_,rfl⟩
  | there _ ih => exact ih

theorem underBinder : i+1 ∈ inside b d ↔ i ∈ d := by
  simp [inside,charge]

theorem usage (p : Has g e t d) (i : Nat) : i ∈ d ↔ occurs e i ∧ charged g i := by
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
  | perm _ v ih => exact v.mem_iff.symm.trans (ih i)
  | _ => simp [occurs]

theorem rehide (p : Has g e a d) (q : Has g e t r) (w : Hidden g d) : Hidden g r :=
  fun i hi => w i ((usage p i).mpr ((usage q i).mp hi))

theorem unpack (p : Emit g (.unpack (.pair a x y) e) u) :
    ∃ r, Steps u r ∧ Emit g (openPair e x y) r := by
  cases p with
  | unpack pkg pair cont =>
    have eq := last pkg
    simp only [Last] at eq
    subst a
    obtain ⟨_,_,l,sl,cl,r,sr,cr,_⟩ := invertPair pkg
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


inductive EvalStep : Expr → Expr → Prop where
  | beta {b : Binder} {a e x : Expr} : EvalStep (.app (.lam b a e) x) (instantiate e x)
  | split {a x y e : Expr} : EvalStep (.unpack (.pair a x y) e) (openPair e x y)
  | fn {x : Expr} : EvalStep f f' → EvalStep (.app f x) (.app f' x)
  | pkg {e : Expr} : EvalStep v v' → EvalStep (.unpack v e) (.unpack v' e)

theorem typed (step : EvalStep e x) (v : Has g e a d) : Has g x a d := by
  induction step generalizing g a d with
  | beta => exact preserve v
  | split => exact preserveUnpack v
  | fn _ ih =>
    generalize eq : Expr.app _ _ = z at v
    induction v <;> cases eq
    case app.refl s f _ arg c _ => exact .app (ih f) arg s c
    case perm.refl p _ rec => exact (rec rfl).perm p
  | pkg _ ih =>
    generalize eq : Expr.unpack _ _ = z at v
    induction v <;> cases eq
    case unpack.refl ret _ p _ body _ => exact .unpack (ih p) ret body
    case perm.refl p _ rec => exact (rec rfl).perm p

theorem simulate (step : EvalStep e x) (v : Has g e a d) (p : Emit g e u) :
    ∃ r, Steps u r ∧ Emit g x r := by
  induction step generalizing g a d u with
  | split => exact unpack p
  | beta =>
    generalize eq : Expr.app _ _ = z at v p
    induction v <;> cases eq
    case perm.refl _ _ rec => exact rec rfl p
    case app.refl s f _ arg c _ =>
      obtain ⟨rfl,rfl,_⟩ := invertLam f
      cases p with
      | app hf z body i =>
        obtain ⟨rfl,_,_⟩ := invertLam hf
        exact keep body z arg s c i
      | skip hf z h w body =>
        obtain ⟨rfl,_,_⟩ := invertLam hf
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

inductive Runs : Expr → Expr → Prop where
  | done {x : Expr} : Runs x x
  | more {x y z : Expr} : EvalStep x y → Runs y z → Runs x z

theorem forward (run : Runs e x) (v : Has g e a d) (p : Emit g e u) :
    Has g x a d ∧ ∃ r, Steps u r ∧ Emit g x r := by
  induction run generalizing u with
  | done => exact ⟨v,_,.done,p⟩
  | more s _ ih =>
    obtain ⟨_,first,out⟩ := simulate s v p
    obtain ⟨q,_,rest,lastOut⟩ := ih (typed s v) out
    exact ⟨q,_,first.thenDo rest,lastOut⟩

open Checker
theorem checkedRun (ok : project fuel c = .ok (a,some u)) (run : Runs (raw c) x) :
    Accept [] x a ∧ ∃ r, Steps u r ∧ Emit [] x r := by
  obtain ⟨⟨wf,_,v,all⟩,p⟩ := project_sound ok
  obtain ⟨q,w⟩ := forward run v p
  exact ⟨⟨wf,_,q,all⟩,w⟩

theorem rechecked (ok : project fuel c = .ok (a,some u)) (run : Runs (raw c) (raw c'))
    (again : project fuel' c' = .ok (t,some y)) : Steps u y := by
  obtain ⟨_,_,path,out⟩ := checkedRun ok run
  rw [unique out (project_sound again).2] at path
  exact path

-- Weak head observations. Fields and lambda bodies are not evaluated here.
inductive Value : Expr → Prop where
  | sort : Value (.sort v)
  | nat : Value (.const "Nat")
  | pi : Value (.pi k param dom cod)
  | sigma : Value (.sigma l r dom cod)
  | lam : Value (.lam param dom body)
  | pair : Value (.pair ann fst snd)

theorem noPairFn (v : Has g (.pair a x y) (.pi k b e t) d) : False := by
  generalize eq : Expr.pair a x y = z at v
  generalize ty : Expr.pi k b e t = u at v
  induction v <;> cases eq
  case pair => cases ty
  case perm _ _ ih => exact ih rfl ty

theorem progress (v : Has [] e a d) : Value e ∨ ∃ z, EvalStep e z := by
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
  | app f _ _ _ ih _ =>
    right
    rcases ih eq with w | ⟨_,step⟩
    · have h := last f
      cases w <;> simp [Last,Examples.U] at h
      · exact ⟨_,.beta⟩
      · exact (noPairFn f).elim
    · exact ⟨_,.fn step⟩
  | unpack p _ _ ih _ _ =>
    right
    rcases ih eq with w | ⟨_,step⟩
    · have h := last p
      cases w <;> simp [Last,Examples.U] at h
      exact ⟨_,.split⟩
    · exact ⟨_,.pkg step⟩


-- Different source substitutions agreeing on emitted variables cannot
-- change the target. Neither substitution may redirect live linear demand
-- through erased slots.
theorem erasedAgreement {σ τ δ : Sub} {m n : Nat → Bag}
    (body : Emit g e u)
    (left : Inst g h σ δ m) (right : Inst g h τ δ n)
    (outL : Emit h (subst σ e) l) (outR : Emit h (subst τ e) r) :
    l = r :=
  (unique outL (substitute body left)).trans (unique (substitute body right) outR)

-- R3 applies to the exact artifact, including terms with no raw derivation.
theorem elaboratedRun (v : Elab.Artifact c) {p : {r // Emit [] v.term r}}
    (_out : v.output = some p)
    (run : Runs v.term x) : Accept [] x v.ty ∧ ∃ r, Steps p.val r ∧ Emit [] x r := by
  obtain ⟨wf,_,h,all⟩ := v.sound
  obtain ⟨t,rest⟩ := forward run h p.property
  exact ⟨⟨wf,_,t,all⟩,rest⟩

end Yuta.Pilot.Simulation
