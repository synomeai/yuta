import Yuta.Surface.Kernel

/-! Every accepted term over a module without holes runs on `Surface.Machine`,
and shows what the kernel shows. The names of the module are slots like the
bound ones, so a definition, an argument and the value under a visible redex
are one case. The proof follows `t` with every body in its place, which is
strongly normalizing: what `t` reads is a part of that term. -/
namespace Surface.Machine
open Yuta.Term Yuta.Term.Expr Yuta.Observation Yuta.Metatheory
open Yuta.Metatheory.Compute (Under Upto reduct)
open Yuta.Admission (Fams Scope Admit Hands Branches Table place placeAll Item Built TermOK)
open Yuta.Typing (Types Insts Arms Elimination TypeOf Has Idle)
open YutaUsage (Mode Fits)

variable {D : Fams}

/-- `a` is `b` or a part of it. -/
inductive Inside : Expr → Expr → Prop where
  | refl : Inside a a
  | tail : Inside a b → Child b c → Inside a c

theorem Inside.trans {a b c} (h : Inside a b) (k : Inside b c) : Inside a c := by
  induction k with
  | refl => exact h
  | tail _ c ih => exact .tail ih c

theorem childRun {a b : Expr} (c : Child a b) (s : Sub) : ∃ s', Child (run s' a) (run s b) := by
  cases c with
  | piL => exact ⟨s,by rw [runPi]; exact .piL⟩
  | piR => exact ⟨up s,by rw [runPi]; exact .piR⟩
  | lamL => exact ⟨s,by rw [runLam]; exact .lamL⟩
  | lamR => exact ⟨up s,by rw [runLam]; exact .lamR⟩
  | sigmaL => exact ⟨s,by rw [runSigma]; exact .sigmaL⟩
  | sigmaR => exact ⟨up s,by rw [runSigma]; exact .sigmaR⟩
  | appL => exact ⟨s,by rw [runApp]; exact .appL⟩
  | appR => exact ⟨s,by rw [runApp]; exact .appR⟩
  | packS => exact ⟨s,by rw [runPack]; exact .packS⟩
  | packL => exact ⟨s,by rw [runPack]; exact .packL⟩
  | packR => exact ⟨s,by rw [runPack]; exact .packR⟩
  | splitX => exact ⟨s,by rw [runSplit]; exact .splitX⟩
  | splitM => exact ⟨up s,by rw [runSplit]; exact .splitM⟩
  | splitT => exact ⟨up (up s),by rw [runSplit]; exact .splitT⟩
  | fam h => exact ⟨s,by rw [runFam]; exact .fam (List.mem_map_of_mem h)⟩
  | intro h => exact ⟨s,by rw [runIntro]; exact .intro (List.mem_map_of_mem h)⟩
  | elimM => exact ⟨s,by rw [runElim]; exact .elimM⟩
  | elimB h => exact ⟨s,by rw [runElim]; exact .elimB (List.mem_map_of_mem h)⟩
  | elimX => exact ⟨s,by rw [runElim]; exact .elimX⟩

theorem withinRun {a b : Expr} (w : Inside a b) : ∀ s, ∃ s', Inside (run s' a) (run s b) := by
  induction w with
  | refl => exact fun s => ⟨s,.refl⟩
  | tail _ c ih =>
    intro s
    obtain ⟨r,c⟩ := childRun c s
    obtain ⟨q,w⟩ := ih r
    exact ⟨q,w.tail c⟩

/-- What a name stands for is a part of every term that asks for the name. -/
theorem occurs (s : Sub) (t : Expr) : ∀ i, Reads t i → ∃ r, Inside (run r (s i)) (place s t) := by
  have here : ∀ (x : Expr), ∃ r, Inside (run r x) x := fun x => ⟨Expr.var,by rw [idRun]; exact .refl⟩
  have deeper : ∀ {x e : Expr}, (∃ r, Inside (run r (lift 1 x)) e) → ∃ r, Inside (run r x) e := by
    rintro x e ⟨r,w⟩; rw [← runShift,runRun] at w; exact ⟨_,w⟩
  have child : ∀ {x a b : Expr}, Child a b → (∃ r, Inside (run r x) a) → ∃ r, Inside (run r x) b := fun c ⟨r,w⟩ => ⟨r,w.tail c⟩
  induction s, t using place.induct (motive_2 := fun s xs => ∀ i, ∀ x ∈ xs, Reads x i → ∃ r, Inside (run r (s i)) (place s x)) with
  | case1 s j => intro i h; rw [readsVar] at h; subst h; rw [place]; exact here _
  | case2 | case3 => intro i h; simp [Reads,free] at h
  | case4 s k b a e x y =>
    intro i h; rw [place]
    rcases readsPi.mp h with h | h
    · exact child .piL (x i h)
    · exact child .piR (deeper (y (i+1) h))
  | case5 s k b a e x y =>
    intro i h; rw [place]
    rcases readsLam.mp h with h | h
    · exact child .lamL (x i h)
    · exact child .lamR (deeper (y (i+1) h))
  | case6 s b c a e x y =>
    intro i h; rw [place]
    rcases readsSigma.mp h with h | h
    · exact child .sigmaL (x i h)
    · exact child .sigmaR (deeper (y (i+1) h))
  | case7 s k b a e x ih1 ih2 =>
    intro i h; rw [place]
    rcases readsRedex.mp h with h | ⟨z,h⟩
    · exact ih2 (i+1) h
    · obtain ⟨r,w⟩ := ih1 i h
      obtain ⟨q,v⟩ := ih2 0 z
      obtain ⟨r',w⟩ := withinRun w q
      rw [runRun] at w
      exact ⟨_,w.trans v⟩
  | case8 s f x no y z =>
    intro i h; rw [place.eq_8 _ _ _ no]
    rcases (readsApp (by cases f <;> first | rfl | exact absurd rfl (no _ _ _ _))).mp h with h | h
    · exact child .appL (y i h)
    · exact child .appR (z i h)
  | case9 s a x y u v w =>
    intro i h; rw [place]
    rcases readsPack.mp h with h | h | h
    · exact child .packS (u i h)
    · exact child .packL (v i h)
    · exact child .packR (w i h)
  | case10 s x m t u v w =>
    intro i h; rw [place]
    rcases readsSplit.mp h with h | h | h
    · exact child .splitX (u i h)
    · exact child .splitM (deeper (v (i+1) h))
    · exact child .splitT (deeper (deeper (w (i+2) h)))
  | case11 s k xs u =>
    intro i h; rw [place,Yuta.Admission.placeMap]
    obtain ⟨x,m,h⟩ := readsFam.mp h
    exact child (.fam (List.mem_map_of_mem m)) (u i x m h)
  | case12 s k j xs u =>
    intro i h; rw [place,Yuta.Admission.placeMap]
    obtain ⟨x,m,h⟩ := readsIntro.mp h
    exact child (.intro (List.mem_map_of_mem m)) (u i x m h)
  | case13 s k p m bs x u v w =>
    intro i h; rw [place,Yuta.Admission.placeMap]
    rcases readsElim.mp h with h | h | ⟨b,n,h⟩
    · exact child .elimX (w i h)
    · exact child .elimM (u i h)
    · exact child (.elimB (List.mem_map_of_mem n)) (v i b n h)
  | case14 => rename_i m _; cases m
  | case15 s x xs u v =>
    rename_i i y m h
    rcases List.mem_cons.mp m with rfl | m
    · exact u i h
    · exact v i y m h

theorem Inside.upto {a b : Expr} (w : Inside a b) : Upto a b := by
  induction w with
  | refl => exact .inl rfl
  | tail _ c ih => exact .inr (ih.under (.single (.inr c)))

/-! ### What is read at run time -/

/-- The second channel counts the uses at run time. -/
def used (u : Uses) (i : Nat) := (u i).get 1 ≠ 0

open YutaUsage (Q)
theorem used.left {u v i} (h : used u i) : used (plus u v) i :=
  Q.nonzero (Q.le_add _ _) h
theorem used.right {u v i} (h : used v i) : used (plus u v) i := by
  rw [plusComm]
  exact h.left

theorem liveWeight {b : Mode} : b.live = true ↔ b.weight.get 1 ≠ 0 := by
  cases b with
  | index | copied => decide
  | pass b => cases b <;> decide

theorem used.scale {b : Mode} {u i} (l : b.live = true) (h : used u i) : used (times b.weight u) i :=
  Q.nonzero (Q.le_mul (liveWeight.mp l) _) h

theorem live_consumes {b : Mode} (l : b.live = true) : b.consumes = true :=
  b.consumes_iff.mpr (Q.nonzero (b.weight.ordered 0 1 (by decide)) (liveWeight.mp l))

theorem fitsLive {b : Mode} {u : Uses} (f : YutaUsage.Fits b (u 0)) (h : used u 0) : b.live = true :=
  liveWeight.mpr (Q.nonzero (f 1).2 h)

theorem used.pays {ms w k i} (p : Pays ms w k) (h : used w i) : used k i :=
  Q.nonzero (p i 1).le h

/-- Slots that are read at run time: `t` asks for them and pays for them. -/
def Asked (S : Scope) (t : Expr) (u : Uses) (i : Nat) : Prop := used u i ∧ Reads t i ∧ i < S.names.length

/-! ### Values and the terms they stand for -/

def former : Expr → Bool
  | .univ _ | .pi .. | .sigma .. | .fam .. => true
  | _ => false

/-- Computational laws needed by the normalization proof. Closure bodies
may be executable functions. No injectivity or syntax for bodies is required. -/
structure Execution (Body : Type) where
  ops : Native.Ops Body
  eval : Nat → List (WithBody Body) → Body → E (WithBody Body)
  branch : Nat → List (WithBody Body) → Routes → List Body → WithBody Body → E (WithBody Body)
  empty : ∀ n g, eval (n+1) g ops.empty = .ok .absent
  slot : ∀ n g i, eval (n+1) g (ops.var i) = .ok (g[i]?.getD .absent)
  close : ∀ n g b, eval (n+1) g (ops.fn b) = .ok (.fn g b)
  beta : ∀ b a, ops.beta b a = ops.call (ops.fn b) a
  call : ∀ n g f x, eval (n+1) g (ops.call f x) = Eval.binary (eval n g) (enter (eval n)) f x
  pair : ∀ n g l r x y, eval (n+1) g (ops.pair l r x y) =
    Eval.binary (eval n g) (fun a b => pure (.pair l r a b)) x y
  split : ∀ n g x b, eval (n+1) g (ops.split x b) =
    Eval.split (eval n) g x b fun v next => match v with
      | .pair _ _ a b => next a b
      | _ => pure .absent
  node : ∀ n g k i xs, eval (n+1) g (ops.node k i xs) =
    (xs.mapM (eval n g) >>= fun vs => pure (.node k i vs))
  elim : ∀ n g p bs x, eval (n+1) g (ops.elim p bs x) = (eval n g x >>= branch n g p bs)
  skip : ∀ n g p bs, branch (n+1) g p bs .absent = .ok .absent
  select : ∀ n g p bs k j xs, branch (n+1) g p bs (.node k j xs) =
    Eval.select p bs j (fun _ => pure .absent) fun bits arm =>
      Eval.applyArm (eval n g) (Val.strictFields (enter (eval n)) (branch n g p bs)) arm xs bits

abbrev reference : Execution Code where
  ops := Native.instructions
  eval := evalAt
  branch := dispatchAt
  empty := by intros; rw [evalAt,evalWith]; rfl
  slot := by intros; rw [evalAt,evalWith]; rfl
  close := by intros; rw [evalAt,evalWith]; rfl
  beta := by intros; rfl
  call := by intros; rw [evalAt,evalWith]; rfl
  pair := by intros; rw [evalAt,evalWith]; rfl
  split := by
    intros; rw [evalAt,evalWith]; simp only [Code.layer, Native.instructions]
    apply congrArg; funext v k; cases v <;> rfl
  node := by intros; rw [evalAt,evalWith]; rfl
  elim := by intros; rw [evalAt,evalWith]; rfl
  skip := by intros; simp only [dispatchAt,dispatchWith]; rfl
  select := by intros; rw [dispatchAt,dispatchWith]; rfl

variable {Body : Type} {R : Execution Body}

/-- `v` is what the machine has for the closed term `t`. With `on = true` it
exists at run time. A function keeps its scope: the code of the body is made for
`live`, and every slot that the body asks for holds its value. -/
inductive HoldsFor (R : Execution Body) (D : Fams) : Bool → (WithBody Body) → Expr → Prop where
  | absent : HoldsFor R D false .absent t
  | type : Star t a → former a = true → HoldsFor R D on .absent t
  | node {f : Yuta.Typing.Decl} {row : Row} : Star t (.intro k j xs) → D.sig.find k = some f → f.shape.rows[j]? = some row →
      row.fields.length = xs.length → vs.length = xs.length →
      (∀ (i : Nat) (b : Field) x v, row.fields[i]? = some b → xs[i]? = some x → vs[i]? = some v →
        HoldsFor R D (on && (b.binding k).mode.live) v x) → HoldsFor R D on (.node k j vs) t
  | pair {b c : Mode} : Star t (.pack (.sigma b c A B) x y) → HoldsFor R D (on && b.live) v x → HoldsFor R D (on && c.live) w y →
      HoldsFor R D on (.pair b.live c.live v w) t
  | fn {S : Scope} {r : Sub} {u : Uses} : Star t (place (run r ∘ S.sub) (.lam k b A e)) →
      Generates R.ops D.sig (S.bind ⟨b,S.at_ A⟩) (b.live::live) e c →
      (∀ (i : Nat) (v : (WithBody Body)), g[i]? = some v → HoldsFor R D false v (run r (S.sub i))) →
      Yuta.Typing.Maps D.sig r S.ctx [] → Admit D (S.bind ⟨b,S.at_ A⟩) on e u → (on = true → Fits b (u 0)) →
      (∀ i, on = true → Asked (S.bind ⟨b,S.at_ A⟩) e u (i+1) → live[i]? = some true ∧ i < g.length) →
      (∀ (i : Nat) (v : (WithBody Body)), on = true → Asked (S.bind ⟨b,S.at_ A⟩) e u (i+1) → g[i]? = some v → HoldsFor R D true v (run r (S.sub i))) →
      HoldsFor R D on (.fn g c) t

/-- What need not run is accepted as well. -/
theorem idleAdmit {S on t u} (a : Admit D S on t u) : ∃ v, Admit D S false t v := by
  induction a using Admit.induct
    (motive_2 := fun S _ ms xs _ _ => ∃ v, Hands D S false ms xs v)
    (motive_3 := fun S _ n key cs _ _ => ∃ qs, Branches D S false n key cs qs) with
  | var l => exact ⟨_,.useVar l⟩
  | univ => exact ⟨_,.useUniv⟩
  | pi q a b _ _ => exact ⟨_,.usePi q a b⟩
  | sigma q q' a b _ _ => exact ⟨_,.useSigma q q' a b⟩
  | lam q a _ _ _ y => obtain ⟨_,y⟩ := y; exact ⟨_,.useLam q a y nofun⟩
  | redex q ty arg gives w _ _ _ _ x y => obtain ⟨_,x⟩ := x; obtain ⟨_,y⟩ := y; exact ⟨_,.redex q ty arg gives w (by simpa using x) y nofun⟩
  | app no f _ _ gives x y => obtain ⟨_,x⟩ := x; obtain ⟨_,y⟩ := y; exact ⟨_,.useApp no f x (by simpa using y) gives⟩
  | pack v a _ _ q q' _ x y => obtain ⟨_,x⟩ := x; obtain ⟨_,y⟩ := y; exact ⟨_,.usePack v a (by simpa using x) (by simpa using y) q q'⟩
  | split f ty _ m _ _ x _ z => obtain ⟨_,x⟩ := x; obtain ⟨_,z⟩ := z; exact ⟨_,.split f ty x m z nofun⟩
  | fam f a q _ => exact ⟨_,.useFam f a q⟩
  | intro f t _ q x => obtain ⟨_,x⟩ := x; exact ⟨_,.useIntro f t x q⟩
  | elim f lp lb m _ _ _ x z => obtain ⟨_,x⟩ := x; obtain ⟨_,z⟩ := z; exact ⟨_,.useElim f lp lb m x z⟩
  | nil => exact ⟨_,.useNil⟩
  | cons _ q _ x y => obtain ⟨_,x⟩ := x; obtain ⟨_,y⟩ := y; exact ⟨_,.useCons (by simpa using x) q y⟩
  | empty => exact ⟨_,.useEmpty⟩
  | branch s _ _ x y => obtain ⟨_,x⟩ := x; obtain ⟨_,y⟩ := y; exact ⟨_,.useBranch s x y⟩

theorem HoldsFor.loose {on v t} (h : HoldsFor R D on v t) : HoldsFor R D false v t := by
  induction h with
  | absent => exact .absent
  | type a b => exact .type a b
  | node a b c e l _ ih => exact .node a b c e l ih
  | pair a _ _ l r => exact .pair a l r
  | fn a b _ m ad _ _ _ ih => obtain ⟨_,ad⟩ := idleAdmit ad; exact .fn a b ih m ad nofun nofun nofun

theorem HoldsFor.less {on b v t} (h : HoldsFor R D on v t) : HoldsFor R D (on && b) v t := by
  cases b
  · rw [Bool.and_false]; exact h.loose
  · rwa [Bool.and_true]

theorem HoldsFor.back {on v t u} (h : HoldsFor R D on v u) (p : Star t u) : HoldsFor R D on v t := by
  cases h with
  | absent => exact .absent
  | type a b => exact .type (p.trans a) b
  | node a b c e l i => exact .node (p.trans a) b c e l i
  | pair a l r => exact .pair (p.trans a) l r
  | fn a b h1 h2 h3 h4 h5 h6 => exact .fn (p.trans a) b h1 h2 h3 h4 h5 h6

/-- What a frame `g` holds for code made with `live`, when `P` is read. The
entries without a body stand for closed terms by `r`. -/
structure FrameFor (R : Execution Body) (D : Fams) (on : Bool) (live : List Bool) (g : List (WithBody Body)) (S : Scope) (r : Sub) (P : Nat → Prop) : Prop where
  loose : ∀ (i : Nat) (v : (WithBody Body)), g[i]? = some v → HoldsFor R D false v (run r (S.sub i))
  typed : Yuta.Typing.Maps D.sig r S.ctx []
  slot : ∀ i, on = true → P i → live[i]? = some true ∧ i < g.length
  full : ∀ (i : Nat) (v : (WithBody Body)), on = true → P i → g[i]? = some v → HoldsFor R D true v (run r (S.sub i))

theorem FrameFor.use {on on' live g S r P P'} (f : FrameFor R D on live g S r P) (o : on' = true → on = true)
    (h : on' = true → ∀ i, P' i → P i) : FrameFor R D on' live g S r P' :=
  ⟨f.loose,f.typed,fun i e k => f.slot i (o e) (h e i k),fun i v e k => f.full i v (o e) (h e i k)⟩

theorem bindPut (r s : Sub) (x : Expr) : run (Yuta.Metatheory.Sub.put r x) ∘ up s = Yuta.Metatheory.Sub.put (run r ∘ s) x := by
  funext i
  cases i with
  | zero => simp only [Function.comp,up,runVar]; rfl
  | succ i => simp only [Function.comp,up,snocLift]; rfl

theorem betaPlace (s : Sub) (x e : Expr) : Yuta.Term.subst [x] (place (up s) e) = place (Yuta.Metatheory.Sub.put s x) e := by
  rw [← runPlug,Yuta.Admission.runPlace]
  congr 1; funext i
  cases i with
  | zero => rw [Function.comp_apply,up,runVar]; rfl
  | succ i => rw [Function.comp_apply,up,runPlug]; exact Yuta.Typing.dropOne _ _

/-- One more slot, for a binder. -/
theorem FrameFor.push {on live g S r P v x b} (f : FrameFor R D on live g S r P)
    (hv : HoldsFor R D (on && b.mode.live) v x) (ty : Types D.sig [] x (run r b.ty)) {P' : Nat → Prop} (next : ∀ i, P' (i+1) → P i)
    (l : on = true → P' 0 → b.mode.live = true) {bit} (hb : b.mode.live = true → bit = true) :
    FrameFor R D on (bit::live) (v::g) (S.bind b) (Yuta.Metatheory.Sub.put r x) P' := by
  have at_ : ∀ i, run (Yuta.Metatheory.Sub.put r x) ((S.bind b).sub i) = Yuta.Metatheory.Sub.put (run r ∘ S.sub) x i := fun i => congrFun (bindPut r S.sub x) i
  refine ⟨?_,f.typed.snoc ty,?_,?_⟩
  · intro i w e
    rw [at_]
    cases i with
    | zero => cases e; exact hv.loose
    | succ i => exact f.loose i w (by simpa using e)
  · intro i o k
    cases i with
    | zero => exact ⟨by simp [hb (l o k)],by simp⟩
    | succ i => simpa using f.slot i o (next i k)
  · intro i w o k e
    rw [at_]
    cases i with
    | zero => cases e; rw [o,l o k] at hv; exact hv
    | succ i => exact f.full i w o (next i k) (by simpa using e)

/-- One more slot, for a name with a body. -/
theorem FrameFor.given {on live g S r P v x} {m : Mode} (f : FrameFor R D on live g S r P) (hv : HoldsFor R D false v (run r x)) {P' : Nat → Prop}
    (next : ∀ i, P' (i+1) → P i) (now : on = true → P' 0 → m.live = true ∧ HoldsFor R D true v (run r x)) :
    FrameFor R D on (m.live::live) (v::g) (S.put m x) r P' := by
  refine ⟨?_,f.typed,?_,?_⟩
  · intro i w e
    cases i with
    | zero => cases e; exact hv
    | succ i => exact f.loose i w (by simpa using e)
  · intro i o k
    cases i with
    | zero => exact ⟨by simp [(now o k).1],by simp⟩
    | succ i => simpa using f.slot i o (next i k)
  · intro i w o k e
    cases i with
    | zero => cases e; exact (now o k).2
    | succ i => exact f.full i w o (next i k) (by simpa using e)

/-! ### Typing closed terms -/

theorem formerType {g a t} (h : former a = true) (j : Types D.sig g a t) : ∃ l, Join t (.univ l) := by
  obtain ⟨b,o,p⟩ := j.origin
  cases a <;> simp only [former,Bool.false_eq_true] at h <;> cases o <;> exact ⟨_,p.symm⟩

theorem noType {t a ty b h} (sig : Yuta.Typing.Tidy D.sig) (p : Star t a) (f : former a = true) (j : Types D.sig [] t ty)
    (v : Join ty b) (e : Canonical.head b = some h) (n : h ≠ (0,"")) : False := by
  obtain ⟨l,k⟩ := formerType f (Yuta.Typing.multiType sig j p)
  exact n (Canonical.Join.head (v.symm.trans k) e rfl)

/-! ### Runs that end -/

/-- From some depth on, `r` answers with one value, and `P` holds of it. -/
def Runs (r : Nat → E α) (P : α → Prop) := ∃ v, P v ∧ ∃ n, ∀ m ≥ n, r m = .ok v

theorem Runs.of {P : α → Prop} {v} (h : P v) : Runs (fun _ => .ok v) P := ⟨v,h,0,fun _ _ => rfl⟩

theorem Runs.succ {r : Nat → E α} {P} (h : Runs (fun n => r (n+1)) P) : Runs r P := by
  obtain ⟨v,p,n,h⟩ := h
  refine ⟨v,p,n+1,fun m le => ?_⟩
  obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  exact h m (by omega)

theorem Runs.bind {a : Nat → E α} {f : Nat → α → E β} {P Q} (h : Runs a P)
    (k : ∀ v, P v → Runs (fun n => f n v) Q) : Runs (fun n => a n >>= f n) Q := by
  obtain ⟨v,p,n,h⟩ := h
  obtain ⟨w,q,m,k⟩ := k v p
  exact ⟨w,q,max n m,fun l le => by simp only [h l (by omega)]; exact k l (by omega)⟩

theorem Runs.mono {r : Nat → E α} {P Q : α → Prop} (h : Runs r P) (k : ∀ v, P v → Q v) : Runs r Q := by
  obtain ⟨v,p,n,h⟩ := h; exact ⟨v,k v p,n,h⟩


/-- Every way to evaluate `T`: as a term over a scope, with closed terms for its names. -/
def EvalsFor (R : Execution Body) (D : Fams) (T : Expr) := ∀ on live g S r u t c a, place (run r ∘ S.sub) t = T → Generates R.ops D.sig S live t c →
  Types D.sig [] T a → Admit D S on t u → FrameFor R D on live g S r (Asked S t u) →
  Runs (fun m => R.eval m g c) (HoldsFor R D on · T)

theorem redBeta {k b a} (s : Sub) (x e : Expr) : Red (.app (.lam k b a (place (up s) e)) x) (place (Yuta.Metatheory.Sub.put s x) e) := by
  rw [← betaPlace]; exact .beta

theorem enterRuns (sig : Yuta.Typing.Tidy D.sig) {T f x a vf vx on} {b : Mode} (ih : ∀ t, Under t T → EvalsFor R D t)
    (j : Types D.sig [] (.app f x) a) (up' : Upto (.app f x) T) (hf : HoldsFor R D on vf f) (hx : HoldsFor R D (on && b.live) vx x)
    (mode : ∃ ty k c e, Types D.sig [] f ty ∧ Join ty (.pi k b c e)) :
    Runs (fun m => enter (R.eval m) vf vx) (HoldsFor R D on · (.app f x)) := by
  obtain ⟨k,b1,A,B,jf,jx⟩ := Yuta.Typing.Has.app ⟨_,j⟩
  obtain rfl : b = b1 := by
    obtain ⟨_,_,_,_,j1,e1⟩ := mode
    exact (e1.symm.trans (Yuta.Typing.typeUnique j1 jf)).pi.2.1
  cases hf with
  | absent => exact .of .absent
  | type p h => exact (noType sig p h jf (.refl _) rfl (by simp)).elim
  | node p =>
    obtain ⟨_,_,_,_,_,q⟩ := (Yuta.Typing.multiType sig jf p).form
    cases Canonical.Join.head q rfl rfl
  | pair p =>
    obtain ⟨_,_,_,_,q,_,r⟩ := (Yuta.Typing.multiType sig jf p).form
    cases Canonical.Join.head (q.symm.trans r) rfl rfl
  | @fn _ k' b' A' e live c g _ S r u p gen loose typed ad fits slot full =>
    rw [place] at p
    obtain ⟨_,_,q⟩ := (Yuta.Typing.multiType sig jf p).form
    obtain ⟨_,rfl,dom,_⟩ := q.pi
    have whole := (Compute.starApp p (.refl (t := x))).trans (.cons (redBeta (run r ∘ S.sub) x e).par .refl)
    have fr : FrameFor R D on live g S r (fun i => Asked (S.bind ⟨b',S.at_ A'⟩) e u (i+1)) := ⟨loose,typed,slot,full⟩
    refine (ih _ ((Upto.star (Compute.starApp p .refl)).over (reduct (redBeta (run r ∘ S.sub) x e)) |> up'.over) on _ _ _ _ u e c a
      (by rw [← bindPut]; rfl) gen (Yuta.Typing.multiType sig j whole) ad
      (fr.push (b := ⟨b',S.at_ A'⟩) hx (by rw [show run r (S.at_ A') = place (run r ∘ S.sub) A' from Yuta.Admission.runPlace ..]; exact jx.conv dom.symm)
        (fun _ h => h) (fun o l => fitsLive (fits o) l.1) (fun h => h))).mono fun v h => h.back whole

/-! ### Case analysis -/

theorem memApps {f x : Expr} {xs : List Expr} (h : x ∈ xs) : Upto x (apps f xs) := by
  induction xs generalizing f with
  | nil => cases h
  | cons y xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .part .appR (Upto.head _ _)
    · exact ih h

theorem appsAppend (f : Expr) (xs ys : List Expr) : apps f (xs ++ ys) = apps (apps f xs) ys := by simp [apps]

/-- What the arm is given: values for the arguments `xs`, whose binders are
`bs`. A result of the recursion is only known to end. -/
inductive FedFor (R : Execution Body) (D : Fams) (on : Bool) (again : Nat → (WithBody Body) → E (WithBody Body)) :
    List ((WithBody Body) × Bool) → Ctx → List Expr → Prop where
  | nil : FedFor R D on again [] [] []
  | one : HoldsFor R D (on && b.mode.live) v x → FedFor R D on again vs bs xs →
      FedFor R D on again ((v,false)::vs) (b::bs) (x::xs)
  | two : HoldsFor R D (on && b.mode.live) v x →
      Runs (fun m => again m v) (HoldsFor R D (on && c.mode.live) · y) → FedFor R D on again vs bs xs →
      FedFor R D on again ((v,true)::vs) (b::c::bs) (x::y::xs)

theorem feedRuns (sig : Yuta.Typing.Tidy D.sig) {T on again vs bs xs} (ih : ∀ t, Under t T → EvalsFor R D t)
    (fed : FedFor R D on again vs bs xs) : ∀ {seen f vf r}, Insts D.sig [] seen bs xs →
      Types D.sig [] f (Yuta.Term.subst seen (arrows bs r)) → HoldsFor R D on vf f → Under (apps f xs) T →
      Runs (fun m => feed (enter (R.eval m)) (again m) vf vs) (HoldsFor R D on · (apps f xs)) := by
  have next : ∀ {seen f x b bs r}, Types D.sig [] x (Yuta.Term.subst seen (Binder.ty b)) →
      Types D.sig [] f (Yuta.Term.subst seen (arrows (b::bs) r)) →
      Types D.sig [] (.app f x) (Yuta.Term.subst (x::seen) (arrows bs r)) ∧
      ∃ ty k c e, Types D.sig [] f ty ∧ Join ty (.pi k b.mode c e) := by
    intro seen f x b bs r hx fn
    rw [← runPlug,show arrows (b::bs) r = .pi .once b.mode b.ty (arrows bs r) from rfl,runPi,runPlug] at fn
    have j := Yuta.Typing.Derivation.app (conversion := true) fn (.refl _) (x := x) (.cons (by simpa using hx) .nil)
    rw [openOne] at j
    exact ⟨j,_,_,_,_,fn,.refl _⟩
  induction fed with
  | nil => intro _ _ _ _ _ _ hf _; exact .of hf
  | one h _ rec =>
    intro seen f vf r inst fn hf un
    cases inst with
    | cons hx rest =>
      obtain ⟨j,mode⟩ := next hx fn
      simp only [feed,Eval.field,Bool.false_eq_true,ite_false]
      exact (enterRuns sig ih j ((Upto.head _ _).under un |> .inr) hf h mode).bind fun w hw => rec rest j hw un
  | two h rn _ rec =>
    intro seen f vf r inst fn hf un
    cases inst with
    | cons hx rest =>
      cases rest with
      | cons hy rest =>
        obtain ⟨j,mode⟩ := next hx fn
        obtain ⟨j2,mode2⟩ := next hy j
        simp only [feed,Eval.field,ite_true]
        refine (enterRuns sig ih j ((Upto.part .appL (Upto.head _ _)).under un |> .inr) hf h mode).bind fun w hw => ?_
        exact rn.bind fun y hy => (enterRuns sig ih j2 ((Upto.head _ _).under un |> .inr) hw hy mode2).bind
          fun z hz => rec rest j2 hz un

/-- The parameters come first. They do not exist at run time. -/
theorem feedParams (sig : Yuta.Typing.Tidy D.sig) {T on} {again : Nat → (WithBody Body) → E (WithBody Body)} (ih : ∀ t, Under t T → EvalsFor R D t) {k a} :
    ∀ {Ps ps ys : List Expr} {vs : List (WithBody Body)} {seen past f vf}, Types D.sig [] f (Yuta.Typing.given k seen Ps ps a) →
      Insts D.sig [] past (Ps.map Binder.index) ys → Yuta.Typing.Meet seen past → Yuta.Typing.Meet ps ys → vs.length = ys.length →
      (∀ (i : Nat) x v, ys[i]? = some x → vs[i]? = some v → HoldsFor R D false v x) → HoldsFor R D on vf f → Under (apps f ys) T →
      Runs (fun m => feed (enter (R.eval m)) (again m) vf (vs.map (·,false))) (HoldsFor R D on · (apps f ys))
  | [],_,_,vs,_,_,_,_,_,i,_,_,len,_,hf,_ => by
    cases i
    cases vs with
    | nil => exact .of hf
    | cons => simp at len
  | P::Ps,_,_,vs,_,_,_,_,h,.cons (x := y) x r,m,.cons z zs,len,all,hf,un => by
    cases vs with
    | nil => simp at len
    | cons v vs =>
      rw [Yuta.Typing.given] at h
      have one := Yuta.Typing.Derivation.app (conversion := true) h (.refl _) (.cons (by simpa using x.conv (m.inst P).symm) .nil)
      rw [Yuta.Typing.dropOne] at one
      simp only [List.map_cons,feed,Eval.field,Bool.false_eq_true,ite_false]
      refine (enterRuns (b := .index) sig ih one ((Upto.head _ _).under un |> .inr) hf (by simpa [Mode.live] using all 0 y v rfl rfl) ⟨_,_,_,_,h,.refl _⟩).bind fun w hw => ?_
      have done := feedParams sig (again := again) (vs := vs) ih one r (.cons z m) zs (by simpa using len)
        (fun i x v a b => all (i+1) x v (by simpa using a) (by simpa using b)) hw un
      exact done

theorem feedAppend (call : (WithBody Body) → (WithBody Body) → E (WithBody Body)) (again : (WithBody Body) → E (WithBody Body)) (xs ys : List ((WithBody Body) × Bool)) :
    ∀ f, feed call again f (xs ++ ys) = feed call again f xs >>= fun f => feed call again f ys := by
  induction xs with
  | nil => intro f; rfl
  | cons z xs ih =>
    obtain ⟨x,r⟩ := z
    intro f
    simp only [List.cons_append,feed,Eval.field,bind_assoc]
    congr 1; funext f
    split <;> simp only [ih,bind_assoc]

/-- A field that stays beside the result of the recursion is a live one. -/
theorem kept {on v x} {b : Mode} (h : HoldsFor R D (on && b.live) v x) : HoldsFor R D (on && (keep b).live) v x := by
  unfold keep
  split
  · exact h
  · exact Bool.and_false on ▸ h.loose

theorem fedGrow {on again key p m bs fs bits xs} {vs : List (WithBody Body)} {s out : Branch} (scope : grow key m s fs bits = .ok out)
    (len : fs.length = xs.length) (vl : vs.length = xs.length)
    (has : ∀ (i : Nat) (b : Field) x v, fs[i]? = some b → xs[i]? = some x → vs[i]? = some v →
      HoldsFor R D (on && (b.binding key).mode.live) v x)
    (rec : ∀ (b : Mode) x v, .elim key p m bs x ∈ inputs key p m bs xs bits → HoldsFor R D (on && b.live) v x →
      Runs (fun n => again n v) (HoldsFor R D (on && b.live) · (.elim key p m bs x))) :
    ∃ more, out.ctx.reverse = s.ctx.reverse ++ more ∧
      FedFor R D on again (vs.zip bits) more (inputs key p m bs xs bits) := by
  induction fs generalizing s bits xs vs with
  | nil =>
    cases xs with
    | cons => simp at len
    | nil =>
    cases vs with
    | cons => simp at vl
    | nil =>
    cases bits with
    | cons => simp [grow,throw] at scope
    | nil => rw [grow] at scope; cases scope; exact ⟨[],by simp,.nil⟩
  | cons f fs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
    cases vs with
    | nil => simp at vl
    | cons v vs =>
    have hv := has 0 f x v rfl rfl rfl
    have tail : ∀ (i : Nat) (b : Field) x v, fs[i]? = some b → xs[i]? = some x → vs[i]? = some v →
        HoldsFor R D (on && (b.binding key).mode.live) v x := fun i b x v a b c => has (i+1) _ x v a b c
    cases bits with
    | nil => simp [grow,throw] at scope
    | cons r rs =>
      cases r with
      | false =>
        rw [grow] at scope
        have shape : inputs key p m bs (x::xs) (false::rs) = x::inputs key p m bs xs rs := by simp [inputs]
        rw [shape] at rec ⊢
        obtain ⟨more,e,fed⟩ := ih scope (by simpa using len) (by simpa using vl) tail
          (fun b x v h => rec b x v (List.mem_cons_of_mem _ h))
        exact ⟨s.arg (f.binding key)::more,by simp [e,Branch.push],.one hv fed⟩
      | true =>
        cases f with
        | stored => rw [grow] at scope; contradiction
        | child mode ix =>
          rw [grow] at scope
          have shape : inputs key p m bs (x::xs) (true::rs) =
              x::.elim key p m bs x::inputs key p m bs xs rs := by simp [inputs]
          rw [shape] at rec ⊢
          obtain ⟨more,e,fed⟩ := ih scope (by simpa using len) (by simpa using vl) tail
            (fun b x v h => rec b x v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
          exact ⟨⟨keep mode,(s.arg ⟨mode,.fam key ix⟩).ty⟩::⟨mode,s.ih m ix⟩::more,by simp [e,Branch.push,Binder.descend]; exact ⟨rfl,rfl⟩,
            .two (kept hv) (rec mode x v (by simp) hv) fed⟩

/-- The arms of an analysis and their total usage. -/
def Billed (D : Fams) (S : Scope) (on : Bool) (key : String) (p : Routes) (bs : List Expr) (k : Uses) :=
  ∃ f ps, D.sig.find key = some f ∧ Branches D S on f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps ∧ Bill ps k

theorem armPayment {S on n key cs ps} {k : Uses} (h : Branches D S on n key cs ps) (bill : ∀ q ∈ ps, Yuta.Metatheory.Pays q.1 q.2 k) :
    ∀ {c}, c ∈ cs → ∃ u ms, Admit D S on c.2.2 u ∧ Yuta.Metatheory.Pays ms u k := by
  induction cs generalizing ps with
  | nil => intro c m; cases m
  | cons c cs ih =>
    intro z m
    cases h with
    | useBranch _ a rest =>
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,_,a,bill _ (List.mem_cons_self ..)⟩
      · exact ih rest (fun q m => bill q (List.mem_cons_of_mem _ m)) m

theorem armAt {S on n key cs ps} {k : Uses} (h : Branches D S on n key cs ps) (bill : ∀ q ∈ ps, Yuta.Metatheory.Pays q.1 q.2 k)
    {c} (mem : c ∈ cs) : ∃ u, Admit D S on c.2.2 u ∧ ∀ i, used u i → used k i := by
  obtain ⟨_,_,ad,pay⟩ := armPayment h bill mem
  exact ⟨_,ad,fun _ read => read.pays pay⟩

def FoldsFor (R : Execution Body) (D : Fams) (T : Expr) := ∀ on live g S r k key p M bs cs x w a,
  Expr.elim key p M (bs.map (place (run r ∘ S.sub))) x = T → (∀ (i : Nat) b, bs[i]? = some b → ∃ c, cs[i]? = some c ∧ Generates R.ops D.sig S live b c) → Types D.sig [] T a →
  HoldsFor R D on w x → Billed D S on key p bs k →
  FrameFor R D on live g S r (fun i => used k i ∧ (∃ b ∈ bs, Reads b i) ∧ i < S.names.length) →
  Runs (fun m => R.branch m g p cs w) (HoldsFor R D on · T)

theorem Billed.less {S on key p bs k b} (h : Billed D S on key p bs k) : ∃ k', Billed D S (on && b) key p bs k' ∧ ((on && b) = true → k' = k) := by
  obtain ⟨f,ps,found,br,bill⟩ := h
  cases b with
  | true => rw [Bool.and_true]; exact ⟨k,⟨f,ps,found,br,bill⟩,fun _ => rfl⟩
  | false =>
    rw [Bool.and_false]
    obtain ⟨qs,br⟩ : ∃ qs, Branches D S false f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) qs := by
      generalize f.shape.rows.zipIdx.zip (p.zip bs) = cs at br
      clear found bill
      induction cs generalizing ps with
      | nil => exact ⟨_,.useEmpty⟩
      | cons c cs ih => cases br with | useBranch s a r => obtain ⟨_,a⟩ := idleAdmit a; obtain ⟨_,r⟩ := ih _ r; exact ⟨_,.useBranch s a r⟩
    exact ⟨_,⟨f,qs,found,br,Yuta.Admission.spentBill qs⟩,nofun⟩

theorem foldsAt (sig : Yuta.Typing.Tidy D.sig) {T} (ih : ∀ t, Under t T → EvalsFor R D t) (ihf : ∀ t, Under t T → FoldsFor R D t) :
    FoldsFor R D T := by
  intro on live g S r k key p M bs cs x w a e gen j hw bill fr
  apply Runs.succ
  subst e
  obtain ⟨f,_,ix,el,jx,view⟩ := j.elimination
  have jx := jx.conv view
  cases hw with
  | absent => simp only [R.skip]; exact .of .absent
  | type q h => exact (noType sig q h jx (.refl _) rfl (by simp)).elim
  | pair q =>
    obtain ⟨_,_,_,_,q,_,r⟩ := (Yuta.Typing.multiType sig jx q).form
    cases Canonical.Join.head (q.symm.trans r) rfl rfl
  | fn q =>
    rw [place] at q
    obtain ⟨_,_,q⟩ := (Yuta.Typing.multiType sig jx q).form
    cases Canonical.Join.head q rfl rfl
  | @node _ k' j' xs vs _ f0 row path found tag flen vlen has =>
    have to : Star (.elim key p M (bs.map (place (run r ∘ S.sub))) x) (.elim key p M (bs.map (place (run r ∘ S.sub))) (.intro k' j' xs)) :=
      path.map (.elim key p M _ ·) (fun r => .elim (.same _) (.same _) r)
    have subj := Yuta.Typing.multiType sig jx path
    obtain ⟨_,_,_,_,_,q⟩ := subj.form
    cases Canonical.Join.head q rfl rfl
    cases found.symm.trans el.found
    have lt := (List.getElem?_eq_some_iff.mp tag).choose
    have pj : p[j']? = some (p[j']'(by rw [el.routes]; exact lt)) := List.getElem?_eq_getElem _
    generalize p[j']'(by rw [el.routes]; exact lt) = bits at pj
    have bl : bs.length = f.shape.rows.length := by simpa using el.arms
    have bj : bs[j']? = some (bs[j']'(by omega)) := List.getElem?_eq_getElem _
    generalize bs[j']'(by omega) = b at bj
    have arm : (bs.map (place (run r ∘ S.sub)))[j']? = some (place (run r ∘ S.sub) b) := by simp [bj]
    obtain ⟨c,cj,gc⟩ := gen _ b bj
    have z : f.shape.rows.zipIdx[j']? = some (row,j') := by simp [tag]
    obtain ⟨row2,sc1,tag2,scope,fn,le,width,_,near,front,reach⟩ := Yuta.Typing.armParts sig el subj (.refl _) rfl arm pj
    cases tag.symm.trans tag2
    obtain ⟨b1,b2,growOK⟩ := Yuta.Typing.scopeOK scope
    have typed := reach.typed
    rw [List.reverse_reverse] at typed
    have red : step (.elim key p M (bs.map (place (run r ∘ S.sub))) (.intro key j' xs)) =
        some (apps (place (run r ∘ S.sub) b) (inputs key p M (bs.map (place (run r ∘ S.sub))) xs bits)) :=
      dispatch arm pj (by omega)
    have un : Under (apps (place (run r ∘ S.sub) b) (inputs key p M (bs.map (place (run r ∘ S.sub))) xs bits)) _ :=
      (Upto.star to).over (reduct (headRed red))
    rw [← Yuta.Typing.inputsSkip key p M _ _ le b1] at un
    simp only [R.select,Eval.select,pj,cj]
    have bmem := List.mem_of_getElem? bj
    obtain ⟨ua,ad,ub⟩ : ∃ ua, Admit D S on b ua ∧ ∀ i, used ua i → used k i := by
      obtain ⟨f3,ps,found3,br,bl⟩ := bill
      cases found.symm.trans found3
      exact armAt br (fun q m => bl.pays m) (List.mem_of_getElem? (zipAt z (zipAt pj bj)))
    refine (ih _ (.single (.inr (.elimB (List.mem_of_getElem? arm)))) on live g S r ua b c _ rfl gc fn ad
      (fr.use id fun _ i h => ⟨ub i h.1,⟨b,bmem,h.2.1⟩,h.2.2⟩)).bind fun vf hf => ?_
    have cut : xs.length = f.params + (xs.length - f.params) := by omega
    have halves : vs.zip bits = (vs.take f.params).map (·,false) ++ (vs.drop f.params).zip (bits.drop f.params) := by
      have : (vs.take f.params).map (·,false) = (vs.take f.params).zip (bits.take f.params) := by
        rw [b1]
        have h : (vs.take f.params).length = f.params := by simp; omega
        generalize vs.take f.params = us at h
        generalize f.params = n at h ⊢
        induction us generalizing n with
        | nil => simp
        | cons u us ih' => cases n with
          | zero => simp at h
          | succ n => simp [List.replicate_succ,ih' n (by simpa using h)]
      rw [this,← List.zip_append (by simp; omega),List.take_append_drop,List.take_append_drop]
    simp only [Val.strictFields,halves]
    simp only [feedAppend]
    have params : ∀ (i : Nat) x v, (xs.take f.params)[i]? = some x → (vs.take f.params)[i]? = some v → HoldsFor R D false v x := by
      intro i x v hx hv
      have l : i < f.params := by have := (List.getElem?_eq_some_iff.mp hx).choose; simp at this; omega
      rw [List.getElem?_take_of_lt l] at hx hv
      have lf : i < row.fields.length := by omega
      exact (has i _ x v (List.getElem?_eq_getElem lf) hx hv).loose
    refine (feedParams sig (again := fun m => R.branch m g p cs) ih fn front .nil near.symm (by simp; omega) params hf ((Upto.head _ _).under un)).bind fun vf hf => ?_
    obtain ⟨more,e,fed⟩ := fedGrow (D := D) (on := on) (again := fun m => R.branch m g p cs) growOK
      (by simp; omega) (by simp; omega) (vs := vs.drop f.params) (xs := xs.drop f.params) (fun i b x v hb hx hv => by
        rw [List.getElem?_drop] at hb hx hv; exact has _ b x v hb hx hv) (by
        intro b x v mem hx
        have i := List.mem_iff_getElem?.mp mem
        obtain ⟨_,ty⟩ := Yuta.Typing.instHas typed _ mem
        obtain ⟨k',bill',same⟩ := bill.less (b := b.live)
        exact ihf _ ((memApps mem).under un) (on && b.live) live g S r k' key p M bs cs x v _ rfl gen ty hx
          bill' (fr.use (by simp; exact fun a _ => a) fun o i h => ⟨same o ▸ h.1,h.2⟩))
    rw [List.reverse_nil,List.nil_append] at e
    rw [← e] at fed
    refine (feedRuns sig ih fed (seen := []) (r := sc1.goal key j' row M) typed ?_ hf un).mono fun v h => ?_
    · have fn := Yuta.Typing.applyGiven fn front .nil near.symm
      simpa [arrows,Branch.expected,List.foldr_reverse] using fn
    · rw [Yuta.Typing.inputsSkip key p M _ _ le b1] at h
      exact h.back (to.trans (.cons (headPar red) .refl))

/-! ### Evaluation -/

/-- A part whose binder has mode `b` runs as far as it exists at run time. -/
theorem argRuns {on live g S r P} {b : Mode} {x : Expr} {c v}
    (ih : ∀ on u c, Generates R.ops D.sig S live x c → Admit D S on x u →
      FrameFor R D on live g S r (Asked S x u) → Runs (fun m => R.eval m g c) (HoldsFor R D on · (place (run r ∘ S.sub) x)))
    (gen : Generates R.ops D.sig S live x c) (ad : Admit D S (on && b.consumes) x v) (fr : FrameFor R D on live g S r P)
    (h : b.live = true → ∀ i, Asked S x v i → P i) :
    Runs (fun m => R.eval m g c) (HoldsFor R D (on && b.live) · (place (run r ∘ S.sub) x)) := by
  cases l : b.live with
  | false =>
    obtain ⟨u,ad⟩ := idleAdmit ad
    rw [Bool.and_false]
    exact ih _ u c gen ad (fr.use nofun nofun)
  | true =>
    rw [live_consumes l,Bool.and_true] at ad
    rw [Bool.and_true]
    exact ih _ v c gen ad (fr.use id fun _ => h l)

theorem onlyRuns {on live g S r P} {b : Mode} {x : Expr} {c v}
    (ih : ∀ on u c, Generates R.ops D.sig S live x c → Admit D S on x u →
      FrameFor R D on live g S r (Asked S x u) → Runs (fun m => R.eval m g c) (HoldsFor R D on · (place (run r ∘ S.sub) x)))
    (gen : Generates R.ops D.sig S live x c) (ad : Admit D S (on && b.consumes) x v) (fr : FrameFor R D on live g S r P)
    (h : b.live = true → ∀ i, Asked S x v i → P i) :
    Runs (fun m => R.eval m g (if b.live then c else R.ops.empty)) (HoldsFor R D (on && b.live) · (place (run r ∘ S.sub) x)) := by
  cases l : b.live with
  | false =>
    apply Runs.succ
    simp only [R.empty,Bool.and_false,ite_false,Bool.false_eq_true]
    exact .of .absent
  | true =>
    simp only [ite_true]
    rw [← l]
    exact argRuns ih gen ad fr h

/-- Each argument pays for its own reads. -/
theorem handsAt {S on ms xs u} (h : Hands D S on ms xs u) {i : Nat} {b x} (hb : ms[i]? = some b) (hx : xs[i]? = some x) :
    ∃ w, Admit D S (on && b.consumes) x w ∧ (b.live = true → ∀ j, used w j → used u j) := by
  induction ms generalizing xs u i with
  | nil => simp at hb
  | cons m ms ih =>
    cases h with
    | useCons a _ rest =>
      cases i with
      | zero => cases hb; cases hx; exact ⟨_,a,fun l j h => (h.scale l).left⟩
      | succ i =>
        obtain ⟨w,s,h⟩ := ih rest (by simpa using hb) (by simpa using hx)
        exact ⟨w,s,fun l j k => (h l j k).right⟩

theorem fieldRuns {on g key s live} {pl : Expr → Expr} : ∀ {fs : List Field} {xs : List Expr} {cs}, fs.length = xs.length →
    (∀ (i : Nat) (b : Field) x c, fs[i]? = some b → xs[i]? = some x → Generates R.ops D.sig s live x c →
      Runs (fun m => R.eval m g (if (b.binding key).mode.live then c else R.ops.empty)) (HoldsFor R D (on && (b.binding key).mode.live) · (pl x))) →
    GeneratesFields R.ops D.sig s live key fs xs cs →
    Runs (fun m => cs.mapM (R.eval m g)) (fun vs => vs.length = xs.length ∧
      ∀ (i : Nat) (b : Field) x v, fs[i]? = some b → (xs.map pl)[i]? = some x → vs[i]? = some v →
        HoldsFor R D (on && (b.binding key).mode.live) v x) := by
  intro fs
  induction fs with
  | nil =>
    intro xs cs len _ gen
    cases xs with
    | cons => simp at len
    | nil => cases gen <;> exact .of (by simp)
  | cons f fs rec =>
    intro xs cs len one gen
    cases xs with
    | nil => simp at len
    | cons x xs =>
      cases gen with
      | cons gc gs =>
      rename_i c cs
      simp only [List.mapM_cons]
      refine (one 0 f x c rfl rfl gc).bind fun v hv => (rec (by simpa using len)
        (fun i b x c hb hx => one (i+1) b x c hb hx) gs).bind fun vs hvs => .of ⟨by simp [hvs.1],?_⟩
      intro i b y w hb hy hw
      cases i with
      | zero => cases hb; cases hy; cases hw; exact hv
      | succ i => exact hvs.2 i b y w (by simpa using hb) (by simpa using hy) (by simpa using hw)

theorem twoPlace (s : Sub) (x y t : Expr) : Yuta.Term.subst [y,x] (place (up (up s)) t) = place (Yuta.Metatheory.Sub.put (Yuta.Metatheory.Sub.put s x) y) t := by
  rw [← runPlug,Yuta.Admission.runPlace]
  congr 1; funext i
  match i with
  | 0 => simp [Function.comp_apply,up,runVar,Yuta.Metatheory.Sub.put,plug]
  | 1 => simp [Function.comp_apply,up,lift,mapVars,plug,Yuta.Metatheory.Sub.put]
  | i+2 =>
    simp only [Function.comp_apply,up,lift_add,runPlug,Yuta.Metatheory.Sub.put]
    exact (cancel [y,x] 0 (s i)).trans (lift_zero _)

theorem evalsAt (sig : Yuta.Typing.Tidy D.sig) {T} (ih : ∀ t, Under t T → EvalsFor R D t) (ihf : ∀ t, Under t T → FoldsFor R D t) :
    EvalsFor R D T := by
  intro on live g S r u t
  -- Substitution can leave T unchanged. In that case the written operand
  -- or body of the redex is strictly smaller than the written application.
  induction t using WellFounded.induction (measure (sizeOf (α := Expr))).wf generalizing on live g S u with
  | h t self =>
  intro code a e gen j ad fr
  -- The parts of `t` run, each with its own usage.
  have part : ∀ {x}, Child (place (run r ∘ S.sub) x) T → Has D.sig [] (place (run r ∘ S.sub) x) → ∀ on u c,
      Generates R.ops D.sig S live x c → Admit D S on x u → FrameFor R D on live g S r (Asked S x u) →
      Runs (fun m => R.eval m g c) (HoldsFor R D on · (place (run r ∘ S.sub) x)) :=
    fun ch ⟨_,ty⟩ on u c gc ad fr => ih _ (.single (.inr ch)) on live g S r u _ c _ rfl gc ty ad fr
  apply Runs.succ
  cases ad with
  | @useVar i _ _ _ l =>
    cases gen
    rw [place] at e; subst e
    split
    ·
      simp only [R.slot]
      have asked : Asked S (.var i) (delta i) i := ⟨by simp [used,delta],readsVar.mpr rfl,l⟩
      cases v : g[i]? with
      | none =>
        cases on with
        | false => exact .of .absent
        | true => have := (fr.slot i rfl asked).2; simp at v; omega
      | some v' =>
        refine .of ?_
        cases on with
        | false => exact fr.loose i _ v
        | true => exact fr.full i _ rfl asked v
    · rename_i no
      simp only [R.empty]
      cases on with
      | false => exact .of .absent
      | true => exact (no (by simp [(fr.slot i rfl ⟨by simp [used,delta],readsVar.mpr rfl,l⟩).1])).elim
  | useUniv | usePi | useSigma | useFam =>
    cases gen
    simp only [R.empty]
    refine .of (.type .refl ?_)
    subst e
    simp only [place,former]
  | @useLam b _ A _ _ e' v k _ _ _ body close =>
    cases gen with | lam gc =>
    simp only [R.close]
    refine .of ?_
    subst e
    have next : ∀ i, Asked (S.bind ⟨b,S.at_ A⟩) e' v (i+1) → Asked S (.lam k b A e') (tail v) i :=
      fun i h => ⟨h.1,readsLam.mpr (.inr h.2.1),by simpa [Scope.bind] using h.2.2⟩
    exact .fn .refl gc fr.loose fr.typed body (fun o => (close o).1) (fun i o h => fr.slot i o (next i h)) (fun i w o h => fr.full i w o (next i h))
  | @useRedex b _ _ A _ _ x v e' u' k _ q ty arg gives _ adx ade close =>
    cases gen with
    | app no => contradiction
    | redex ge gx =>
    rename_i ce cx
    have closed : run r (S.at_ x) = place (run r ∘ S.sub) x := Yuta.Admission.runPlace ..
    have sub : run r ∘ (S.put b (S.at_ x)).sub = Yuta.Metatheory.Sub.put (run r ∘ S.sub) (place (run r ∘ S.sub) x) := by
      rw [← closed]; exact Yuta.Admission.runPut ..
    rw [place,← sub] at e
    have hx := Yuta.Typing.substitution sig arg fr.typed
    rw [closed] at hx
    simp only [R.beta,R.call]
    refine Runs.bind (P := fun w => w = .fn g ce) ?_ fun _ hf => ?_
    · exact Runs.succ (by simp only [R.close]; exact .of rfl)
    subst hf
    have run_ : Runs (fun m => R.eval m g (if betaDemand b e' then cx else R.ops.empty)) (fun w => HoldsFor R D false w (place (run r ∘ S.sub) x) ∧ (on = true → Reads e' 0 → HoldsFor R D (on && b.live) w (place (run r ∘ S.sub) x))) := by
      by_cases h : (free e').headD false = true
      · simp only [betaDemand,h,Bool.and_true]
        have h0 : Reads e' 0 := by rwa [headAt] at h
        have mono : b.live = true → ∀ i, Asked S x v i → Asked S (.app (.lam k b A e') x) (plus (times b.weight v) (tail u')) i :=
          fun l i h => ⟨(h.1.scale l).left,readsRedex.mpr (.inr ⟨h0,h.2.1⟩),h.2.2⟩
        have up' : Upto (place (run r ∘ S.sub) x) T := by
          obtain ⟨q,w⟩ := occurs (run r ∘ (S.put b (S.at_ x)).sub) e' 0 h0
          rw [e,sub] at w
          have := Yuta.Typing.typedFixed hx q nofun
          exact (show Inside (place (run r ∘ S.sub) x) T by rw [← this]; exact w).upto
        refine (onlyRuns (P := Asked S (.app (.lam k b A e') x) (plus (times b.weight v) (tail u'))) ?_ gx adx fr mono).mono fun w h => ⟨h.loose,fun _ _ => h⟩
        intro on' v' c' gc ad' fr'
        rcases up' with same | under
        · have := self x (by simp_wf; omega) on' live g S v' c' (S.at_ A |> run r) same gc (same ▸ hx) ad' fr'
          rwa [← same] at this
        · exact ih _ under on' live g S r v' x c' _ rfl gc hx ad' fr'
      · simp only [betaDemand,h,Bool.and_false,Bool.false_eq_true,ite_false]
        refine Runs.succ ?_
        simp only [R.empty]
        exact .of ⟨.absent,fun _ h' => (h (by rw [headAt]; exact h')).elim⟩
    refine run_.bind fun vx hv => ?_
    simp only [enter]
    exact self e' (by simp_wf; omega) (on := on) (live := b.live::live) (g := vx::g) (S := S.put b (S.at_ x)) (u := u') ce a e ge j ade
      (fr.given (closed ▸ hv.1)
        (fun i h => ⟨used.right h.1,readsRedex.mpr (.inl h.2.1),by simpa [Scope.put] using h.2.2⟩)
        (fun o h => by
          have l := fitsLive (close o) h.1
          exact ⟨l,by have := hv.2 o h.2.1; rw [o,l] at this; exact closed ▸ this⟩))
  | @useApp f k b A B _ _ uf x v _ no tf adf adx gives =>
    have e0 := e
    rw [place.eq_8 _ _ _ (by rintro k b a e rfl; contradiction)] at e; subst e
    cases gen with
    | redex => contradiction
    | app _ mode gf gx =>
    cases (Yuta.Typing.typeUnique tf mode).pi.2.1
    obtain ⟨_,_,_,_,jf,jx⟩ := Yuta.Typing.Has.app ⟨_,j⟩
    have tf := Yuta.Typing.substitution sig tf fr.typed
    rw [show run r (S.at_ f) = place (run r ∘ S.sub) f from Yuta.Admission.runPlace ..,runPi] at tf
    simp only [R.call]
    exact (part .appL ⟨_,jf⟩ _ uf _ gf adf (fr.use id fun _ i h => ⟨h.1.left,(readsApp no).mpr (.inl h.2.1),h.2.2⟩)).bind fun vf hf =>
      (onlyRuns (part .appR ⟨_,jx⟩) gx adx fr fun l i h => ⟨used.right (h.1.scale l),(readsApp no).mpr (.inr h.2.1),h.2.2⟩).bind fun vx hx =>
        enterRuns sig ih j (.inl rfl) hf hx ⟨_,_,_,_,tf,.refl _⟩
  | @useIntro key f i row _ _ xs _ _ found tag hands _ =>
    cases gen with
    | node f' t' gs =>
    cases found.symm.trans f'
    cases tag.symm.trans t'
    rw [place,Yuta.Admission.placeMap] at e; subst e
    obtain ⟨f2,row2,found2,tag2,args,_⟩ := j.form
    cases found.symm.trans found2
    cases tag.symm.trans tag2
    have len : row.fields.length = xs.length := by simpa using (Yuta.Typing.instLength args).symm
    simp only [R.node]
    refine (fieldRuns (D := D) (on := on) (pl := place (run r ∘ S.sub)) len (fun i b x c hb hx gc => ?_) gs).bind fun vs h =>
      .of (.node .refl found tag (by simpa using len) (by simpa using h.1) h.2)
    have mem := List.mem_of_getElem? hx
    obtain ⟨w,ad,h⟩ := handsAt hands (i := i) (b := (b.binding key).mode) (by simp [hb]) hx
    exact onlyRuns (part (.intro (List.mem_map_of_mem mem)) (Yuta.Typing.instHas args _ (List.mem_map_of_mem mem))) gc ad fr
      fun l i k => ⟨h l i k.1,readsIntro.mpr ⟨x,mem,k.2.1⟩,k.2.2⟩
  | @usePack b c l' r' _ a' w _ x ux y uy _ view ada adx ady _ _ =>
    cases gen with
    | pack join gx gy =>
    obtain ⟨rfl,rfl,_⟩ := (join.symm.trans view).sigma
    obtain ⟨_,path,fromPair⟩ := join
    obtain ⟨_,_,rfl,_,_⟩ := fromPair.sigma
    rw [place] at e; subst e
    obtain ⟨_,_,_,_,_,_,hx,hy⟩ := Yuta.Typing.Has.pack ⟨_,j⟩
    simp only [R.pair]
    refine (onlyRuns (part .packL ⟨_,hx⟩) gx adx fr fun l i h => ⟨(h.1.scale l).left,readsPack.mpr (.inr (.inl h.2.1)),h.2.2⟩).bind fun v hv =>
      (onlyRuns (part .packR ⟨_,hy⟩) gy ady fr fun l i h => ⟨used.right (h.1.scale l),readsPack.mpr (.inr (.inr h.2.1)),h.2.2⟩).bind fun w hw => .of ?_
    change Star (S.at_ a') _ at path
    have path' := path.map (run r) (fun h => h.sub (fun _ => .same _))
    rw [runSigma,show run r (S.at_ a') = place (run r ∘ S.sub) a' from Yuta.Admission.runPlace ..] at path'
    exact .pair (Compute.starPack path' .refl .refl) hv hw
  | @useSplit b c A B _ _ _ x ux m w t' v _ tx _ adx _ adt close =>
    cases gen with | unpack jt gx gt =>
    rename_i cx ct
    obtain ⟨rfl,rfl,pq,rs⟩ := (Yuta.Typing.typeUnique jt tx).sigma
    have gt := gt.retype ((Yuta.Typing.Retypes.refl.cons pq).cons rs)
    rw [place] at e; subst e
    have jx := Yuta.Typing.substitution sig tx fr.typed
    rw [show run r (S.at_ x) = place (run r ∘ S.sub) x from Yuta.Admission.runPlace ..,runSigma] at jx
    simp only [R.split]
    refine (part .splitX ⟨_,jx⟩ on ux _ gx adx (fr.use id fun _ i h => ⟨h.1.left,readsSplit.mpr (.inl h.2.1),h.2.2⟩)).bind fun w hw => ?_
    cases hw with
    | absent => exact .of .absent
    | type p h => exact (noType sig p h jx (.refl _) rfl (by simp)).elim
    | node p =>
      obtain ⟨_,_,_,_,_,q⟩ := (Yuta.Typing.multiType sig jx p).form
      cases Canonical.Join.head q rfl rfl
    | fn p =>
      rw [place] at p
      obtain ⟨_,_,q⟩ := (Yuta.Typing.multiType sig jx p).form
      cases Canonical.Join.head q rfl rfl
    | @pair _ A1 B1 x1 y1 _ v1 v2 b1 c1 p hx hy =>
      have path : Star (.split (place (run r ∘ S.sub) x) (place (up (run r ∘ S.sub)) m) (place (up (up (run r ∘ S.sub))) t'))
          (.split (.pack (.sigma b1 c1 A1 B1) x1 y1) (place (up (run r ∘ S.sub)) m) (place (up (up (run r ∘ S.sub))) t')) :=
        Compute.starSplit p .refl .refl
      have red : Red (.split (.pack (.sigma b1 c1 A1 B1) x1 y1) (place (up (run r ∘ S.sub)) m) (place (up (up (run r ∘ S.sub))) t'))
          (place (Yuta.Metatheory.Sub.put (Yuta.Metatheory.Sub.put (run r ∘ S.sub) x1) y1) t') := by
        rw [← twoPlace]; exact .pair
      have whole := path.trans (.cons red.par .refl)
      obtain ⟨_,_,_,_,q,args,s⟩ := (Yuta.Typing.multiType sig jx p).form
      obtain ⟨rfl,rfl,h1,h2⟩ := (q.symm.trans s).sigma
      obtain ⟨rfl,rfl,_⟩ := s.sigma
      cases args with
      | cons a0 rest =>
      cases rest with
      | cons h _ =>
      rw [runEmpty,id_eq] at a0
      have ty2 : Types D.sig [] y1 (run (Yuta.Metatheory.Sub.put r x1) B) := by
        rw [← Compute.beta]; exact h.conv (h2.plugBoth _)
      have fr2 := (fr.push (b := ⟨b1,A⟩) (P' := fun i => Asked ((S.bind ⟨b1,A⟩).bind ⟨c1,B⟩) t' v (i+1)) (bit := true) hx (a0.conv h1)
        (fun i h => ⟨used.right h.1,readsSplit.mpr (.inr (.inr h.2.1)),by simpa [Scope.bind] using h.2.2⟩)
        (fun o h => fitsLive (u := fun _ => v 1) (close o).1 h.1) (fun _ => rfl)).push (b := ⟨c1,B⟩) (P' := Asked ((S.bind ⟨b1,A⟩).bind ⟨c1,B⟩) t' v) (bit := true) hy ty2
        (fun i h => h) (fun o h => fitsLive (close o).2 h.1) (fun _ => rfl)
      refine (ih _ ((Upto.star path).over (reduct red)) on _ _ _ _ v t' ct a (by rw [← bindPut,← bindPut]; rfl) gt (Yuta.Typing.multiType sig j whole) adt fr2).mono fun w h => h.back whole
  | @useElim key f _ m w _ x ux ps p bs _ found routes arms adm adx br =>
    cases gen with | elim len gs gx =>
    rename_i cs cx
    rw [place,Yuta.Admission.placeMap] at e; subst e
    obtain ⟨_,_,_,_,jx,_⟩ := j.elimination
    simp only [R.elim]
    exact (part .elimX ⟨_,jx⟩ _ ux _ gx adx (fr.use id fun _ i h => ⟨h.1.left,readsElim.mpr (.inl h.2.1),h.2.2⟩)).bind fun w hw =>
      foldsAt sig ih ihf on live g S r _ key p _ bs cs _ w _ rfl (fun i b h => by
        have lt := (List.getElem?_eq_some_iff.mp h).choose
        exact ⟨_,List.getElem?_eq_getElem (by omega),gs i b _ h (List.getElem?_eq_getElem (by omega))⟩) j hw ⟨f,ps,found,br,Yuta.Admission.spentBill ps⟩
        (fr.use id fun _ i h => ⟨used.right h.1,readsElim.mpr (.inr (.inr h.2.1)),h.2.2⟩)

theorem allFor (sig : Yuta.Typing.Tidy D.sig) {T} (acc : Acc Under T) : EvalsFor R D T ∧ FoldsFor R D T := by
  induction acc with
  | intro T _ ih => exact ⟨evalsAt sig (fun t u => (ih t u).1) (fun t u => (ih t u).2),
      foldsAt sig (fun t u => (ih t u).1) (fun t u => (ih t u).2)⟩

/-! ### What is shown -/

theorem introParts {k j xs t} (p : Star (.intro k j xs) t) :
    ∃ ys, t = .intro k j ys ∧ ys.length = xs.length ∧
      ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → Star x y := by
  generalize e : Expr.intro k j xs = z at p
  induction p generalizing xs with
  | refl => exact ⟨_,e.symm,rfl,fun _ _ _ h l => by cases h.symm.trans l; exact .refl⟩
  | cons h _ ih =>
    cases e
    cases h with
    | intro r =>
      obtain ⟨_,eq,len,k⟩ := ih rfl
      refine ⟨_,eq,len.trans r.size.symm,fun i x y h l => ?_⟩
      obtain ⟨_,m,q⟩ := r.get h
      exact .cons q (k i _ _ m l)

theorem packParts {s x y t} (p : Star (.pack s x y) t) :
    ∃ s' x' y', t = .pack s' x' y' ∧ Star s s' ∧ Star x x' ∧ Star y y' := by
  generalize e : Expr.pack s x y = z at p
  induction p generalizing s x y with
  | refl => exact ⟨_,_,_,e.symm,.refl,.refl,.refl⟩
  | cons h _ ih =>
    cases e
    cases h with
    | pack a b c =>
      obtain ⟨_,_,_,eq,p,q,r⟩ := ih rfl
      exact ⟨_,_,_,eq,.cons a p,.cons b q,.cons c r⟩

theorem lamHead {k b a e t} (p : Star (.lam k b a e) t) : ∃ a' e', t = .lam k b a' e' := by
  generalize q : Expr.lam k b a e = z at p
  induction p generalizing a e with
  | refl => exact ⟨_,_,q.symm⟩
  | cons h _ ih => cases q; cases h; exact ih rfl

theorem formerStar {t u} (p : Star t u) (f : former t = true) : former u = true := by
  induction p with
  | refl => exact f
  | cons h _ ih => exact ih (by cases h <;> first | rfl | contradiction)

/-- The fixed end of two reductions from `t`. -/
theorem meets {t a u} (p : Star t a) (q : Star t u) (n : Compute.settled u = true) : Star a u := by
  obtain ⟨_,l,r⟩ := confluence p q
  cases Compute.starSettled r n; exact l

theorem noView {l t} (h : former t = true ∨ ∃ k b a e, t = .lam k b a e) {b} : payload (families D.sig) l t ≠ .ok b := by
  cases l with
  | zero => exact nofun
  | succ l =>
    rcases h with h | ⟨_,_,_,_,rfl⟩
    · cases t <;> first | contradiction | exact nofun
    · exact nofun

/-- The machine shows the result that the kernel shows, and only then. -/
theorem shows (l : Nat) : ∀ {v t u b}, HoldsFor R D true v t → Star t u → Compute.settled u = true →
    (viewAt (families D.sig) l v = .ok b ↔ payload (families D.sig) l u = .ok b) := by
  induction l with
  | zero => intros; exact ⟨nofun,nofun⟩
  | succ l ih =>
    intro v t u b h p n
    cases h with
    | type q f =>
      have q := meets q p n
      have e := formerStar q f
      exact ⟨nofun,fun h => (noView (.inl e) h).elim⟩
    | fn q =>
      obtain ⟨_,_,e⟩ := lamHead (meets q p n)
      exact ⟨nofun,fun h => (noView (.inr ⟨_,_,_,_,e⟩) h).elim⟩
    | @node _ k j xs vs _ f row q found tag flen vlen has =>
      obtain ⟨us,rfl,ulen,parts⟩ := introParts (meets q p n)
      simp only [Compute.settled] at n
      simp only [viewAt,payload,bindOK,pureOK,findFamily found,Except.ok.injEq,exists_eq_left',tag,
        show row.fields.length = us.length by omega,beq_self_eq_true,ite_true]
      have list : ∀ (fs : List Field) (xs us : List Expr) (vs : List (WithBody Body)) out, us.length = xs.length → vs.length = xs.length →
          (∀ (i : Nat) (b : Field) x v, fs[i]? = some b → xs[i]? = some x → vs[i]? = some v →
            HoldsFor R D (true && (b.binding k).mode.live) v x) →
          (∀ (i : Nat) x y, xs[i]? = some x → us[i]? = some y → Star x y) → (us.map Compute.settled).all id = true →
          (((fs.zip vs).filter fun (f,_) => (f.binding k).mode.live).mapM (fun (_,x) => viewAt (families D.sig) l x) = .ok out ↔
           (retained ((fs.zip us).map fun (b,x) => ((b.binding k).mode,x))).mapM (payload (families D.sig) l) = .ok out) := by
        intro fs
        induction fs with
        | nil => intros; simp [retained]
        | cons f fs rec =>
          intro xs us vs out ul vl has parts n
          cases xs with
          | nil =>
            cases List.length_eq_zero_iff.mp ul
            cases List.length_eq_zero_iff.mp vl
            simp [retained]
          | cons x xs =>
            cases us with
            | nil => simp at ul
            | cons u us =>
            cases vs with
            | nil => simp at vl
            | cons v vs =>
              simp only [List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at n
              have next := fun out => rec xs us vs out (by simpa using ul) (by simpa using vl)
                (fun i b x v a b c => has (i+1) _ x v a b c) (fun i x y a b => parts (i+1) x y a b) n.2
              have hv := has 0 f x v rfl rfl rfl
              simp only [List.zip_cons_cons,List.filter_cons,List.map_cons,retained,List.flatMap_cons,visible]
              cases lv : (f.binding k).mode.live with
              | false => simpa [lv,retained,visible] using next out
              | true =>
                rw [lv] at hv
                have one := fun b => ih (b := b) hv (parts 0 x u rfl rfl) n.1
                have next : ∀ out, _ ↔ (List.flatMap (fun (m,x) => if Mode.live m then [x] else []) _).mapM (payload (families D.sig) l) = .ok out := next
                simp only [ite_true,List.mapM_cons,List.singleton_append,bindOK,pureOK,one,next]
      constructor
      · rintro ⟨out,h,rfl⟩; exact ⟨out,(list _ xs us vs out ulen vlen has parts n).mp h,rfl⟩
      · rintro ⟨out,h,rfl⟩; exact ⟨out,(list _ xs us vs out ulen vlen has parts n).mpr h,rfl⟩
    | @pair _ _ _ x y _ vx vy B C q hx hy =>
      obtain ⟨_,_,_,rfl,ps,px,py⟩ := packParts (meets q p n)
      obtain ⟨_,_,rfl,_⟩ := ps.sigma
      simp only [Compute.settled,Bool.and_eq_true] at n
      have one := fun (b : View) (h : B.live = true) => ih (b := b) (v := vx) (t := x) (by simpa [h] using hx) px n.1.2
      have two := fun (b : View) (h : C.live = true) => ih (b := b) (v := vy) (t := y) (by simpa [h] using hy) py n.2
      simp only [viewAt,payload,bindOK,pureOK,visible]
      revert one two
      cases B.live <;> cases C.live <;> intro one two <;>
        simp only [Bool.false_eq_true,ite_false,ite_true,List.nil_append,List.append_nil,List.singleton_append,
          List.mapM_cons,List.mapM_nil,bindOK,pureOK] <;>
        (try simp only [fun b => one b rfl]) <;> (try simp only [fun b => two b rfl])

/-! ### The kernel's own evaluation -/

theorem joinStars {xs : List Expr} {f g : Expr → Expr} (h : ∀ x ∈ xs, Join (f x) (g x)) :
    ∃ zs, Yuta.Metatheory.Compute.Stars (xs.map f) zs ∧ Yuta.Metatheory.Compute.Stars (xs.map g) zs := by
  induction xs with
  | nil => exact ⟨[],.nil,.nil⟩
  | cons x xs ih =>
    obtain ⟨z,a,b⟩ := h x (List.mem_cons_self ..)
    obtain ⟨zs,as,bs⟩ := ih fun y m => h y (List.mem_cons_of_mem _ m)
    exact ⟨z::zs,.cons a as,.cons b bs⟩

theorem starBind {a a' e e'} (f : Expr → Expr → Expr) (c : ∀ {a a' e e'}, Par a a' → Par e e' → Par (f a e) (f a' e'))
    (p : Star a a') (q : Star e e') : Star (f a e) (f a' e') :=
  (p.map (f · e) (fun h => c h (.same _))).trans (q.map (f a' ·) (fun h => c (.same _) h))

/-- What stands under one more binder is joined as before. -/
theorem joinUp {s r : Sub} {i : Nat} (h : Join (s i) (r i)) : Join (up s (i+1)) (up r (i+1)) := by
  simp only [up]
  have := h.runBoth Compute.raise
  rwa [Compute.raised,Compute.raised] at this

/-- Whether visible redexes are contracted makes no difference, and neither does
what the names stand for that `t` does not read. -/
theorem joinPlace (r : Sub) (t : Expr) : ∀ s : Sub, (∀ i, Reads t i → Join (s i) (r i)) → Join (run s t) (place r t) := by
  induction r,t using Yuta.Admission.place.induct (motive_2 := fun r xs => ∀ x ∈ xs, ∀ s : Sub, (∀ i, Reads x i → Join (s i) (r i)) → Join (run s x) (place r x)) with
  | case1 r i => intro s h; rw [place,runVar]; exact h i (readsVar.mpr rfl)
  | case2 | case3 => intro s _; rw [place,run,mapVars]; exact ⟨_,.refl,.refl⟩
  | case4 r k b a e u v =>
    intro s h
    rw [place,runPi]
    obtain ⟨_,p,q⟩ := u s fun i m => h i (readsPi.mpr (.inl m))
    obtain ⟨_,p',q'⟩ := v (up s) fun | 0,_ => ⟨_,.refl,.refl⟩ | i+1,m => joinUp (h i (readsPi.mpr (.inr m)))
    exact ⟨_,starBind (.pi k b) .pi p p',starBind (.pi k b) .pi q q'⟩
  | case5 r k b a e u v =>
    intro s h
    rw [place,runLam]
    obtain ⟨_,p,q⟩ := u s fun i m => h i (readsLam.mpr (.inl m))
    obtain ⟨_,p',q'⟩ := v (up s) fun | 0,_ => ⟨_,.refl,.refl⟩ | i+1,m => joinUp (h i (readsLam.mpr (.inr m)))
    exact ⟨_,starBind (.lam k b) .lam p p',starBind (.lam k b) .lam q q'⟩
  | case6 r b c a e u v =>
    intro s h
    rw [place,runSigma]
    obtain ⟨_,p,q⟩ := u s fun i m => h i (readsSigma.mpr (.inl m))
    obtain ⟨_,p',q'⟩ := v (up s) fun | 0,_ => ⟨_,.refl,.refl⟩ | i+1,m => joinUp (h i (readsSigma.mpr (.inr m)))
    exact ⟨_,starBind (.sigma b c) .sigma p p',starBind (.sigma b c) .sigma q q'⟩
  | case7 r k b a e x u v =>
    intro s h
    rw [place,runApp,runLam]
    have red : Red (.app (.lam k b (run s a) (run (up s) e)) (run s x)) (run (Yuta.Metatheory.Sub.put s (run s x)) e) := by
      rw [← Compute.beta]; exact .beta
    refine Join.trans ⟨_,.cons red.par .refl,.refl⟩ (v _ fun | 0,m => ?_ | i+1,m => h i (readsRedex.mpr (.inl m)))
    exact u s fun i n => h i (readsRedex.mpr (.inr ⟨m,n⟩))
  | case8 r f x no u v =>
    intro s h
    have no' : Yuta.Admission.IsLambda f = false := by cases f <;> first | rfl | exact (no _ _ _ _ rfl).elim
    rw [place.eq_8 _ _ _ no,runApp]
    obtain ⟨_,p,q⟩ := u s fun i m => h i ((readsApp no').mpr (.inl m))
    obtain ⟨_,p',q'⟩ := v s fun i m => h i ((readsApp no').mpr (.inr m))
    exact ⟨_,Compute.starApp p p',Compute.starApp q q'⟩
  | case9 r a x y u v w =>
    intro s h
    rw [place,runPack]
    obtain ⟨_,p,q⟩ := u s fun i m => h i (readsPack.mpr (.inl m))
    obtain ⟨_,p',q'⟩ := v s fun i m => h i (readsPack.mpr (.inr (.inl m)))
    obtain ⟨_,p2,q2⟩ := w s fun i m => h i (readsPack.mpr (.inr (.inr m)))
    exact ⟨_,Compute.starPack p p' p2,Compute.starPack q q' q2⟩
  | case10 r x m t u v w =>
    intro s h
    rw [place,runSplit]
    obtain ⟨_,p,q⟩ := u s fun i m => h i (readsSplit.mpr (.inl m))
    obtain ⟨_,p',q'⟩ := v (up s) fun | 0,_ => ⟨_,.refl,.refl⟩ | i+1,m => joinUp (h i (readsSplit.mpr (.inr (.inl m))))
    obtain ⟨_,p2,q2⟩ := w (up (up s)) fun
      | 0,_ => ⟨_,.refl,.refl⟩
      | 1,_ => ⟨_,.refl,.refl⟩
      | i+2,m => joinUp (s := up s) (r := up r) (joinUp (h i (readsSplit.mpr (.inr (.inr m)))))
    exact ⟨_,Compute.starSplit p p' p2,Compute.starSplit q q' q2⟩
  | case11 r k xs u =>
    intro s h
    rw [place,Yuta.Admission.placeMap,runFam]
    obtain ⟨_,p,q⟩ := joinStars fun x m => u x m s fun i n => h i (readsFam.mpr ⟨x,m,n⟩)
    exact ⟨_,p.under _ .fam,q.under _ .fam⟩
  | case12 r k j xs u =>
    intro s h
    rw [place,Yuta.Admission.placeMap,runIntro]
    obtain ⟨_,p,q⟩ := joinStars fun x m => u x m s fun i n => h i (readsIntro.mpr ⟨x,m,n⟩)
    exact ⟨_,p.under _ .intro,q.under _ .intro⟩
  | case13 r k p m bs x u v w =>
    intro s h
    rw [place,Yuta.Admission.placeMap,runElim]
    obtain ⟨_,p,q⟩ := w s fun i m => h i (readsElim.mpr (.inl m))
    obtain ⟨_,p',q'⟩ := u s fun i m => h i (readsElim.mpr (.inr (.inl m)))
    obtain ⟨_,p2,q2⟩ := joinStars fun x m => v x m s fun i n => h i (readsElim.mpr (.inr (.inr ⟨x,m,n⟩)))
    exact ⟨_,Compute.starElim p' p2 p,Compute.starElim q' q2 q⟩
  | case14 => rename_i m _ _; cases m
  | case15 r x xs u v =>
    rename_i y m s h
    rcases List.mem_cons.mp m with rfl | m
    · exact u s h
    · exact v y m s h

/-! ### The entries -/

/-- What the machine holds for the entries: a value for every one that is asked for. -/
structure LoadedFor (R : Execution Body) (D : Fams) (is : List Item) (r : List Bool) (g : List (WithBody Body)) : Prop where
  size : g.length = is.length
  loose : ∀ (i : Nat) (v : (WithBody Body)), g[i]? = some v → HoldsFor R D false v ((Yuta.Admission.scope is).sub i)
  full : ∀ (i : Nat) (it : Item) (v : (WithBody Body)), is[i]? = some it → it.mode.live = true → r.getD i false = true → g[i]? = some v →
    HoldsFor R D true v ((Yuta.Admission.scope is).sub i)

theorem namesOf (is : List Item) : (Yuta.Admission.scope is).names = is.map (·.mode) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [Yuta.Admission.scope,Scope.add]; cases i.body <;> simp [Scope.bind,Scope.put,ih]

/-- A term that is accepted over the entries runs over their values. -/
theorem evalRunsOn (T : Yuta.Admission.Table D) {is r g} (h : Yuta.Admission.Built D is) (whole : Yuta.Admission.Whole is)
    (env : LoadedFor R D is r g ∨ (g = [] ∧ true ∉ r)) {t a u}
    (ty : Types D.sig (Yuta.Admission.scope is).ctx ((Yuta.Admission.scope is).at_ t) a) (ad : Admit D (Yuta.Admission.scope is) true t u)
    (asks : ∀ i, Asked (Yuta.Admission.scope is) t u i → r.getD i false = true)
    (fits : ∀ (i : Nat) (b : Mode), (is.map (·.mode))[i]? = some b → used u i → b.live = true)
    {c : Body} (gen : Generates R.ops D.sig (Yuta.Admission.scope is) (is.map (·.mode.live)) t c) :
    Runs (fun n => R.eval n g c) (HoldsFor R D true · ((Yuta.Admission.scope is).at_ t)) := by
  have loaded : ∀ i, Asked (Yuta.Admission.scope is) t u i → LoadedFor R D is r g := by
    intro i ask
    rcases env with l | ⟨_,no⟩
    · exact l
    have hit := asks i ask
    rw [List.getD_eq_getElem?_getD] at hit
    cases e : r[i]? with
    | none => rw [e] at hit; contradiction
    | some b =>
      rw [e] at hit
      exact (no ((show b = true from hit) ▸ List.mem_of_getElem? e)).elim
  have st := h.stands T
  have ctx := Yuta.Admission.wholeCtx whole
  have sn := Yuta.Typing.rawSN T.ready st.formed ty
  have idv : ∀ x, run Expr.var x = x := fun x => by rw [idRun]; rfl
  have sub : run Expr.var ∘ (Yuta.Admission.scope is).sub = (Yuta.Admission.scope is).sub := by funext i; exact idv _
  have slot : ∀ i, Asked (Yuta.Admission.scope is) t u i → ∃ it, is[i]? = some it ∧ it.mode.live = true := by
    intro i ⟨a,_,lt⟩
    rw [namesOf,List.length_map] at lt
    refine ⟨is[i],List.getElem?_eq_getElem lt,fits i _ (by simp [lt]) a⟩
  have := (allFor (R := R) T.ready.tidy sn.below.transGen).1 true (is.map (·.mode.live)) g (Yuta.Admission.scope is) .var u t c a (by rw [sub]; rfl)
    gen (ctx ▸ ty) ad ⟨fun i v e => by
        rw [idv]
        rcases env with l | ⟨rfl,_⟩
        · exact l.loose i v e
        · simp at e,
      fun i b e => by rw [ctx] at e; simp at e,
      fun i _ k => by
        obtain ⟨it,e,lv⟩ := slot i k
        exact ⟨by simp [e,lv],by rw [(loaded i k).size]; exact (List.getElem?_eq_some_iff.mp e).choose⟩,
      fun i v _ k e => by
        obtain ⟨it,e',lv⟩ := slot i k
        rw [idv]; exact (loaded i k).full i it v e' lv (asks i k) e⟩
  exact this

theorem evalRuns (T : Yuta.Admission.Table D) {is r g} (h : Yuta.Admission.Built D is) (whole : Yuta.Admission.Whole is) (l : LoadedFor R D is r g) {t a u}
    (ty : Types D.sig (Yuta.Admission.scope is).ctx ((Yuta.Admission.scope is).at_ t) a) (ad : Admit D (Yuta.Admission.scope is) true t u)
    (asks : ∀ i, Reads t i → r.getD i false = true)
    (fits : ∀ (i : Nat) (b : Mode), (is.map (·.mode))[i]? = some b → used u i → b.live = true)
    {c : Body} (gen : Generates R.ops D.sig (Yuta.Admission.scope is) (is.map (·.mode.live)) t c) :
    Runs (fun n => R.eval n g c) (HoldsFor R D true · ((Yuta.Admission.scope is).at_ t)) :=
  evalRunsOn T h whole (.inl l) ty ad (fun i a => asks i a.2.1) fits gen

abbrev Holds := HoldsFor reference
abbrev Frame := FrameFor reference
abbrev Loaded := LoadedFor reference
abbrev Evals := EvalsFor reference
abbrev Folds := FoldsFor reference

theorem allAt (sig : Yuta.Typing.Tidy D.sig) {T} (acc : Acc Under T) : Evals D T ∧ Folds D T :=
  allFor sig acc

theorem used.spent {u : Uses} {i} (h : used u i) : (u i).get 0 ≠ 0 := by
  exact fun e => h (by rw [Yuta.Typing.noPaid e]; rfl)

/-! ### A larger bound never changes an answer -/

section
variable {α β : Type}

def Keeps (a b : E α) := ∀ v, a = .ok v → b = .ok v

namespace ShortCircuit

/-- At sufficient depth the new run must succeed whenever the old one
succeeds. At any other depth it may fail but cannot change an answer. -/
def Sim (required : Prop) (a b : E α) :=
  ∀ x, a = .ok x → b = .ok x ∨ (¬required ∧ ∃ e, b = .error e)

variable {p : Prop}

theorem Sim.refl {a : E α} : Sim p a a := fun _ e => .inl e

theorem Sim.bind {a b : E α} {f g : α → E β} (h : Sim p a b)
    (k : ∀ v, Sim p (f v) (g v)) : Sim p (a >>= f) (b >>= g) := by
  intro v e
  obtain ⟨x,hx,r⟩ := bindOK.mp e
  rcases h x hx with eq | ⟨np,m,eq⟩
  · rw [eq]; exact k x v r
  · rw [eq]; exact .inr ⟨np,m,rfl⟩

theorem Sim.mapM {f g : α → E β} (h : ∀ x, Sim p (f x) (g x)) (xs : List α) :
    Sim p (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact .refl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    exact (h x).bind fun _ => ih.bind fun _ => .refl

/-- It suffices to simulate the *use* of a recursive result. The result
itself can be absent when the arm provably ignores it. -/
theorem Sim.fields {call call' : Value → Value → E Value}
    {again : Value → E Value} {next : Value → Value → E Value}
    (h : ∀ f x, Sim p (call f x) (call' f x))
    (k : ∀ u x, Sim p (again x >>= call u) (next u x >>= call' u))
    (xs : List Value) (bits : List Bool) (f : Value) :
    Sim p (feed call again f (xs.zip bits)) (Eval.fields call' next f xs bits) := by
  induction xs generalizing f bits with
  | nil => exact .refl
  | cons x xs ih =>
    cases bits with
    | nil => exact .refl
    | cons b bs =>
      simp only [List.zip_cons_cons,feed,Eval.fields,Eval.field]
      refine (h f x).bind fun u => ?_
      cases b
      · exact ih bs u
      · simp only [ite_true,← bind_assoc]
        exact (k u x).bind fun z => ih bs z

theorem Sim.feed {call call' : Value → Value → E Value} {again again' : Value → E Value}
    (h : ∀ f x, Sim p (call f x) (call' f x)) (k : ∀ x, Sim p (again x) (again' x)) (xs) :
    ∀ f, Sim p (feed call again f xs) (feed call' again' f xs) := by
  intro f
  have sim := Sim.fields (again := again) (next := fun _ => again') h
    (fun u x => (k x).bind (h u)) xs.unzip.1 xs.unzip.2 f
  change Sim p _ (Val.strictLoop call' again' f xs.unzip.1 xs.unzip.2) at sim
  simpa only [← Val.strictFields_eq,Val.strictFields,List.zip_unzip] using sim

theorem Sim.keeps {a b : E α} (h : Sim p a b) (required : p) : Keeps a b :=
  fun v e => (h v e).resolve_right fun fail => fail.1 required

end ShortCircuit
open ShortCircuit (Sim)

theorem Keeps.sim {a b : E α} (h : Keeps a b) : Sim True a b :=
  fun v e => .inl (h v e)

theorem Keeps.refl {a : E α} : Keeps a a := fun _ h => h
theorem Keeps.bind {a b : E α} {f g : α → E β} (h : Keeps a b) (k : ∀ v, Keeps (f v) (g v)) :
    Keeps (a >>= f) (b >>= g) :=
  (h.sim.bind fun v => (k v).sim).keeps trivial

theorem Keeps.mapM {f g : α → E β} (h : ∀ x, Keeps (f x) (g x)) (xs : List α) :
    Keeps (xs.mapM f) (xs.mapM g) :=
  (Sim.mapM (fun x => (h x).sim) xs).keeps trivial

/-- Any two answers are the same one. -/
def Agree (a b : E α) := ∀ v w, a = .ok v → b = .ok w → v = w

theorem Agree.refl {a : E α} : Agree a a := fun _ _ h k => Except.ok.inj (h.symm.trans k)

/-- Both the larger-bound proof and the short-circuit proof change only
how a selected method receives its fields. -/
theorem simulateWith (fields : Fields)
    (fields_sim : ∀ {p : Prop} {call : Value → Value → E Value} {again again' : Value → E Value}
      (n : Nat), (∀ f x, Sim p (enter (evalAt n) f x) (call f x)) →
      (∀ x, Sim p (again x) (again' x)) → ∀ xs bits f,
      Sim p (strict (enter (evalAt n)) again f xs bits) (fields call again' f xs bits))
    (n m : Nat) :
    (∀ g c, Sim (n ≤ m) (evalAt n g c) (evalWith fields m g c)) ∧
    (∀ g rs arms v, Sim (n ≤ m) (dispatchAt n g rs arms v) (dispatchWith fields m g rs arms v)) := by
  induction n generalizing m with
  | zero => exact ⟨fun _ _ _ h => absurd h nofun,fun _ _ _ _ _ h => absurd h nofun⟩
  | succ n ih =>
    cases m with
    | zero =>
      exact ⟨fun _ _ _ _ => .inr ⟨by omega,tooDeep,rfl⟩,fun _ _ _ _ _ _ => .inr ⟨by omega,tooDeep,rfl⟩⟩
    | succ m =>
      simp only [Nat.succ_le_succ_iff]
      have ih := ih m
      have call : ∀ f x, Sim (n ≤ m) (enter (evalAt n) f x) (enter (evalWith fields m) f x) := by
        intro f x
        cases f with
        | fn => exact ih.1 _ _
        | _ => exact .refl
      constructor
      · intro g c
        rw [evalAt,evalWith.eq_def strict (n+1),evalWith.eq_def fields (m+1)]
        simp only
        cases c with
        | slot | absent | fn => exact .refl
        | node => exact (Sim.mapM (ih.1 g) _).bind fun _ => .refl
        | pair => exact (ih.1 _ _).bind fun _ => (ih.1 _ _).bind fun _ => .refl
        | split =>
          refine (ih.1 _ _).bind fun v => ?_
          cases v with
          | pair => exact ih.1 _ _
          | _ => exact .refl
        | call => exact (ih.1 _ _).bind fun _ => (ih.1 _ _).bind fun _ => call _ _
        | elim => exact (ih.1 _ _).bind fun _ => ih.2 _ _ _ _
      · intro g rs arms v
        rw [dispatchAt,dispatchWith.eq_def strict (n+1),dispatchWith.eq_def fields (m+1)]
        simp only
        cases v with
        | node k j xs =>
          simp only [Eval.select]
          split
          · exact (ih.1 _ _).bind fun f => fields_sim n call (ih.2 g rs arms) xs _ f
          · exact .refl
        | _ => exact .refl

theorem evalNext (n) : (∀ g c, Keeps (evalAt n g c) (evalAt (n+1) g c)) ∧
    (∀ g rs arms v, Keeps (dispatchAt n g rs arms v) (dispatchAt (n+1) g rs arms v)) := by
  have h := simulateWith strict (fun _ call rec _ _ f => Sim.feed call rec _ f) n (n+1)
  exact ⟨fun g c => (h.1 g c).keeps (Nat.le_succ n),
    fun g rs arms v => (h.2 g rs arms v).keeps (Nat.le_succ n)⟩

theorem viewNext {B : Type} {d : Yuta.Term.Env} (n) : ∀ v : WithBody B, Keeps (viewAt d n v) (viewAt d (n+1) v) := by
  induction n with
  | zero => exact fun _ _ h => absurd h nofun
  | succ n ih =>
    intro v
    rw [viewAt.eq_def,viewAt.eq_def d (n+1+1)]
    simp only
    cases v with
    | node =>
      refine Keeps.refl.bind fun f => ?_
      split
      · exact (Keeps.mapM (fun _ => ih _) _).bind fun _ => .refl
      · exact .refl
    | pair => exact (Keeps.mapM ih _).bind fun _ => .refl
    | _ => exact .refl

theorem keepsUpto {r : Nat → E α} (h : ∀ n, Keeps (r n) (r (n+1))) {n m} (le : n ≤ m) : Keeps (r n) (r m) := by
  induction le with
  | refl => exact .refl
  | step _ ih => exact fun v e => h _ v (ih v e)

theorem agreeUpto {r : Nat → E α} (h : ∀ n, Keeps (r n) (r (n+1))) (n m : Nat) :
    Agree (r n) (r m) := fun v w a b =>
  Except.ok.inj ((keepsUpto h (Nat.le_max_left n m) v a).symm.trans
    (keepsUpto h (Nat.le_max_right n m) w b))

theorem enterAgree (f x : Value) (n m : Nat) :
    Agree (enter (evalAt n) f x) (enter (evalAt m) f x) := by
  cases f with
  | fn g c => exact agreeUpto (fun k => (evalNext k).1 (x::g) c) n m
  | _ => exact .refl

end

/-- Once a value represents a normalizing term, the term fixes every
observable result, independently of the code or the evaluation strategy. -/
theorem HoldsFor.normal {v t} (h : HoldsFor R D true v t) (sn : SN t) :
    ∃ w, Star t w ∧ Compute.settled w = true ∧
      (∀ l b, viewAt (families D.sig) l v = .ok b ↔ payload (families D.sig) l w = .ok b) ∧
      (∀ n r, computeAt n t = .ok r → r = w) ∧
      ∃ n, ∀ m ≥ n, computeAt m t = .ok w := by
  obtain ⟨n,w,done⟩ := Compute.ends sn
  have e := done n (Nat.le_refl _)
  obtain ⟨p,s⟩ := Compute.correct e
  exact ⟨w,p,s,fun l _ => shows l h p s,fun _ _ a => Compute.agrees a e,n,done⟩

/-- Any realization of the typing rules that produces a semantic value
has the same normal form observations. The bounds are independent. -/
theorem Runs.projections {r : Nat → E (WithBody Body)} {t}
    (run : Runs r (HoldsFor R D true · t)) (sn : SN t) :
    ∃ v w, HoldsFor R D true v t ∧ Star t w ∧ Compute.settled w = true ∧
      (∀ l b, viewAt (families D.sig) l v = .ok b ↔ payload (families D.sig) l w = .ok b) ∧
      (∀ n y, computeAt n t = .ok y → y = w) ∧
      (∃ n, ∀ m ≥ n, r m = .ok v) ∧ ∃ n, ∀ m ≥ n, computeAt m t = .ok w := by
  obtain ⟨v,h,ran⟩ := run
  obtain ⟨w,p,s,showing,unique,done⟩ := h.normal sn
  exact ⟨v,w,h,p,s,showing,unique,ran,done⟩

/-- Even distinct values representing convertible terms have identical
data observations. Neither equality of closures nor a common code is required. -/
theorem HoldsFor.sameView {v u t r} (h : HoldsFor R D true v t) (k : HoldsFor R D true u r)
    (sn : SN t) (eq : Join t r) (l : Nat) (b : View) :
    viewAt (families D.sig) l v = .ok b ↔ viewAt (families D.sig) l u = .ok b := by
  obtain ⟨_,p,s,project,_⟩ := h.normal sn
  exact (project l b).trans (shows l k (Yuta.Typing.starOf (eq.symm.trans p.join) s) s).symm

#print axioms HoldsFor.sameView
#print axioms evalRuns
end Surface.Machine
