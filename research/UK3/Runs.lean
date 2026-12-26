import Surface.Machine
import research.UK3.Weave

/-! Every accepted term runs on `Surface.Machine`, and shows what the kernel
shows. `Has on v t` says that the machine's value `v` stands for the closed
term `t`. With `on = false` any part may be missing; with `on = true` only what
the binder modes erase, and types, are missing. Both are proved at once, along
the order of `ComputeEnds`: the machine also evaluates erased arguments, and
they must end too. -/
namespace Surface.Machine
open UK2 UK2.Expr UK25 UK3
open UK3.Compute (Under Upto reduct push)
open YutaUsage (Mode)

variable {d : Env}

/-! ### What is read at run time -/

/-- The second channel counts the uses at run time. -/
def used (u : Uses) (i : Nat) := (u i).get 1 ≠ 0

private theorem addNone : ∀ x y : YutaUsage.Q, x + y = 0 → x = 0 ∧ y = 0 := by
  intro x y; cases x <;> cases y <;> decide
private theorem mulNone : ∀ x y : YutaUsage.Q, x * y = 0 → x = 0 ∨ y = 0 := by
  intro x y; cases x <;> cases y <;> decide

theorem used.left {u v i} (h : used u i) : used (plus u v) i := fun e => h (addNone _ _ e).1
theorem used.right {u v i} (h : used v i) : used (plus u v) i := fun e => h (addNone _ _ e).2

theorem liveWeight {b : Mode} : b.live = true ↔ b.weight.get 1 ≠ 0 := by
  cases b with
  | index | copied => decide
  | pass b => cases b <;> decide

theorem used.scale {b : Mode} {u i} (l : b.live = true) (h : used u i) : used (times b.weight u) i := by
  intro e
  rcases mulNone _ _ e with e | e
  · exact liveWeight.mp l e
  · exact h e

theorem live_consumes {b : Mode} (l : b.live = true) : b.consumes = true := by
  cases b with
  | index | copied => cases l
  | pass => rfl

theorem fitsLive {b : Mode} {u : Uses} (f : YutaUsage.Fits b (u 0)) (h : used u 0) : b.live = true := by
  refine liveWeight.mpr fun e => h ?_
  have k := (f 1).2
  rw [e] at k
  revert k
  show YutaUsage.rank ((u 0).get 1) ≤ 0 → (u 0).get 1 = 0
  generalize (u 0).get 1 = q
  cases q <;> decide

theorem used.pays {ms w k i} (p : Pays ms w k) (h : used w i) : used k i := by
  intro e
  have q := p i 1
  unfold FitsArm at q
  rw [show (k i).get 1 = 0 from e] at q
  apply h
  revert q
  generalize (w i).get 1 = z
  cases z
  · intro _; rfl
  all_goals (intro q; have := q (by decide); simp [YutaUsage.rank] at this)

/-! ### Values and the terms they stand for -/

def former : Expr → Bool
  | .univ _ | .pi .. | .sigma .. | .fam .. => true
  | _ => false

/-- The arguments of `fn`: the code of its body is made for `live`, and with
`on = true` each slot that the body reads is live and holds its value. -/
inductive Has (d : Env) : Bool → Value → Expr → Prop where
  | absent : Has d false .absent t
  | type : Star t a → former a = true → Has d on .absent t
  | node {f : Family} {row : Row} : Star t (.intro k j xs) → family d k = .ok f → f.rows[j]? = some row →
      row.fields.length = xs.length → vs.length = xs.length →
      (∀ (i : Nat) (b : Field) x v, row.fields[i]? = some b → xs[i]? = some x → vs[i]? = some v →
        Has d (on && (b.binding k).mode.live) v x) → Has d on (.node k j vs) t
  | pair {b c : Mode} : Star t (.pack (.sigma b c A B) x y) → Has d (on && b.live) v x → Has d (on && c.live) w y →
      Has d on (.pair b.live c.live v w) t
  | fn {s : Sub} {G : Ctx} {u : Uses} : Star t (run s (.lam k b A e)) → genAt d n (b.live::live) e = .ok c →
      (∀ (i : Nat) (v : Value), g[i]? = some v → Has d false v (s i)) →
      (on = true → Maps d s G []) → (on = true → Spends d (⟨b,A⟩::G) e u) → (on = true → YutaUsage.Fits b (u 0)) →
      (∀ i, on = true → used u (i+1) → live[i]? = some true ∧ i < g.length) →
      (∀ (i : Nat) (v : Value), on = true → used u (i+1) → g[i]? = some v → Has d true v (s i)) →
      Has d on (.fn g c) t

theorem Has.loose {on v t} (h : Has d on v t) : Has d false v t := by
  induction h with
  | absent => exact .absent
  | type a b => exact .type a b
  | node a b c e l _ ih => exact .node a b c e l ih
  | pair a _ _ l r => exact .pair a l r
  | fn a b _ _ _ _ _ _ ih =>
    exact .fn (G := []) (u := zero) a b ih (by simp) (by simp) (by simp) (by simp) (by simp)

theorem Has.less {on b v t} (h : Has d on v t) : Has d (on && b) v t := by
  cases b
  · rw [Bool.and_false]; exact h.loose
  · rwa [Bool.and_true]

theorem Has.back {on v t u} (h : Has d on v u) (p : Star t u) : Has d on v t := by
  cases h with
  | absent => exact .absent
  | type a b => exact .type (p.trans a) b
  | node a b c e l i => exact .node (p.trans a) b c e l i
  | pair a l r => exact .pair (p.trans a) l r
  | fn a b h1 h2 h3 h4 h5 h6 => exact .fn (p.trans a) b h1 h2 h3 h4 h5 h6

/-- What a frame `g` for code made with `live` holds, for a term that uses `u`. -/
structure Frame (d : Env) (on : Bool) (live : List Bool) (g : List Value) (s : Sub) (G : Ctx) (u : Uses) : Prop where
  loose : ∀ (i : Nat) (v : Value), g[i]? = some v → Has d false v (s i)
  typed : on = true → Maps d s G []
  slot : ∀ i, on = true → used u i → live[i]? = some true ∧ i < g.length
  full : ∀ (i : Nat) (v : Value), on = true → used u i → g[i]? = some v → Has d true v (s i)

theorem Frame.use {on on' live g s G u u'} (f : Frame d on live g s G u) (o : on' = true → on = true)
    (h : on' = true → ∀ i, used u' i → used u i) : Frame d on' live g s G u' :=
  ⟨f.loose,fun e => f.typed (o e),fun i e k => f.slot i (o e) (h e i k),fun i v e k => f.full i v (o e) (h e i k)⟩

theorem mapsPush {s : Sub} {G : Ctx} {x b} (w : Maps d s G []) (h : Judges d [] x (run s b.ty)) :
    Maps d (push s x) (b::G) [] := by
  intro i c e
  have skip : ∀ t, run (push s x) (lift 1 t) = run s t := by
    intro t
    rw [← runShift,runRun]
    exact congrArg (fun f => run f t) (funext fun i => by rw [Function.comp_apply,runVar]; rfl)
  cases i with
  | zero => cases e; rw [skip]; exact h
  | succ i =>
    have := w i c e
    rw [show i+1+1 = (i+1)+1 from rfl,← lift_add,skip]; exact this

/-- One more slot, for a binder of mode `b`. -/
theorem Frame.push {on live g s G u v x b} (f : Frame d on live g s G (tail u))
    (hv : Has d (on && b.mode.live) v x) (ty : on = true → Judges d [] x (run s b.ty))
    (l : on = true → used u 0 → b.mode.live = true) {bit} (hb : b.mode.live = true → bit = true) :
    Frame d on (bit::live) (v::g) (push s x) (b::G) u := by
  refine ⟨?_,fun o => mapsPush (f.typed o) (ty o),?_,?_⟩
  · intro i w e
    cases i with
    | zero => cases e; exact hv.loose
    | succ i => exact f.loose i w (by simpa using e)
  · intro i o k
    cases i with
    | zero => exact ⟨by simp [hb (l o k)],by simp⟩
    | succ i => simpa using f.slot i o k
  · intro i w o k e
    cases i with
    | zero => cases e; rw [o,l o k] at hv; exact hv
    | succ i => exact f.full i w o k (by simpa using e)

/-! ### Typing closed terms -/

def Parts (d : Env) (g : Ctx) (a : Expr) : Expr → Prop
  | .app f x => ∃ ty k b c e, Judges d g f ty ∧ Join ty (.pi k b c e) ∧ Judges d g x c
  | .split x _ _ => ∃ ty b c l r, Judges d g x ty ∧ Join ty (.sigma b c l r)
  | .elim key p m bs x => ∃ f ty ix, Elimination d g key p m bs f ∧ Judges d g x ty ∧ Join ty (.fam key ix)
  | .univ _ | .pi .. | .sigma .. | .fam .. => ∃ l, Join a (.univ l)
  | _ => True

theorem parts {g t a} (j : Judges d g t a) : Parts d g a t := by
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | app f v x _ _ =>
    cases x with
    | cons x _ => exact ⟨_,_,_,_,_,f,v.meaning,by rwa [runEmpty] at x⟩
  | split x v _ _ _ _ _ => exact ⟨_,_,_,_,_,x,v.meaning⟩
  | elim f a b m x v ms _ _ _ => exact ⟨_,_,_,⟨f,a,b,⟨_,m⟩,ms⟩,x,v.meaning⟩
  | univ | pi | sigma | fam => exact ⟨_,.refl _⟩
  | @conv _ t _ _ _ eq ih =>
    cases t <;> simp only [Parts] at ih ⊢ <;> try trivial
    all_goals (obtain ⟨l,h⟩ := ih; exact ⟨l,eq.meaning.symm.trans h⟩)
  | _ => trivial

theorem formerType {g a t} (h : former a = true) (j : Judges d g a t) : ∃ l, Join t (.univ l) := by
  cases a <;> first | contradiction | exact parts j

theorem noType {t a ty h} (sc : d.scoped = true) (p : Star t a) (f : former a = true) (j : Judges d [] t ty)
    (v : Join ty b) (e : Canonical.head b = some h) (n : h ≠ (0,"")) : False := by
  obtain ⟨l,k⟩ := formerType f (multiType sc j p)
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

theorem _root_.Relation.TransGen.trans_left_upto {t u v T} (r : Under t u) (p : Star v u) (h : Upto v T) : Under t T :=
  h.over ((Upto.star p).over r)

/-- Every way to evaluate `T`: as the instance of a term that has code. -/
def Evals (d : Env) (T : Expr) := ∀ on live g s G u n t c a, run s t = T → genAt d n live t = .ok c →
  Judges d [] T a → (on = true → Spends d G t u) → Frame d on live g s G u →
  Runs (fun m => evalAt m g c) (Has d on · T)

theorem enterRuns (sc : d.scoped = true) {T f x a vf vx on} {b : Mode} (ih : ∀ t, Under t T → Evals d t)
    (j : Judges d [] (.app f x) a) (up : Upto (.app f x) T) (hf : Has d on vf f) (hx : Has d (on && b.live) vx x)
    (mode : on = true → ∃ ty k c e, Judges d [] f ty ∧ Join ty (.pi k b c e)) :
    Runs (fun m => enter (evalAt m) vf vx) (Has d on · (.app f x)) := by
  obtain ⟨ty,k,b1,A,B,jf,eq,jx⟩ := parts j
  cases hf with
  | absent => exact .of .absent
  | type p h => exact (noType sc p h jf eq rfl (by simp)).elim
  | node p =>
    obtain ⟨_,_,_,_,_,q⟩ := (multiType sc jf p).shape
    cases Canonical.Join.head (q.trans eq) rfl rfl
  | pair p =>
    obtain ⟨_,_,_,_,q,_,r⟩ := (multiType sc jf p).shape
    cases Canonical.Join.head (q.symm.trans (r.trans eq)) rfl rfl
  | @fn _ k' b' A' e n live c g _ s G u p gen loose typed paid fits slot full =>
    rw [runLam] at p
    have jl := multiType sc jf p
    obtain ⟨_,_,q⟩ := jl.shape
    obtain ⟨_,rfl,dom,_⟩ := (q.trans eq).pi
    have hx' : Has d (on && b'.live) vx x := by
      cases on with
      | false => exact hx
      | true =>
        obtain ⟨_,_,_,_,j1,e1⟩ := mode rfl
        obtain ⟨_,_,q1⟩ := (multiType sc j1 p).shape
        obtain ⟨_,rfl,_⟩ := (q1.trans e1).pi
        exact hx
    have path : Star (.app f x) (.app (.lam k' b' (run s A') (run (UK3.up s) e)) x) := Compute.starApp p .refl
    have red : Red (.app (.lam k' b' (run s A') (run (UK3.up s) e)) x) (run (push s x) e) := by
      rw [← Compute.beta]; exact .beta
    have whole := path.trans (.cons red.par .refl)
    have fr : Frame d on live g s G (tail u) := ⟨loose,typed,slot,full⟩
    refine (ih _ ((reduct red).trans_left_upto path up) on _ _ _ (⟨b',A'⟩::G) u n e c a rfl gen (multiType sc j whole) paid
      (fr.push (b := ⟨b',A'⟩) hx' (fun _ => jx.cast dom.symm) (fun o l => fitsLive (fits o) l) (fun h => h))).mono
      fun v h => h.back whole

/-! ### Case analysis -/

theorem memApps {f x : Expr} {xs : List Expr} (h : x ∈ xs) : Upto x (apps f xs) := by
  induction xs generalizing f with
  | nil => cases h
  | cons y xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .part .appR (Upto.head _ _)
    · exact ih h

theorem instTyped {g seen bs xs} (h : Inst d g seen bs xs) : ∀ x ∈ xs, ∃ a, Judges d g x a := by
  induction xs generalizing seen bs with
  | nil => simp
  | cons x xs ih => cases h with | cons a b => exact List.forall_mem_cons.mpr ⟨⟨_,a⟩,ih b⟩

/-- What the arm is given: values for the arguments `xs`, whose binders are
`bs`. A result of the recursion is only known to end. -/
inductive Fed (d : Env) (on : Bool) (again : Nat → Value → E Value) :
    List (Value × Bool) → Ctx → List Expr → Prop where
  | nil : Fed d on again [] [] []
  | one : Has d (on && b.mode.live) v x → Fed d on again vs bs xs →
      Fed d on again ((v,false)::vs) (b::bs) (x::xs)
  | two : Has d (on && b.mode.live) v x →
      Runs (fun m => again m v) (Has d (on && c.mode.live) · y) → Fed d on again vs bs xs →
      Fed d on again ((v,true)::vs) (b::c::bs) (x::y::xs)

theorem feedRuns (sc : d.scoped = true) {T on again vs bs xs} (ih : ∀ t, Under t T → Evals d t)
    (fed : Fed d on again vs bs xs) : ∀ {seen f vf r}, Inst d [] seen bs xs →
      Judges d [] f (UK2.subst seen (arrows bs r)) → Has d on vf f → Under (apps f xs) T →
      Runs (fun m => feed (enter (evalAt m)) (again m) vf vs) (Has d on · (apps f xs)) := by
  have next : ∀ {seen f x b bs r}, Judges d [] x (UK2.subst seen (Binder.ty b)) →
      Judges d [] f (UK2.subst seen (arrows (b::bs) r)) →
      Judges d [] (.app f x) (UK2.subst (x::seen) (arrows bs r)) ∧
      ∃ ty k c e, Judges d [] f ty ∧ Join ty (.pi k b.mode c e) := by
    intro seen f x b bs r hx fn
    rw [← runPlug,show arrows (b::bs) r = .pi .once b.mode b.ty (arrows bs r) from rfl,runPi,runPlug] at fn
    have j := Judges.app fn .refl (x := x) (.cons (by simpa using hx) .nil)
    rw [openOne] at j
    exact ⟨j,_,_,_,_,fn,.refl _⟩
  induction fed with
  | nil => intro _ _ _ _ _ _ hf _; exact .of hf
  | one h _ rec =>
    intro seen f vf r inst fn hf un
    cases inst with
    | cons hx rest =>
      obtain ⟨j,mode⟩ := next hx fn
      simp only [feed,Bool.false_eq_true,ite_false]
      exact (enterRuns sc ih j ((Upto.head _ _).under un |> .inr) hf h fun _ => mode).bind fun w hw =>
        rec rest j hw un
  | two h rn _ rec =>
    intro seen f vf r inst fn hf un
    cases inst with
    | cons hx rest =>
      cases rest with
      | cons hy rest =>
        obtain ⟨j,mode⟩ := next hx fn
        obtain ⟨j2,mode2⟩ := next hy j
        simp only [feed,ite_true]
        refine (enterRuns sc ih j ((Upto.part .appL (Upto.head _ _)).under un |> .inr) hf h fun _ => mode).bind fun w hw => ?_
        exact rn.bind fun y hy => (enterRuns sc ih j2 ((Upto.head _ _).under un |> .inr) hw hy fun _ => mode2).bind
          fun z hz => rec rest j2 hz un

/-- A field that stays beside the result of the recursion is a live one. -/
theorem kept {on v x} {b : Mode} (h : Has d (on && b.live) v x) : Has d (on && (keep b).live) v x := by
  unfold keep
  split
  · exact h
  · exact Bool.and_false on ▸ h.loose

theorem fedGrow {on again key p m bs fs bits xs} {vs : List Value} {s out : Branch} (scope : grow key m s fs bits = .ok out)
    (len : fs.length = xs.length) (vl : vs.length = xs.length)
    (has : ∀ (i : Nat) (b : Field) x v, fs[i]? = some b → xs[i]? = some x → vs[i]? = some v →
      Has d (on && (b.binding key).mode.live) v x)
    (rec : ∀ (b : Mode) x v, .elim key p m bs x ∈ inputs key p m bs xs bits → Has d (on && b.live) v x →
      Runs (fun n => again n v) (Has d (on && b.live) · (.elim key p m bs x))) :
    ∃ more, out.ctx.reverse = s.ctx.reverse ++ more ∧
      Fed d on again (vs.zip bits) more (inputs key p m bs xs bits) := by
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
        Has d (on && (b.binding key).mode.live) v x := fun i b x v a b c => has (i+1) _ x v a b c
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

theorem mapAt {α β : Type} {f : α → E β} {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) {j : Nat} :
    (∀ x, xs[j]? = some x → ∃ y, ys[j]? = some y ∧ f x = .ok y) ∧ ys.length = xs.length := by
  induction xs generalizing ys j with
  | nil => rw [List.mapM_nil] at h; cases h; simp
  | cons a as ih =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨b,v,bs,w,rfl⟩ := h
    refine ⟨fun x e => ?_,by simp [(ih (j := 0) w).2]⟩
    cases j with
    | zero => cases e; exact ⟨_,rfl,v⟩
    | succ i => exact (ih w).1 x (by simpa using e)

/-- The arms of an analysis and their total usage. -/
def Billed (d : Env) (G : Ctx) (key : String) (p : Routes) (bs : List Expr) (k : Uses) :=
  ∃ f ps, family d key = .ok f ∧ Alternatives d G key (f.rows.zipIdx.zip (p.zip bs)) ps ∧ Bill ps k

def Folds (d : Env) (T : Expr) := ∀ on live g s G k n key p M bs cs x w a,
  Expr.elim key p M (bs.map (run s)) x = T → bs.mapM (genAt d n live) = .ok cs → Judges d [] T a →
  Has d on w x → (on = true → Billed d G key p bs k) → Frame d on live g s G k →
  Runs (fun m => dispatchAt m g p cs w) (Has d on · T)

theorem foldsAt (sc : d.scoped = true) {T} (ih : ∀ t, Under t T → Evals d t) (ihf : ∀ t, Under t T → Folds d t) :
    Folds d T := by
  intro on live g s G k n key p M bs cs x w a e gen j hw bill fr
  apply Runs.succ
  subst e
  obtain ⟨f,ty,ix,el,jx,eq⟩ := parts j
  cases hw with
  | absent => simp only [dispatchAt]; exact .of .absent
  | type q h => exact (noType sc q h jx eq rfl (by simp)).elim
  | pair q =>
    obtain ⟨_,_,_,_,q,_,r⟩ := (multiType sc jx q).shape
    cases Canonical.Join.head (q.symm.trans (r.trans eq)) rfl rfl
  | fn q =>
    rw [runLam] at q
    obtain ⟨_,_,q⟩ := (multiType sc jx q).shape
    cases Canonical.Join.head (q.trans eq) rfl rfl
  | @node _ k' j' xs vs _ _ _ path found tag flen vlen has =>
    have to : Star (.elim key p M (bs.map (run s)) x) (.elim key p M (bs.map (run s)) (.intro k' j' xs)) :=
      path.map (.elim key p M _ ·) (fun r => .elim (.same _) (.same _) r)
    have subj := multiType sc jx path
    obtain ⟨f2,row2,found2,tag2,args,q⟩ := subj.shape
    cases Canonical.Join.head (q.trans eq) rfl rfl
    cases found.symm.trans found2
    cases found.symm.trans el.found
    cases tag.symm.trans tag2
    rename_i row
    have lt := (List.getElem?_eq_some_iff.mp tag).choose
    have pj : p[j']? = some (p[j']'(by rw [el.routes]; exact lt)) := List.getElem?_eq_getElem _
    generalize p[j']'(by rw [el.routes]; exact lt) = bits at pj
    have bl : bs.length = f.rows.length := by simpa using el.arms
    have bj : bs[j']? = some (bs[j']'(by omega)) := List.getElem?_eq_getElem _
    generalize bs[j']'(by omega) = b at bj
    have arm : (bs.map (run s))[j']? = some (run s b) := by simp [bj]
    obtain ⟨c,cj,gc⟩ := (mapAt gen).1 b bj
    have z : f.rows.zipIdx[j']? = some (row,j') := by simp [tag]
    obtain ⟨sc1,scope,fn⟩ := selected el.methods (List.mem_of_getElem? (zipAt z (zipAt pj arm)))
    obtain ⟨growOK,width⟩ := built scope
    have typed := (argumentsGrow el (seen := []) growOK
      ((rowScopes sc) _ _ el.found row (List.mem_of_getElem? tag)).1 args (actual := []) ⟨rfl,rfl,.nil⟩).typed
    rw [List.append_nil,List.reverse_reverse] at typed
    have red : step (.elim key p M (bs.map (run s)) (.intro key j' xs)) =
        some (apps (run s b) (inputs key p M (bs.map (run s)) xs bits)) :=
      dispatch arm pj (by omega)
    have un : Under (apps (run s b) (inputs key p M (bs.map (run s)) xs bits)) _ :=
      (Upto.star to).over (reduct (headRed red))
    simp only [dispatchAt,pj,cj]
    have used' : ∃ ua, on = true → Spends d G b ua ∧ ∀ i, used ua i → used k i := by
      cases on with
      | false => exact ⟨zero,by simp⟩
      | true =>
        obtain ⟨f3,ps,found3,alt,bl⟩ := bill rfl
        cases found.symm.trans found3
        obtain ⟨ua,sp,pay⟩ := branchPaid alt (fun _ => bl.pays) (List.mem_of_getElem? (zipAt z (zipAt pj bj))) scope
        exact ⟨ua,fun _ => ⟨sp,fun i h => h.pays pay⟩⟩
    obtain ⟨ua,ub⟩ := used'
    refine (ih _ (.single (.inr (.elimB (List.mem_of_getElem? arm)))) on live g s G ua n b c _ rfl gc fn
      (fun o => (ub o).1) (fr.use id fun o => (ub o).2)).bind fun vf hf => ?_
    obtain ⟨more,e,fed⟩ := fedGrow (d := d) (on := on) (again := fun m => dispatchAt m g p cs) growOK
      flen vlen has (by
        intro b x v mem hx
        have i := List.mem_iff_getElem?.mp mem
        obtain ⟨_,ty⟩ := instTyped typed _ mem
        exact ihf _ ((memApps mem).under un) (on && b.live) live g s G k n key p M bs cs x v _ rfl gen ty hx
          (fun o => bill (by simp at o; exact o.1)) (fr.use (by simp; exact fun a _ => a) fun _ _ h => h))
    rw [List.reverse_nil,List.nil_append] at e
    rw [← e] at fed
    refine (feedRuns sc ih fed (seen := []) (r := sc1.goal key j' row M) typed ?_ hf un).mono fun v h =>
      h.back (to.trans (.cons (headPar red) .refl))
    simpa [arrows,Branch.expected,List.foldr_reverse] using fn

/-! ### Evaluation -/

theorem onlyRuns {on l live g s G} {x : Expr} {c n u} (ih : ∀ on u c, genAt d n live x = .ok c → (on = true → Spends d G x u) →
      Frame d on live g s G u → Runs (fun m => evalAt m g c) (Has d on · (run s x)))
    (gen : only l (genAt d n live x) = .ok c) (sp : on = true → l = true → Spends d G x u)
    (fr : Frame d on live g s G zero) (h : on = true → l = true → Frame d true live g s G u) :
    Runs (fun m => evalAt m g c) (Has d (on && l) · (run s x)) := by
  cases l with
  | false =>
    simp only [only,Bool.false_eq_true,ite_false,pureOK] at gen
    subst c
    apply Runs.succ
    simp only [evalAt,Bool.and_false]
    exact .of .absent
  | true =>
    simp only [only,ite_true] at gen
    rw [Bool.and_true]
    cases on with
    | false => exact ih _ zero c gen (by simp) fr
    | true => exact ih _ u c gen (fun _ => sp rfl rfl) (h rfl rfl)

/-- Each live argument pays for its own reads. -/
theorem actualsAt {G ms xs u} (h : Actuals d G ms xs u) {i : Nat} {b x} (hb : ms[i]? = some b) (hx : xs[i]? = some x)
    (l : b.live = true) : ∃ w, Spends d G x w ∧ ∀ j, used w j → used u j := by
  induction ms generalizing xs u i with
  | nil => simp at hb
  | cons m ms ih =>
    cases h with
    | cons a rest =>
      cases i with
      | zero => cases hb; cases hx; exact ⟨_,a (live_consumes l),fun j h => (h.scale l).left⟩
      | succ i =>
        obtain ⟨w,s,h⟩ := ih rest (by simpa using hb) (by simpa using hx)
        exact ⟨w,s,fun j k => (h j k).right⟩

theorem fieldRuns {on live g s G key n} (fr : Frame d on live g s G zero) :
    ∀ {fs : List Field} {xs : List Expr} {cs}, fs.length = xs.length →
    (∀ x ∈ xs, ∀ on u c, genAt d n live x = .ok c → (on = true → Spends d G x u) →
      Frame d on live g s G u → Runs (fun m => evalAt m g c) (Has d on · (run s x))) →
    (∀ (i : Nat) (b : Field) x, fs[i]? = some b → xs[i]? = some x → on = true → (b.binding key).mode.live = true →
      ∃ w, Spends d G x w ∧ Frame d true live g s G w) →
    (fs.zip xs).mapM (fun (f,x) => only (f.binding key).mode.live (genAt d n live x)) = .ok cs →
    Runs (fun m => cs.mapM (evalAt m g)) (fun vs => vs.length = xs.length ∧
      ∀ (i : Nat) (b : Field) x v, fs[i]? = some b → (xs.map (run s))[i]? = some x → vs[i]? = some v →
        Has d (on && (b.binding key).mode.live) v x) := by
  intro fs
  induction fs with
  | nil =>
    intro xs cs len _ _ gen
    cases xs with
    | cons => simp at len
    | nil => simp only [List.zip_nil_left,List.mapM_nil,pureOK] at gen; subst cs; exact .of (by simp)
  | cons f fs rec =>
    intro xs cs len ih sp gen
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp only [List.zip_cons_cons,List.mapM_cons,bindOK,pureOK] at gen
      obtain ⟨c,gc,cs,gs,rfl⟩ := gen
      have one : Runs (fun m => evalAt m g c) (Has d (on && (f.binding key).mode.live) · (run s x)) := by
        by_cases h : on = true ∧ (f.binding key).mode.live = true
        · obtain ⟨w,a,b⟩ := sp 0 f x rfl rfl h.1 h.2
          exact onlyRuns (ih x (List.mem_cons_self ..)) gc (fun _ _ => a) fr (fun _ _ => b)
        · exact onlyRuns (u := zero) (ih x (List.mem_cons_self ..)) gc (fun a b => (h ⟨a,b⟩).elim) fr
            (fun a b => (h ⟨a,b⟩).elim)
      simp only [List.mapM_cons]
      refine one.bind fun v hv => (rec (by simpa using len) (fun y m => ih y (List.mem_cons_of_mem _ m))
        (fun i b x hb hx => sp (i+1) b x hb hx) gs).bind fun vs hvs => .of ⟨by simp [hvs.1],?_⟩
      intro i b y w hb hy hw
      cases i with
      | zero => cases hb; cases hy; cases hw; exact hv
      | succ i => exact hvs.2 i b y w (by simpa using hb) (by simpa using hy) (by simpa using hw)

theorem usedZero {i} : ¬ used zero i := fun h => h rfl

theorem evalsAt (sc : d.scoped = true) {T} (ih : ∀ t, Under t T → Evals d t) (ihf : ∀ t, Under t T → Folds d t) :
    Evals d T := by
  have sig := signature sc
  intro on live g s G u n t code a e gen j sp fr
  have none := fr.use (u' := zero) id (fun _ _ h => (usedZero h).elim)
  cases n with
  | zero => exact absurd gen nofun
  | succ n =>
  -- The parts of `t` run, each with its own usage.
  have part : ∀ {x}, Child (run s x) T → (∃ b, Judges d [] (run s x) b) → ∀ on u c, genAt d n live x = .ok c →
      (on = true → Spends d G x u) → Frame d on live g s G u →
      Runs (fun m => evalAt m g c) (Has d on · (run s x)) :=
    fun ch ⟨_,ty⟩ on u c gc sp fr => ih _ (.single (.inr ch)) on live g s G u n _ c _ rfl gc ty sp fr
  apply Runs.succ
  cases t with
  | var i =>
    simp only [genAt,pureOK] at gen
    rw [runVar] at e
    subst e
    split at gen
    · subst code
      simp only [evalAt]
      cases v : g[i]? with
      | none =>
        cases on with
        | false => exact .of .absent
        | true =>
          cases sp rfl with
          | var =>
            have := (fr.slot i rfl (by simp [used,delta])).2
            simp at v; omega
      | some v' =>
        refine .of ?_
        cases on with
        | false => exact fr.loose i _ v
        | true => cases sp rfl with | var => exact fr.full i _ rfl (by simp [used,delta]) v
    · rename_i no
      subst code
      simp only [evalAt]
      cases on with
      | false => exact .of .absent
      | true => cases sp rfl with | var => exact (no (by simp [(fr.slot i rfl (by simp [used,delta])).1])).elim
  | global => exact absurd gen nofun
  | univ | pi | sigma | fam =>
    simp only [genAt,pureOK] at gen
    subst code
    simp only [evalAt]
    refine .of (.type .refl ?_)
    subst e
    simp only [runUniv,runPi,runSigma,runFam,former]
  | lam k b A t =>
    simp only [genAt,bindOK,pureOK] at gen
    obtain ⟨c,gc,rfl⟩ := gen
    simp only [evalAt]
    refine .of ?_
    subst e
    cases on with
    | false => exact .fn (G := []) (u := zero) .refl gc fr.loose (by simp) (by simp) (by simp) (by simp) (by simp)
    | true =>
      cases sp rfl with
      | lam body fits =>
        exact .fn .refl gc fr.loose fr.typed (fun _ => body) (fun _ => fits) fr.slot fr.full
  | app f x =>
    simp only [genAt,bindOK,pureOK] at gen
    obtain ⟨cf,gf,cx,gx,rfl⟩ := gen
    rw [runApp] at e; subst e
    obtain ⟨ty,k,b0,A,B,jf,eq,jx⟩ := parts j
    simp only [evalAt]
    have plan : ∃ b : Mode, (∃ uf, Runs (fun m => evalAt m g cf) (Has d on · (run s f)) ∧ uf = zero) ∧
        Runs (fun m => evalAt m g cx) (Has d (on && b.live) · (run s x)) ∧
        (on = true → ∃ ty k c e, Judges d [] (run s f) ty ∧ Join ty (.pi k b c e)) := by
      cases on with
      | false =>
        exact ⟨.index,⟨zero,part .appL ⟨_,jf⟩ _ zero _ gf (by simp) none,rfl⟩,
          part .appR ⟨_,jx⟩ _ zero _ gx (by simp) none,by simp⟩
      | true =>
        cases sp rfl with
        | @app _ _ _ _ b _ _ uf _ v ty0 view spf act =>
          refine ⟨b,⟨zero,part .appL ⟨_,jf⟩ _ uf _ gf (fun _ => spf) (fr.use id fun _ _ h => h.left),rfl⟩,?_,fun _ => ?_⟩
          · cases l : b.live with
            | false => exact part .appR ⟨_,jx⟩ _ zero _ gx (by simp) (none.use (by simp) fun _ _ h => h)
            | true =>
              obtain ⟨w,a,h⟩ := actualsAt act (i := 0) rfl rfl l
              exact part .appR ⟨_,jx⟩ _ w _ gx (fun _ => a) (fr.use id fun _ i k => (h i k).right)
          · have v := (view.mapped s).meaning
            rw [runPi] at v
            exact ⟨_,_,_,_,substitution sig ty0 (fr.typed rfl),v⟩
    obtain ⟨b,⟨_,rf,_⟩,rx,mode⟩ := plan
    exact rf.bind fun vf hf => rx.bind fun vx hx => enterRuns sc ih j (.inl rfl) hf hx mode
  | intro key i xs =>
    simp only [genAt,bindOK] at gen
    obtain ⟨f,found,gen⟩ := gen
    split at gen
    · rename_i row tag
      simp only [bindOK,pureOK] at gen
      obtain ⟨cs,gs,rfl⟩ := gen
      rw [runIntro] at e; subst e
      obtain ⟨f2,row2,found2,tag2,args,_⟩ := j.shape
      cases found.symm.trans found2
      cases tag.symm.trans tag2
      have len : row.fields.length = xs.length := by simpa using (instLength args).symm
      simp only [evalAt]
      refine (fieldRuns none len (fun x m => part (.intro (List.mem_map_of_mem m))
        (instTyped args _ (List.mem_map_of_mem m))) ?_ gs).bind fun vs h =>
          .of (.node .refl found tag (by simpa using len) (by simpa using h.1) h.2)
      intro i b x hb hx o l
      cases sp o with
      | intro found3 tag3 act =>
        cases found.symm.trans found3
        cases tag.symm.trans tag3
        obtain ⟨w,a,h⟩ := actualsAt act (i := i) (b := (b.binding key).mode) (by simp [hb]) hx l
        exact ⟨w,a,fr.use (fun _ => o) fun _ => h⟩
    · exact absurd gen nofun
  | pack S x y =>
    have shape : ∃ b c A B cx cy, Star S (.sigma b c A B) ∧ only b.live (genAt d n live x) = .ok cx ∧
        only c.live (genAt d n live y) = .ok cy ∧ code = .pair b.live c.live cx cy := by
      simp only [genAt] at gen
      split at gen
      · simp only [bindOK,pureOK] at gen
        obtain ⟨cx,gx,cy,gy,rfl⟩ := gen
        exact ⟨_,_,_,_,_,_,.refl,gx,gy,rfl⟩
      · rw [bindOK] at gen
        obtain ⟨S',h,gen⟩ := gen
        split at gen
        · simp only [bindOK,pureOK] at gen
          obtain ⟨cx,gx,cy,gy,rfl⟩ := gen
          exact ⟨_,_,_,_,_,_,Compute.star h,gx,gy,rfl⟩
        · exact absurd gen nofun
    obtain ⟨b,c,A,B,cx,cy,path,gx,gy,rfl⟩ := shape
    rw [runPack] at e; subst e
    obtain ⟨_,_,_,_,_,args,_⟩ := j.shape
    have ty := instTyped args
    have pay : on = true → ∀ (i : Nat) m z, [b,c][i]? = some m → [x,y][i]? = some z → m.live = true →
        ∃ w, Spends d G z w ∧ Frame d true live g s G w := by
      intro o i m z hm hz l
      cases sp o with
      | pack view act =>
        obtain ⟨rfl,rfl,_⟩ := (path.join.symm.trans view.meaning).sigma
        obtain ⟨w,a,h⟩ := actualsAt act hm hz l
        exact ⟨w,a,fr.use (fun _ => o) fun _ => h⟩
    have one : ∀ (i : Nat) (m : Mode) z cz, [b,c][i]? = some m → [x,y][i]? = some z → Child (run s z) (.pack (run s S) (run s x) (run s y)) →
        (∃ b, Judges d [] (run s z) b) → only m.live (genAt d n live z) = .ok cz →
        Runs (fun k => evalAt k g cz) (Has d (on && m.live) · (run s z)) := by
      intro i m z cz hm hz ch ty gz
      by_cases h : on = true ∧ m.live = true
      · obtain ⟨w,a,q⟩ := pay h.1 i m z hm hz h.2
        exact onlyRuns (part ch ty) gz (fun _ _ => a) none (fun _ _ => q)
      · exact onlyRuns (u := zero) (part ch ty) gz (fun a b => (h ⟨a,b⟩).elim) none (fun a b => (h ⟨a,b⟩).elim)
    simp only [evalAt]
    refine (one 0 b x cx rfl rfl .packL (ty _ (by simp)) gx).bind fun v hv =>
      (one 1 c y cy rfl rfl .packR (ty _ (by simp)) gy).bind fun w hw => .of ?_
    have path' := path.map (run s) (fun h => h.sub (fun _ => .same _))
    rw [runSigma] at path'
    exact .pair (Compute.starPack path' .refl .refl) hv hw
  | split x m t =>
    simp only [genAt,bindOK,pureOK] at gen
    obtain ⟨cx,gx,ct,gt,rfl⟩ := gen
    rw [runSplit] at e; subst e
    obtain ⟨ty,b0,c0,A0,B0,jx,eq⟩ := parts j
    simp only [evalAt]
    have plan : ∃ b c A B ux v, (on = true → Spends d G x ux ∧ Spends d (⟨c,B⟩::⟨b,A⟩::G) t v ∧
        YutaUsage.Fits b (v 1) ∧ YutaUsage.Fits c (v 0) ∧ (∀ i, used ux i → used u i) ∧
        (∀ i, used v (i+2) → used u i) ∧
        ∃ ty, Judges d [] (run s x) ty ∧ Join ty (.sigma b c (run s A) (run (UK3.up s) B))) := by
      cases on with
      | false => exact ⟨.index,.index,x,x,zero,zero,by simp⟩
      | true =>
        cases sp rfl with
        | split ty0 view sx st fb fc =>
          have v := (view.mapped s).meaning
          rw [runSigma] at v
          exact ⟨_,_,_,_,_,_,fun _ => ⟨sx,st,fb,fc,fun _ h => h.left,fun _ h => used.right h,
            _,substitution sig ty0 (fr.typed rfl),v⟩⟩
    obtain ⟨b,c,A,B,ux,v,plan⟩ := plan
    refine (part .splitX ⟨_,jx⟩ on ux _ gx (fun o => (plan o).1) (fr.use id fun o => (plan o).2.2.2.2.1)).bind fun w hw => ?_
    cases hw with
    | absent => exact .of .absent
    | type p h => exact (noType sc p h jx eq rfl (by simp)).elim
    | node p =>
      obtain ⟨_,_,_,_,_,q⟩ := (multiType sc jx p).shape
      cases Canonical.Join.head (q.trans eq) rfl rfl
    | fn p =>
      rw [runLam] at p
      obtain ⟨_,_,q⟩ := (multiType sc jx p).shape
      cases Canonical.Join.head (q.trans eq) rfl rfl
    | @pair _ A1 B1 x1 y1 _ v1 v2 b1 c1 p hx hy =>
      have path : Star (.split (run s x) (run (UK3.up s) m) (run (UK3.up (UK3.up s)) t))
          (.split (.pack (.sigma b1 c1 A1 B1) x1 y1) (run (UK3.up s) m) (run (UK3.up (UK3.up s)) t)) :=
        Compute.starSplit p .refl .refl
      have red : Red (.split (.pack (.sigma b1 c1 A1 B1) x1 y1) (run (UK3.up s) m) (run (UK3.up (UK3.up s)) t))
          (run (push (push s x1) y1) t) := by
        rw [← Compute.two]; exact .pair
      have whole := path.trans (.cons red.par .refl)
      have info : on = true → b = b1 ∧ c = c1 ∧ Judges d [] x1 (run s A) ∧ Judges d [] y1 (run (push s x1) B) := by
        intro o
        obtain ⟨_,_,_,_,_,_,ty1,j1,e1⟩ := plan o
        obtain ⟨_,_,_,_,q,args,r⟩ := (multiType sc j1 p).shape
        obtain ⟨rfl,rfl,h1,h2⟩ := (q.symm.trans (r.trans e1)).sigma
        obtain ⟨rfl,rfl,_⟩ := (r.trans e1).sigma
        cases args with
        | cons a rest =>
          cases rest with
          | cons h _ =>
            rw [runEmpty,id_eq] at a
            refine ⟨rfl,rfl,a.cast h1,?_⟩
            rw [← Compute.beta]
            exact h.cast (h2.plugBoth _)
      have fr1 : Frame d on live g s G (tail (tail v)) := fr.use id fun o => (plan o).2.2.2.2.2.1
      have fr2 := (fr1.push (b := ⟨b,A⟩) (u := tail v) (bit := true) (v := v1) (x := x1)
        (by cases on with | false => exact hx | true => rw [(info rfl).1]; exact hx)
        (fun o => (info o).2.2.1) (fun o l => fitsLive (u := fun _ => v 1) (plan o).2.2.1 l) (fun _ => rfl)).push
        (b := ⟨c,B⟩) (u := v) (bit := true) (v := v2) (x := y1)
        (by cases on with | false => exact hy | true => rw [(info rfl).2.1]; exact hy)
        (fun o => (info o).2.2.2) (fun o l => fitsLive (plan o).2.2.2.1 l) (fun _ => rfl)
      exact (ih _ ((Upto.star path).over (reduct red)) on _ _ _ _ v n t ct a rfl gt (multiType sc j whole)
        (fun o => (plan o).2.1) fr2).mono fun w h => h.back whole
  | elim key p m bs x =>
    simp only [genAt,bindOK,pureOK] at gen
    obtain ⟨cs,gs,cx,gx,rfl⟩ := gen
    rw [runElim] at e; subst e
    obtain ⟨f,ty,ix,el,jx,eq⟩ := parts j
    simp only [evalAt]
    have plan : ∃ k, Runs (fun m => evalAt m g cx) (Has d on · (run s x)) ∧ (on = true → Billed d G key p bs k) ∧
        Frame d on live g s G k := by
      cases on with
      | false => exact ⟨zero,part .elimX ⟨_,jx⟩ _ zero _ gx (by simp) none,by simp,none⟩
      | true =>
        cases sp rfl with
        | elim found _ _ sx alt bill =>
          exact ⟨_,part .elimX ⟨_,jx⟩ _ _ _ gx (fun _ => sx) (fr.use id fun _ _ h => h.left),
            fun _ => ⟨_,_,found,alt,bill⟩,fr.use id fun _ _ h => h.right⟩
    obtain ⟨k,rx,bill,frk⟩ := plan
    exact rx.bind fun w hw => foldsAt sc ih ihf on live g s G k n key p _ bs cs _ w _ rfl gs j hw bill frk

theorem allAt (sc : d.scoped = true) {T} (acc : Acc Under T) : Evals d T ∧ Folds d T := by
  induction acc with
  | intro T _ ih => exact ⟨evalsAt sc (fun t u => (ih t u).1) (fun t u => (ih t u).2),
      foldsAt sc (fun t u => (ih t u).1) (fun t u => (ih t u).2)⟩

/-! ### Making the code -/

theorem mapRuns {go : Nat → α → E β} {P : β → Prop} (xs : List α) (h : ∀ x ∈ xs, Runs (fun n => go n x) P) :
    Runs (fun n => xs.mapM (go n)) (fun _ => True) := by
  induction xs with
  | nil => exact .of trivial
  | cons x xs ih =>
    simp only [List.mapM_cons]
    exact (h x (List.mem_cons_self ..)).bind fun _ _ =>
      (ih fun y m => h y (List.mem_cons_of_mem _ m)).bind fun _ _ => .of trivial

theorem genRuns (gl : d.globals = []) {G t a} (j : Judges d G t a) :
    SN t → ∀ live, Runs (fun n => genAt d n live t) (fun _ => True) := by
  have only' : ∀ {live x} (l : Bool), Runs (fun n => genAt d n live x) (fun _ => True) →
      Runs (fun n => only l (genAt d n live x)) (fun _ => True) := by
    intro live x l h
    cases l with
    | false => exact .of trivial
    | true => exact h
  induction j using Judges.rec (motive_2 := fun _ _ _ xs _ => ∀ x ∈ xs, SN x → ∀ live, Runs (fun n => genAt d n live x) (fun _ => True))
      (motive_3 := fun _ _ _ cs _ => ∀ z ∈ cs, SN z.2.2 → ∀ live, Runs (fun n => genAt d n live z.2.2) (fun _ => True)) with
  | global mem => rw [gl] at mem; simp at mem
  | var | univ | pi | sigma | fam => intro _ live; apply Runs.succ; simp only [genAt]; exact .of trivial
  | conv _ _ ih => exact ih
  | lam _ _ _ r =>
    intro sn live; apply Runs.succ; simp only [genAt]
    exact (r (sn.child .lamR) _).bind fun _ _ => .of trivial
  | app _ _ _ l r =>
    intro sn live; apply Runs.succ; simp only [genAt]
    exact (l (sn.child .appL) _).bind fun _ _ => (r _ (by simp) (sn.child .appR) _).bind fun _ _ => .of trivial
  | split _ _ _ _ l _ r =>
    intro sn live; apply Runs.succ; simp only [genAt]
    exact (l (sn.child .splitX) _).bind fun _ _ => (r (sn.child .splitT) _).bind fun _ _ => .of trivial
  | @pack _ S _ b c _ _ x y _ v _ _ r =>
    intro sn live; apply Runs.succ; simp only [genAt]
    have parts : ∀ b c : Mode, Runs (fun n => do
        return Code.pair b.live c.live (← only b.live (genAt d n live x)) (← only c.live (genAt d n live y))) (fun _ => True) :=
      fun b c => (only' _ (r x (by simp) (sn.child .packL) _)).bind fun _ _ =>
        (only' _ (r y (by simp) (sn.child .packR) _)).bind fun _ _ => .of trivial
    split
    · exact parts _ _
    · obtain ⟨n,S',h⟩ := Compute.ends (sn.child .packS)
      obtain ⟨st,fin⟩ := Compute.correct (h n (Nat.le_refl _))
      obtain ⟨w,p,q⟩ := st.join.symm.trans v.meaning
      cases Compute.starSettled p fin
      obtain ⟨_,_,rfl,_⟩ := q.sigma
      exact Runs.bind (P := (· = _)) ⟨_,rfl,n,h⟩ fun _ e => by subst e; exact parts _ _
  | intro found tag _ r =>
    intro sn live; apply Runs.succ; simp only [genAt]
    refine Runs.bind (P := (· = _)) ⟨_,rfl,0,fun _ _ => found⟩ fun _ e => ?_
    subst e
    simp only [tag]
    exact (mapRuns _ fun z m => only' _ (r z.2 (List.of_mem_zip m).2 (sn.child (.intro (List.of_mem_zip m).2)) live)).bind
      fun _ _ => .of trivial
  | elim found l1 l2 _ _ _ _ _ x r =>
    rename_i f _ _ _ _ _ _ p bs _ _ _ _ _
    intro sn live; apply Runs.succ; simp only [genAt]
    refine (mapRuns (P := fun _ => True) bs fun b m => ?_).bind fun _ _ => (x (sn.child .elimX) _).bind (P := fun _ => True) (Q := fun _ => True) fun _ _ => .of trivial
    obtain ⟨i,hb⟩ := List.mem_iff_getElem?.mp m
    have lt := (List.getElem?_eq_some_iff.mp hb).choose
    have a : f.rows.zipIdx[i]? = some (f.rows[i]'(by omega),i) := by simp
    have c : p[i]? = some (p[i]'(by omega)) := List.getElem?_eq_getElem _
    exact r _ (List.mem_of_getElem? (zipAt a (zipAt c hb))) (sn.child (.elimB m)) live
  | nil => rename_i m _ _; cases m
  | cons _ _ a b =>
    rename_i x m sn live
    rcases List.mem_cons.mp m with rfl | m
    · exact a sn live
    · exact b _ m sn live
  | empty => rename_i m _ _; cases m
  | branch _ _ _ a b =>
    rename_i x m sn live
    rcases List.mem_cons.mp m with rfl | m
    · exact a sn live
    · exact b _ m sn live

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

theorem noView {l t} (h : former t = true ∨ ∃ k b a e, t = .lam k b a e) {b} : payload d l t ≠ .ok b := by
  cases l with
  | zero => exact nofun
  | succ l =>
    rcases h with h | ⟨_,_,_,_,rfl⟩
    · cases t <;> first | contradiction | exact nofun
    · exact nofun

/-- The machine shows the result that the kernel shows, and only then. -/
theorem shows (l : Nat) : ∀ {v t u b}, Has d true v t → Star t u → Compute.settled u = true →
    (viewAt d l v = .ok b ↔ payload d l u = .ok b) := by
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
      rw [runLam] at q
      obtain ⟨_,_,e⟩ := lamHead (meets q p n)
      exact ⟨nofun,fun h => (noView (.inr ⟨_,_,_,_,e⟩) h).elim⟩
    | @node _ k j xs vs _ f row q found tag flen vlen has =>
      obtain ⟨us,rfl,ulen,parts⟩ := introParts (meets q p n)
      simp only [Compute.settled] at n
      simp only [viewAt,payload,bindOK,pureOK,found,Except.ok.injEq,exists_eq_left',tag,
        show row.fields.length = us.length by omega,beq_self_eq_true,ite_true]
      have list : ∀ (fs : List Field) (xs us : List Expr) (vs : List Value) out, us.length = xs.length → vs.length = xs.length →
          (∀ (i : Nat) (b : Field) x v, fs[i]? = some b → xs[i]? = some x → vs[i]? = some v →
            Has d (true && (b.binding k).mode.live) v x) →
          (∀ (i : Nat) x y, xs[i]? = some x → us[i]? = some y → Star x y) → (us.map Compute.settled).all id = true →
          (((fs.zip vs).filter fun (f,_) => (f.binding k).mode.live).mapM (fun (_,x) => viewAt d l x) = .ok out ↔
           (retained ((fs.zip us).map fun (b,x) => ((b.binding k).mode,x))).mapM (payload d l) = .ok out) := by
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
                have next : ∀ out, _ ↔ (List.flatMap (fun (m,x) => if Mode.live m then [x] else []) _).mapM (payload d l) = .ok out := next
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

/-- From some depth on, the machine makes the code of `t` and runs it, and it
shows a result exactly when the kernel does. -/
theorem runsClosed (sc : d.scoped = true) (gl : d.globals = []) {t a u} (j : Judges d [] t a) (sp : Spends d [] t u)
    (no : ∀ i, ¬ used u i) (sn : SN t) : ∃ c v, (∃ n, ∀ m ≥ n, genAt d m [] t = .ok c) ∧
      (∃ n, ∀ m ≥ n, evalAt m [] c = .ok v) ∧
      ∀ l n w b, computeAt n t = .ok w → (viewAt d l v = .ok b ↔ payload d l w = .ok b) := by
  obtain ⟨c,_,n,gen⟩ := genRuns gl j sn []
  have idv : run Expr.var t = t := by rw [idRun]; rfl
  obtain ⟨v,h,ev⟩ := (allAt sc sn.below.transGen).1 true [] [] Expr.var [] u n t c a idv (gen n (Nat.le_refl _)) j
    (fun _ => sp) ⟨by simp,fun _ i b e => by simp at e,fun i _ h => (no i h).elim,by simp⟩
  refine ⟨c,v,⟨n,gen⟩,ev,fun l n w b e => ?_⟩
  obtain ⟨p,q⟩ := Compute.correct e
  exact shows l h p q

/-! ### Accepted terms -/

/-- Only the families are read, so definitions make no difference. -/
theorem genSame {e : Env} (h : d.families = e.families) (n) : genAt d n = genAt e n := by
  have f : family d = family e := by funext k; simp [family,h]
  induction n with
  | zero => rfl
  | succ n ih => funext live t; simp only [genAt,ih,f]

theorem viewSame {e : Env} (h : d.families = e.families) (n) : viewAt d n = viewAt e n := by
  have f : family d = family e := by funext k; simp [family,h]
  induction n with
  | zero => rfl
  | succ n ih => funext v; simp only [viewAt,ih,f]

theorem payloadSame {e : Env} (h : d.families = e.families) (n) : payload d n = payload e n := by
  have f : family d = family e := by funext k; simp [family,h]
  induction n with
  | zero => rfl
  | succ n ih => funext t; simp only [payload,ih,f]

/-- Every closed accepted term runs, once its definitions are unfolded. The
bounds of the three steps are separate because each has one answer from some
bound on. -/
theorem runs {q : Request} {t} (closed : q.ctx = []) (h : q.check d t = .ok ()) :
    ∃ c v, (∃ n, ∀ m ≥ n, genAt d m [] (expanded d t) = .ok c) ∧ (∃ n, ∀ m ≥ n, evalAt m [] c = .ok v) ∧
      ∀ l n w b, computeAt n (expanded d t) = .ok w → (viewAt d l v = .ok b ↔ payload d l w = .ok b) := by
  have sc : Env.scoped {d with globals := []} = true := by
    simpa only [Env.scoped,List.all_nil,Bool.true_and] using
      (Bool.and_eq_true _ _ |>.mp (Env.auditScoped (checkedForm h).1)).2
  obtain ⟨j,p,_,sp,_⟩ := expandedUse h
  simp only [closed,List.map_nil,List.length_nil,Nat.not_lt_zero,ite_false] at j sp
  obtain ⟨c,v,gen,ev,sh⟩ := runsClosed sc rfl j sp (fun i h => h rfl) (checkedStrong h).2
  refine ⟨c,v,?_,ev,?_⟩
  · simpa only [genSame (e := {d with globals := []}) (d := d) rfl] using gen
  · simpa only [viewSame (e := {d with globals := []}) (d := d) rfl,payloadSame (e := {d with globals := []}) (d := d) rfl] using sh

theorem mapBack {α β : Type} {f : α → E β} {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) {y} (m : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => rw [List.mapM_nil] at h; cases h; cases m
  | cons x xs ih =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨b,v,bs,w,rfl⟩ := h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨x,List.mem_cons_self ..,v⟩
    · obtain ⟨z,a,b⟩ := ih w m; exact ⟨z,List.mem_cons_of_mem _ a,b⟩

theorem freeCharge {plans : List (List Mode × Info)} {i} (h : ∀ q ∈ plans, q.2.use i = 0) : charge plans i = 0 := by
  have z : ∀ c, cost plans i c = 0 := by
    intro c
    unfold cost
    rw [ite_eq_left (List.all_eq_true.mpr fun q m => by simp only [h q m]; match c with | 0 | 1 => rfl)]
  apply YutaUsage.Grade.ext
  intro c
  simp only [charge,z]
  match c with | 0 | 1 => rfl

/-- A checked term that mentions no global uses none. -/
theorem ownUses (d : Env) (n : Nat) : ∀ {live g t p}, infer d n live g t = .ok p → (∀ ds, expand ds t = t) →
    ∀ i, g.length ≤ i → p.use i = 0 := by
  have both : ∀ {a b : YutaUsage.D}, a = 0 → b = 0 → a + b = 0 := by intro a b h k; rw [h,k]; exact YutaUsage.Rig.za _
  induction n with
  | zero => intro _ _ _ _ h; exact absurd h nofun
  | succ n ih =>
    intro live g t p h clean i le
    have args : ∀ {live seen bs xs u}, checkArgsFrom (fun l => infer d n l g) live seen bs xs = .ok u →
        (∀ x ∈ xs, ∀ ds, expand ds x = x) → u i = 0 := by
      intro live seen bs
      induction bs generalizing seen with
      | nil =>
        intro xs u ok _
        cases xs with
        | nil => cases ok; rfl
        | cons => simp [checkArgsFrom,throw] at ok
      | cons b bs rec =>
        intro xs u ok cl
        cases xs with
        | nil => simp [checkArgsFrom,throw] at ok
        | cons x xs =>
          simp only [checkArgsFrom,bindOK,pureOK] at ok
          obtain ⟨p,a,_,_,v,h,rfl⟩ := ok
          refine both ?_ (rec h fun y m => cl y (List.mem_cons_of_mem _ m))
          rw [Binder.scale,ih a (cl x (List.mem_cons_self ..)) i le]
          exact (YutaUsage.Rig.mc _ _).trans (YutaUsage.Rig.zm _)
    cases t <;> simp only [infer,bindOK,pureOK,checkArgs,discardOK] at h
    case univ => subst p; rfl
    case var =>
      split at h
      · rename_i e
        cases h
        have := (List.getElem?_eq_some_iff.mp e).choose
        simp only
        split
        · rename_i c; simp at c; omega
        · rfl
      · contradiction
    case global key =>
      have := clean [(key,.univ 0)]
      simp [expand] at this
    case pi => obtain ⟨_,_,_,_,_,_,rfl⟩ := h; rfl
    case sigma => obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h; rfl
    case fam => obtain ⟨_,_,_,_,rfl⟩ := h; rfl
    case lam =>
      simp only [expand,Expr.lam.injEq,true_and] at clean
      obtain ⟨_,_,_,_,v,body,_,_,h⟩ := h
      have z := ih body (fun ds => (clean ds).2) (i+1) (by simpa using le)
      split at h
      · rw [bindOK] at h
        obtain ⟨_,_,h⟩ := h
        cases h; exact z
      · cases h; exact z
    case app =>
      simp only [expand,Expr.app.injEq] at clean
      obtain ⟨_,a,_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact both (ih a (fun ds => (clean ds).1) i le) (args u (by simpa using fun ds => (clean ds).2))
      · contradiction
    case pack =>
      simp only [expand,Expr.pack.injEq] at clean
      obtain ⟨_,_,_,_,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact args u (by simpa using ⟨fun ds => (clean ds).2.1,fun ds => (clean ds).2.2⟩)
      · contradiction
    case split =>
      simp only [expand,Expr.split.injEq] at clean
      obtain ⟨_,x,_,_,h⟩ := h
      split at h
      · simp only [bindOK,pureOK] at h
        obtain ⟨_,_,_,e,_,_,_,_,_,_,rfl⟩ := h
        exact both (ih x (fun ds => (clean ds).1) i le) (ih e (fun ds => (clean ds).2.2) (i+2) (by simpa using le))
      · contradiction
    case intro =>
      simp only [expand,Expr.intro.injEq,true_and] at clean
      obtain ⟨_,f,h⟩ := h
      split at h
      · rw [bindOK] at h
        obtain ⟨_,u,h⟩ := h
        cases h
        exact args u fun x m ds => List.map_inj_left.mp ((clean ds).trans (List.map_id _).symm) x m
      · contradiction
    case elim =>
      simp only [expand,Expr.elim.injEq,true_and] at clean
      obtain ⟨_,_,h⟩ := h
      split at h
      · simp only [bindOK] at h
        obtain ⟨_,_,_,_,_,_,_,x,_,_,h⟩ := h
        split at h
        · split at h
          · rw [bindOK] at h
            obtain ⟨_,plans,h⟩ := h
            cases h
            refine both (ih x (fun ds => (clean ds).2.2) i le) ?_
            refine freeCharge fun q mem => ?_
            obtain ⟨z,m,e⟩ := mapBack plans mem
            simp only [bindOK,pureOK] at e
            obtain ⟨_,_,_,run,_,_,rfl⟩ := e
            exact ih run (fun ds => List.map_inj_left.mp ((clean ds).2.1.trans (List.map_id _).symm) _ (mem_zip_arm m)) i le
          · contradiction
        · contradiction
      · contradiction

/-- In a linked environment, which is never audited again, the same holds for
every closed term that is checked after its definitions were unfolded. This is
the case of `yuta --run`. -/
theorem runsLinked {free} {s : Weaving} (g : Good free s) {n t p} (ok : infer s.env n true [] t = .ok p)
    (clean : ∀ ds, expand ds t = t) :
    ∃ c v, (∃ n, ∀ m ≥ n, genAt s.env m [] t = .ok c) ∧ (∃ n, ∀ m ≥ n, evalAt m [] c = .ok v) ∧
      ∀ l n w b, computeAt n t = .ok w → (viewAt s.env l v = .ok b ↔ payload s.env l w = .ok b) := by
  obtain ⟨_,m,_⟩ := g.trusted.unfold g.base g.closed
  have sc := Env.auditScoped g.base
  have sig := UK3.signature sc
  have same : ∀ f, SigMap.act ⟨id,f⟩ t = t := fun f => by
    rw [SigMap.actClean clean id f .global]; exact SigMap.actId t
  have j := m.typed sig (UK3.sound _ _ ok) (avoidsNone _)
  have own := ownUses _ _ ok clean
  have sp := carry (F := id) (N := fun i => i < 0) (m.sends sig) sig (Carries _ _ _) (fun a => a)
    (fun a b => a.next m.closed sig b) (counts _ _ ok) (avoidsNone _) (s := Expr.var) (h := [])
    ⟨fun _ _ e => by simp at e,⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun h => h⟩,
      fun _ _ _ _ e => by simp [resources] at e,fun _ _ e => by simp at e,fun _ _ _ l => absurd l (Nat.not_lt_zero _)⟩
    (fun i u => (u (by rw [own i (Nat.zero_le _)]; rfl)).elim)
  rw [idRun,id_eq,same] at sp
  simp only [List.map_nil,same] at j
  have sn := strongNormalization g.base .nil j
  obtain ⟨c,v,gen,ev,sh⟩ := runsClosed sc rfl j sp (fun i h => h (by rw [id_eq,own i (Nat.zero_le _)]; rfl)) sn
  refine ⟨c,v,?_,ev,?_⟩
  · simpa only [genSame (e := {s.env with globals := []}) (d := s.env) rfl] using gen
  · simpa only [viewSame (e := {s.env with globals := []}) (d := s.env) rfl,payloadSame (e := {s.env with globals := []}) (d := s.env) rfl] using sh

/-! ### A larger bound never changes an answer -/

variable {α β : Type}
def Keeps (a b : E α) := ∀ v, a = .ok v → b = .ok v

theorem Keeps.refl {a : E α} : Keeps a a := fun _ h => h
theorem Keeps.bind {a b : E α} {f g : α → E β} (h : Keeps a b) (k : ∀ v, Keeps (f v) (g v)) :
    Keeps (a >>= f) (b >>= g) := by
  intro v e
  obtain ⟨x,p,q⟩ := bindOK.mp e
  exact bindOK.mpr ⟨x,h x p,k x v q⟩
theorem Keeps.mapM {f g : α → E β} (h : ∀ x, Keeps (f x) (g x)) (xs : List α) : Keeps (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact .refl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    exact (h x).bind fun _ => ih.bind fun _ => .refl

theorem Keeps.feed {call call' : Value → Value → E Value} {again again' : Value → E Value}
    (h : ∀ f x, Keeps (call f x) (call' f x)) (k : ∀ x, Keeps (again x) (again' x)) (xs) :
    ∀ f, Keeps (feed call again f xs) (feed call' again' f xs) := by
  induction xs with
  | nil => intro f; exact .refl
  | cons z xs ih =>
    intro f
    obtain ⟨x,r⟩ := z
    simp only [Machine.feed]
    refine (h f x).bind fun f => ?_
    cases r
    · exact ih f
    · exact (k x).bind fun y => (h f y).bind fun f => ih f

/-- Any two answers are the same one. -/
def Agree (a b : E α) := ∀ v w, a = .ok v → b = .ok w → v = w

theorem Agree.refl {a : E α} : Agree a a := fun _ _ h k => Except.ok.inj (h.symm.trans k)
theorem Agree.bind {a b : E α} {f g : α → E β} (h : Agree a b) (k : ∀ v, Agree (f v) (g v)) :
    Agree (a >>= f) (b >>= g) := by
  intro v w e e'
  obtain ⟨x,p,q⟩ := bindOK.mp e
  obtain ⟨y,p',q'⟩ := bindOK.mp e'
  cases h x y p p'
  exact k x v w q q'
theorem Agree.mapM {f g : α → E β} (h : ∀ x, Agree (f x) (g x)) (xs : List α) : Agree (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact .refl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    exact (h x).bind fun _ => ih.bind fun _ => .refl
theorem Agree.only {a b : E Code} (h : Agree a b) (l : Bool) : Agree (only l a) (only l b) := by
  cases l
  · exact .refl
  · exact h

theorem genAgree (n) : ∀ m live t, Agree (genAt d n live t) (genAt d m live t) := by
  induction n with
  | zero => exact fun _ _ _ _ _ h => absurd h nofun
  | succ n ih =>
    intro m live t
    cases m with
    | zero => exact fun _ _ _ h => absurd h nofun
    | succ m =>
    cases t with
    | pack s x y =>
      have part : ∀ b c : Mode, Agree (do
          return Code.pair b.live c.live (← Machine.only b.live (genAt d n live x)) (← Machine.only c.live (genAt d n live y))) (do
          return Code.pair b.live c.live (← Machine.only b.live (genAt d m live x)) (← Machine.only c.live (genAt d m live y))) :=
        fun b c => ((ih _ _ _).only _).bind fun _ => ((ih _ _ _).only _).bind fun _ => .refl
      simp only [genAt]
      split
      · exact part _ _
      · refine Agree.bind (fun v w h k => Compute.agrees h k) fun v => ?_
        split
        · exact part _ _
        · exact .refl
    | _ =>
      simp only [genAt]
      first
      | exact .refl
      | exact (ih _ _ _).bind fun _ => .refl
      | exact (ih _ _ _).bind fun _ => (ih _ _ _).bind fun _ => .refl
      | exact (Agree.mapM (ih _ _) _).bind fun _ => (ih _ _ _).bind fun _ => .refl
      | refine Agree.refl.bind fun f => ?_
        split
        · exact (Agree.mapM (fun _ => (ih _ _ _).only _) _).bind fun _ => .refl
        · exact .refl

theorem evalNext (n) : (∀ g c, Keeps (evalAt n g c) (evalAt (n+1) g c)) ∧
    (∀ g rs arms v, Keeps (dispatchAt n g rs arms v) (dispatchAt (n+1) g rs arms v)) := by
  induction n with
  | zero => exact ⟨fun _ _ _ h => absurd h nofun,fun _ _ _ _ _ h => absurd h nofun⟩
  | succ n ih =>
    have call : ∀ f x, Keeps (enter (evalAt n) f x) (enter (evalAt (n+1)) f x) := by
      intro f x
      cases f with
      | fn => exact ih.1 _ _
      | _ => exact .refl
    constructor
    · intro g c
      rw [evalAt.eq_def,evalAt.eq_def (n+1+1)]
      simp only
      cases c with
      | slot | absent | fn => exact .refl
      | node => exact (Keeps.mapM (ih.1 g) _).bind fun _ => .refl
      | pair => exact (ih.1 _ _).bind fun _ => (ih.1 _ _).bind fun _ => .refl
      | split =>
        refine (ih.1 _ _).bind fun v => ?_
        cases v with
        | pair => exact ih.1 _ _
        | _ => exact .refl
      | call => exact (ih.1 _ _).bind fun _ => (ih.1 _ _).bind fun _ => call _ _
      | elim => exact (ih.1 _ _).bind fun _ => ih.2 _ _ _ _
    · intro g rs arms v
      rw [dispatchAt.eq_def,dispatchAt.eq_def (n+1+1)]
      simp only
      cases v with
      | node k j xs =>
        simp only
        split
        · exact (ih.1 _ _).bind fun _ => Keeps.feed call (ih.2 _ _ _) _ _
        · exact .refl
      | _ => exact .refl

theorem viewNext (n) : ∀ v, Keeps (viewAt d n v) (viewAt d (n+1) v) := by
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

/-- An answer at some bound is the answer from some bound on. -/
theorem settles {r : Nat → E α} (h : ∀ n, Keeps (r n) (r (n+1))) {n v w} (e : r n = .ok v)
    (k : ∃ n, ∀ m ≥ n, r m = .ok w) : v = w := by
  obtain ⟨m,k⟩ := k
  exact Except.ok.inj ((keepsUpto h (Nat.le_max_left n m) v e).symm.trans (k _ (Nat.le_max_right n m)))

/-- At any bounds, what the machine shows is what the kernel shows. -/
theorem agrees {q : Request} {t l n w c v a b m k r} (closed : q.ctx = []) (h : q.check d t = .ok ())
    (gen : genAt d m [] (expanded d t) = .ok c) (ev : evalAt k [] c = .ok v) (ha : viewAt d l v = .ok a)
    (hw : computeAt n (expanded d t) = .ok w) (hb : payload d r w = .ok b) : a = b := by
  obtain ⟨c',v',gen',ev',sh⟩ := runs closed h
  obtain ⟨g,gen'⟩ := gen'
  cases genAgree m g _ _ _ _ gen (gen' g (Nat.le_refl _))
  cases settles (fun n => (evalNext n).1 _ _) ev ev'
  have x := keepsUpto (fun n => viewNext n v) (Nat.le_max_left l r) a ha
  have y := keepsUpto (fun n => viewNext n v) (Nat.le_max_right l r) b ((sh r n w b hw).mpr hb)
  exact Except.ok.inj (x.symm.trans y)

#print axioms runs
#print axioms runsLinked
#print axioms agrees
end Surface.Machine
