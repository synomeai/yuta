import Yuta.Surface.Kernel

/-! Every accepted term over a module without holes runs on `Surface.Machine`,
and shows what the kernel shows. The names of the module are slots like the
bound ones, so a definition, an argument and the value under a visible redex
are one case. The proof follows `t` with every body in its place, which is
strongly normalizing: what `t` reads is a part of that term. -/
namespace Surface.Machine
open UK2 UK2.Expr UK25 UK3
open UK3.Compute (Under Upto reduct push)
open OneContext (Fams Scope Admit Hands Branches Table place placeAll Item Built TermOK)
open Param (Types Insts Arms Elimination TypeOf Has Idle)
open YutaUsage (Mode Fits)

variable {D : Fams}

/-! ### The names in a term -/

/-- `t` asks for the name `i`. -/
def Reads (t : Expr) (i : Nat) : Prop := (free t).getD i false = true

theorem eitherAt (a b : List Bool) (i : Nat) : (either a b).getD i false = (a.getD i false || b.getD i false) := by
  induction a generalizing b i with
  | nil => rw [either]; simp
  | cons x a ih =>
    cases b with
    | nil => rw [either]; simp; simp
    | cons y b => rw [either]; cases i <;> simp_all
theorem tailAt (a : List Bool) (i : Nat) : a.tail.getD i false = a.getD (i+1) false := by cases a <;> simp
theorem headAt (a : List Bool) : a.headD false = a.getD 0 false := by cases a <;> simp

theorem freeAllAt (xs : List Expr) (i : Nat) : (freeAll xs).getD i false = true ↔ ∃ x ∈ xs, Reads x i := by
  induction xs with
  | nil => simp [freeAll]
  | cons x xs ih => rw [freeAll,eitherAt,Bool.or_eq_true,ih]; simp [Reads]

theorem readsVar {i j} : Reads (.var j) i ↔ i = j := by
  unfold Reads; rw [free]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append,List.length_replicate,List.getElem?_replicate]
  split
  · rename_i h; simp; omega
  · rename_i h
    by_cases e : i = j
    · subst e; simp
    · have : ([true] : List Bool)[i-j]? = none := List.getElem?_eq_none (by simp; omega)
      simp [this,e]
theorem readsLam {k b a t i} : Reads (.lam k b a t) i ↔ Reads a i ∨ Reads t (i+1) := by unfold Reads; rw [free,eitherAt,tailAt,Bool.or_eq_true]
theorem readsPi {k b a t i} : Reads (.pi k b a t) i ↔ Reads a i ∨ Reads t (i+1) := by unfold Reads; rw [free,eitherAt,tailAt,Bool.or_eq_true]
theorem readsSigma {b c a t i} : Reads (.sigma b c a t) i ↔ Reads a i ∨ Reads t (i+1) := by unfold Reads; rw [free,eitherAt,tailAt,Bool.or_eq_true]
theorem readsRedex {k b a t x i} : Reads (.app (.lam k b a t) x) i ↔ Reads t (i+1) ∨ Reads t 0 ∧ Reads x i := by
  unfold Reads; rw [free]; simp only [headAt]
  split
  · rename_i h; rw [eitherAt,tailAt,Bool.or_eq_true]; exact ⟨fun q => q.symm.imp_right fun q => ⟨h,q⟩,fun q => (q.imp_right And.right).symm⟩
  · rename_i h; rw [tailAt]; exact ⟨.inl,fun q => q.resolve_right fun q => h q.1⟩
theorem readsApp {f x i} (no : OneContext.IsLambda f = false) : Reads (.app f x) i ↔ Reads f i ∨ Reads x i := by
  unfold Reads; rw [free.eq_8 _ _ (by rintro k b a e rfl; contradiction),eitherAt,Bool.or_eq_true]
theorem readsPack {a x y i} : Reads (.pack a x y) i ↔ Reads a i ∨ Reads x i ∨ Reads y i := by
  unfold Reads; rw [free,eitherAt,eitherAt,Bool.or_eq_true,Bool.or_eq_true]
theorem readsSplit {x m t i} : Reads (.split x m t) i ↔ Reads x i ∨ Reads m (i+1) ∨ Reads t (i+2) := by
  unfold Reads; rw [free,eitherAt,eitherAt,tailAt,tailAt,tailAt,Bool.or_eq_true,Bool.or_eq_true]
theorem readsFam {k xs i} : Reads (.fam k xs) i ↔ ∃ x ∈ xs, Reads x i := by rw [← freeAllAt]; unfold Reads; rw [free]
theorem readsIntro {k j xs i} : Reads (.intro k j xs) i ↔ ∃ x ∈ xs, Reads x i := by rw [← freeAllAt]; unfold Reads; rw [free]
theorem readsElim {k p m bs x i} : Reads (.elim k p m bs x) i ↔ Reads x i ∨ Reads m i ∨ ∃ b ∈ bs, Reads b i := by
  rw [← freeAllAt]; unfold Reads; rw [free,eitherAt,eitherAt,Bool.or_eq_true,Bool.or_eq_true]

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
    intro i h; rw [place,OneContext.placeMap]
    obtain ⟨x,m,h⟩ := readsFam.mp h
    exact child (.fam (List.mem_map_of_mem m)) (u i x m h)
  | case12 s k j xs u =>
    intro i h; rw [place,OneContext.placeMap]
    obtain ⟨x,m,h⟩ := readsIntro.mp h
    exact child (.intro (List.mem_map_of_mem m)) (u i x m h)
  | case13 s k p m bs x u v w =>
    intro i h; rw [place,OneContext.placeMap]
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

/-- Slots that are read at run time: `t` asks for them and pays for them. -/
def Asked (S : Scope) (t : Expr) (u : Uses) (i : Nat) : Prop := used u i ∧ Reads t i ∧ i < S.names.length

/-! ### Values and the terms they stand for -/

theorem findFamily {d : Param.Sig} {k f} (h : d.find k = some f) : family (families d) k = .ok f.shape := by
  have e : (families d).families.lookup k = some (f.share.isSome,f.shape) := by
    unfold families Param.Sig.find Param.Table.find at *
    generalize d.fams = l at h
    induction l with
    | nil => simp at h
    | cons g l ih =>
      simp only [List.find?_cons] at h
      simp only [List.map_cons,List.lookup_cons]
      by_cases e : g.name = k
      · simp [e] at h; subst h; simp [e]
      · rw [show (g.name == k) = false by simpa using e] at h
        rw [show (k == g.name) = false by simpa using Ne.symm e]; exact ih h
  simp only [family,e]; rfl

def former : Expr → Bool
  | .univ _ | .pi .. | .sigma .. | .fam .. => true
  | _ => false

/-- `v` is what the machine has for the closed term `t`. With `on = true` it
exists at run time. A function keeps its scope: the code of the body is made for
`live`, and every slot that the body asks for holds its value. -/
inductive Holds (D : Fams) : Bool → Value → Expr → Prop where
  | absent : Holds D false .absent t
  | type : Star t a → former a = true → Holds D on .absent t
  | node {f : Param.Decl} {row : Row} : Star t (.intro k j xs) → D.sig.find k = some f → f.shape.rows[j]? = some row →
      row.fields.length = xs.length → vs.length = xs.length →
      (∀ (i : Nat) (b : Field) x v, row.fields[i]? = some b → xs[i]? = some x → vs[i]? = some v →
        Holds D (on && (b.binding k).mode.live) v x) → Holds D on (.node k j vs) t
  | pair {b c : Mode} : Star t (.pack (.sigma b c A B) x y) → Holds D (on && b.live) v x → Holds D (on && c.live) w y →
      Holds D on (.pair b.live c.live v w) t
  | fn {S : Scope} {r : Sub} {u : Uses} : Star t (place (run r ∘ S.sub) (.lam k b A e)) →
      genAt (families D.sig) n (up S.sub) (b.live::live) e = .ok c →
      (∀ (i : Nat) (v : Value), g[i]? = some v → Holds D false v (run r (S.sub i))) →
      Param.Maps D.sig r S.ctx [] → Admit D (S.bind ⟨b,S.at_ A⟩) on e u → (on = true → Fits b (u 0)) →
      (∀ i, on = true → Asked (S.bind ⟨b,S.at_ A⟩) e u (i+1) → live[i]? = some true ∧ i < g.length) →
      (∀ (i : Nat) (v : Value), on = true → Asked (S.bind ⟨b,S.at_ A⟩) e u (i+1) → g[i]? = some v → Holds D true v (run r (S.sub i))) →
      Holds D on (.fn g c) t

/-- What need not run is accepted as well. -/
theorem idleAdmit {S on t u} (a : Admit D S on t u) : ∃ v, Admit D S false t v := by
  induction a using Admit.rec
    (motive_2 := fun S _ ms xs _ _ => ∃ v, Hands D S false ms xs v)
    (motive_3 := fun S _ n key cs _ _ => ∃ qs, Branches D S false n key cs qs) with
  | var l => exact ⟨_,.var l⟩
  | univ => exact ⟨_,.univ⟩
  | pi q a b _ _ => exact ⟨_,.pi q a b⟩
  | sigma q q' a b _ _ => exact ⟨_,.sigma q q' a b⟩
  | lam q a _ _ _ y => obtain ⟨_,y⟩ := y; exact ⟨_,.lam q a y nofun⟩
  | redex q ty arg gives w _ _ _ _ x y => obtain ⟨_,x⟩ := x; obtain ⟨_,y⟩ := y; exact ⟨_,.redex q ty arg gives w (by simpa using x) y nofun⟩
  | app no f _ _ gives x y => obtain ⟨_,x⟩ := x; obtain ⟨_,y⟩ := y; exact ⟨_,.app no f x (by simpa using y) gives⟩
  | pack v a _ _ q q' _ x y => obtain ⟨_,x⟩ := x; obtain ⟨_,y⟩ := y; exact ⟨_,.pack v a (by simpa using x) (by simpa using y) q q'⟩
  | split f ty _ m _ _ x _ z => obtain ⟨_,x⟩ := x; obtain ⟨_,z⟩ := z; exact ⟨_,.split f ty x m z nofun⟩
  | fam f a q _ => exact ⟨_,.fam f a q⟩
  | intro f t _ q x => obtain ⟨_,x⟩ := x; exact ⟨_,.intro f t x q⟩
  | elim f lp lb m _ _ _ x z => obtain ⟨_,x⟩ := x; obtain ⟨_,z⟩ := z; exact ⟨_,.elim f lp lb m x z⟩
  | nil => exact ⟨_,.nil⟩
  | cons _ q _ x y => obtain ⟨_,x⟩ := x; obtain ⟨_,y⟩ := y; exact ⟨_,.cons (by simpa using x) q y⟩
  | empty => exact ⟨_,.empty⟩
  | branch s _ _ x y => obtain ⟨_,x⟩ := x; obtain ⟨_,y⟩ := y; exact ⟨_,.branch s x y⟩

theorem Holds.loose {on v t} (h : Holds D on v t) : Holds D false v t := by
  induction h with
  | absent => exact .absent
  | type a b => exact .type a b
  | node a b c e l _ ih => exact .node a b c e l ih
  | pair a _ _ l r => exact .pair a l r
  | fn a b _ m ad _ _ _ ih => obtain ⟨_,ad⟩ := idleAdmit ad; exact .fn a b ih m ad nofun nofun nofun

theorem Holds.less {on b v t} (h : Holds D on v t) : Holds D (on && b) v t := by
  cases b
  · rw [Bool.and_false]; exact h.loose
  · rwa [Bool.and_true]

theorem Holds.back {on v t u} (h : Holds D on v u) (p : Star t u) : Holds D on v t := by
  cases h with
  | absent => exact .absent
  | type a b => exact .type (p.trans a) b
  | node a b c e l i => exact .node (p.trans a) b c e l i
  | pair a l r => exact .pair (p.trans a) l r
  | fn a b h1 h2 h3 h4 h5 h6 => exact .fn (p.trans a) b h1 h2 h3 h4 h5 h6

/-- What a frame `g` holds for code made with `live`, when `P` is read. The
entries without a body stand for closed terms by `r`. -/
structure Frame (D : Fams) (on : Bool) (live : List Bool) (g : List Value) (S : Scope) (r : Sub) (P : Nat → Prop) : Prop where
  loose : ∀ (i : Nat) (v : Value), g[i]? = some v → Holds D false v (run r (S.sub i))
  typed : Param.Maps D.sig r S.ctx []
  slot : ∀ i, on = true → P i → live[i]? = some true ∧ i < g.length
  full : ∀ (i : Nat) (v : Value), on = true → P i → g[i]? = some v → Holds D true v (run r (S.sub i))

theorem Frame.use {on on' live g S r P P'} (f : Frame D on live g S r P) (o : on' = true → on = true)
    (h : on' = true → ∀ i, P' i → P i) : Frame D on' live g S r P' :=
  ⟨f.loose,f.typed,fun i e k => f.slot i (o e) (h e i k),fun i v e k => f.full i v (o e) (h e i k)⟩

theorem skipPut (s : Sub) (x t : Expr) : run (OneContext.put s x) (lift 1 t) = run s t := by
  rw [← runShift,runRun]
  exact congrArg (fun f => run f t) (funext fun i => by rw [Function.comp_apply,runVar]; rfl)

theorem bindPut (r s : Sub) (x : Expr) : run (OneContext.put r x) ∘ up s = OneContext.put (run r ∘ s) x := by
  funext i
  cases i with
  | zero => simp only [Function.comp,up,runVar]; rfl
  | succ i => simp only [Function.comp,up,skipPut]; rfl

theorem betaPlace (s : Sub) (x e : Expr) : UK2.subst [x] (place (up s) e) = place (OneContext.put s x) e := by
  rw [← runPlug,OneContext.runPlace]
  congr 1; funext i
  cases i with
  | zero => rw [Function.comp_apply,up,runVar]; rfl
  | succ i => rw [Function.comp_apply,up,runPlug]; exact Param.dropOne _ _

theorem mapsPut {s : Sub} {G : Ctx} {x b} (w : Param.Maps D.sig s G []) (h : Types D.sig [] x (run s b.ty)) :
    Param.Maps D.sig (OneContext.put s x) (b::G) [] := by
  intro i c e
  cases i with
  | zero => cases e; rw [skipPut]; exact h
  | succ i => rw [show i+1+1 = (i+1)+1 from rfl,← lift_add,skipPut]; exact w i c e

/-- One more slot, for a binder. -/
theorem Frame.push {on live g S r P v x b} (f : Frame D on live g S r P)
    (hv : Holds D (on && b.mode.live) v x) (ty : Types D.sig [] x (run r b.ty)) {P' : Nat → Prop} (next : ∀ i, P' (i+1) → P i)
    (l : on = true → P' 0 → b.mode.live = true) {bit} (hb : b.mode.live = true → bit = true) :
    Frame D on (bit::live) (v::g) (S.bind b) (OneContext.put r x) P' := by
  have at_ : ∀ i, run (OneContext.put r x) ((S.bind b).sub i) = OneContext.put (run r ∘ S.sub) x i := fun i => congrFun (bindPut r S.sub x) i
  refine ⟨?_,mapsPut f.typed ty,?_,?_⟩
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
theorem Frame.given {on live g S r P v x} {m : Mode} (f : Frame D on live g S r P) (hv : Holds D false v (run r x)) {P' : Nat → Prop}
    (next : ∀ i, P' (i+1) → P i) (now : on = true → P' 0 → m.live = true ∧ Holds D true v (run r x)) :
    Frame D on (m.live::live) (v::g) (S.put m x) r P' := by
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
  cases a <;> simp only [former,Bool.false_eq_true] at h
  case univ => cases o; exact ⟨_,p.symm⟩
  case pi => obtain ⟨_,_,_,_,rfl⟩ := o; exact ⟨_,p.symm⟩
  case sigma => obtain ⟨_,_,_,_,rfl⟩ := o; exact ⟨_,p.symm⟩
  case fam => cases o; exact ⟨_,p.symm⟩

theorem noType {t a ty b h} (sig : Param.Tidy D.sig) (p : Star t a) (f : former a = true) (j : Types D.sig [] t ty)
    (v : Join ty b) (e : Canonical.head b = some h) (n : h ≠ (0,"")) : False := by
  obtain ⟨l,k⟩ := formerType f (Param.multiType sig j p)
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
def Evals (D : Fams) (T : Expr) := ∀ on live g S r u n t c a, place (run r ∘ S.sub) t = T → genAt (families D.sig) n S.sub live t = .ok c →
  Types D.sig [] T a → Admit D S on t u → Frame D on live g S r (Asked S t u) →
  Runs (fun m => evalAt m g c) (Holds D on · T)

theorem redBeta {k b a} (s : Sub) (x e : Expr) : Red (.app (.lam k b a (place (up s) e)) x) (place (OneContext.put s x) e) := by
  rw [← betaPlace]; exact .beta

theorem enterRuns (sig : Param.Tidy D.sig) {T f x a vf vx on} {b : Mode} (ih : ∀ t, Under t T → Evals D t)
    (j : Types D.sig [] (.app f x) a) (up' : Upto (.app f x) T) (hf : Holds D on vf f) (hx : Holds D (on && b.live) vx x)
    (mode : ∃ ty k c e, Types D.sig [] f ty ∧ Join ty (.pi k b c e)) :
    Runs (fun m => enter (evalAt m) vf vx) (Holds D on · (.app f x)) := by
  obtain ⟨k,b1,A,B,jf,jx⟩ := Param.needs j
  obtain rfl : b = b1 := by
    obtain ⟨_,_,_,_,j1,e1⟩ := mode
    exact (e1.symm.trans (Param.typeUnique j1 jf)).pi.2.1
  cases hf with
  | absent => exact .of .absent
  | type p h => exact (noType sig p h jf (.refl _) rfl (by simp)).elim
  | node p =>
    obtain ⟨_,_,_,_,_,q⟩ := (Param.multiType sig jf p).form
    cases Canonical.Join.head q rfl rfl
  | pair p =>
    obtain ⟨_,_,_,_,q,_,r⟩ := (Param.multiType sig jf p).form
    cases Canonical.Join.head (q.symm.trans r) rfl rfl
  | @fn _ k' b' A' e n live c g _ S r u p gen loose typed ad fits slot full =>
    rw [place] at p
    obtain ⟨_,_,q⟩ := (Param.multiType sig jf p).form
    obtain ⟨_,rfl,dom,_⟩ := q.pi
    have whole := (Compute.starApp p (.refl (t := x))).trans (.cons (redBeta (run r ∘ S.sub) x e).par .refl)
    have fr : Frame D on live g S r (fun i => Asked (S.bind ⟨b',S.at_ A'⟩) e u (i+1)) := ⟨loose,typed,slot,full⟩
    refine (ih _ ((Upto.star (Compute.starApp p .refl)).over (reduct (redBeta (run r ∘ S.sub) x e)) |> up'.over) on _ _ _ _ u n e c a
      (by rw [← bindPut]; rfl) gen (Param.multiType sig j whole) ad
      (fr.push (b := ⟨b',S.at_ A'⟩) hx (by rw [show run r (S.at_ A') = place (run r ∘ S.sub) A' from OneContext.runPlace ..]; exact jx.cast dom.symm)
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
inductive Fed (D : Fams) (on : Bool) (again : Nat → Value → E Value) :
    List (Value × Bool) → Ctx → List Expr → Prop where
  | nil : Fed D on again [] [] []
  | one : Holds D (on && b.mode.live) v x → Fed D on again vs bs xs →
      Fed D on again ((v,false)::vs) (b::bs) (x::xs)
  | two : Holds D (on && b.mode.live) v x →
      Runs (fun m => again m v) (Holds D (on && c.mode.live) · y) → Fed D on again vs bs xs →
      Fed D on again ((v,true)::vs) (b::c::bs) (x::y::xs)

theorem feedRuns (sig : Param.Tidy D.sig) {T on again vs bs xs} (ih : ∀ t, Under t T → Evals D t)
    (fed : Fed D on again vs bs xs) : ∀ {seen f vf r}, Insts D.sig [] seen bs xs →
      Types D.sig [] f (UK2.subst seen (arrows bs r)) → Holds D on vf f → Under (apps f xs) T →
      Runs (fun m => feed (enter (evalAt m)) (again m) vf vs) (Holds D on · (apps f xs)) := by
  have next : ∀ {seen f x b bs r}, Types D.sig [] x (UK2.subst seen (Binder.ty b)) →
      Types D.sig [] f (UK2.subst seen (arrows (b::bs) r)) →
      Types D.sig [] (.app f x) (UK2.subst (x::seen) (arrows bs r)) ∧
      ∃ ty k c e, Types D.sig [] f ty ∧ Join ty (.pi k b.mode c e) := by
    intro seen f x b bs r hx fn
    rw [← runPlug,show arrows (b::bs) r = .pi .once b.mode b.ty (arrows bs r) from rfl,runPi,runPlug] at fn
    have j := Types.app fn (.refl _) (x := x) (.cons (by simpa using hx) .nil)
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
      exact (enterRuns sig ih j ((Upto.head _ _).under un |> .inr) hf h mode).bind fun w hw => rec rest j hw un
  | two h rn _ rec =>
    intro seen f vf r inst fn hf un
    cases inst with
    | cons hx rest =>
      cases rest with
      | cons hy rest =>
        obtain ⟨j,mode⟩ := next hx fn
        obtain ⟨j2,mode2⟩ := next hy j
        simp only [feed,ite_true]
        refine (enterRuns sig ih j ((Upto.part .appL (Upto.head _ _)).under un |> .inr) hf h mode).bind fun w hw => ?_
        exact rn.bind fun y hy => (enterRuns sig ih j2 ((Upto.head _ _).under un |> .inr) hw hy mode2).bind
          fun z hz => rec rest j2 hz un

/-- The parameters come first. They do not exist at run time. -/
theorem feedParams (sig : Param.Tidy D.sig) {T on} {again : Nat → Value → E Value} (ih : ∀ t, Under t T → Evals D t) {k a} :
    ∀ {Ps ps ys : List Expr} {vs : List Value} {seen past f vf}, Types D.sig [] f (Param.given k seen Ps ps a) →
      Insts D.sig [] past (Ps.map Binder.index) ys → Param.Meet seen past → Param.Meet ps ys → vs.length = ys.length →
      (∀ (i : Nat) x v, ys[i]? = some x → vs[i]? = some v → Holds D false v x) → Holds D on vf f → Under (apps f ys) T →
      Runs (fun m => feed (enter (evalAt m)) (again m) vf (vs.map (·,false))) (Holds D on · (apps f ys))
  | [],_,_,vs,_,_,_,_,_,i,_,_,len,_,hf,_ => by
    cases i
    cases vs with
    | nil => exact .of hf
    | cons => simp at len
  | P::Ps,_,_,vs,_,_,_,_,h,.cons (x := y) x r,m,.cons z zs,len,all,hf,un => by
    cases vs with
    | nil => simp at len
    | cons v vs =>
      rw [Param.given] at h
      have one := Types.app h (.refl _) (.cons (by simpa using x.cast (m.inst P).symm) .nil)
      rw [Param.dropOne] at one
      simp only [List.map_cons,feed,Bool.false_eq_true,ite_false]
      refine (enterRuns (b := .index) sig ih one ((Upto.head _ _).under un |> .inr) hf (by simpa [Mode.live] using all 0 y v rfl rfl) ⟨_,_,_,_,h,.refl _⟩).bind fun w hw => ?_
      have done := feedParams sig (again := again) (vs := vs) ih one r (.cons z m) zs (by simpa using len)
        (fun i x v a b => all (i+1) x v (by simpa using a) (by simpa using b)) hw un
      exact done

theorem feedAppend (call : Value → Value → E Value) (again : Value → E Value) (xs ys : List (Value × Bool)) :
    ∀ f, feed call again f (xs ++ ys) = feed call again f xs >>= fun f => feed call again f ys := by
  induction xs with
  | nil => intro f; rfl
  | cons z xs ih =>
    obtain ⟨x,r⟩ := z
    intro f
    simp only [List.cons_append,feed,bind_assoc]
    congr 1; funext f
    split <;> simp only [ih,bind_assoc]

/-- A field that stays beside the result of the recursion is a live one. -/
theorem kept {on v x} {b : Mode} (h : Holds D (on && b.live) v x) : Holds D (on && (keep b).live) v x := by
  unfold keep
  split
  · exact h
  · exact Bool.and_false on ▸ h.loose

theorem fedGrow {on again key p m bs fs bits xs} {vs : List Value} {s out : Branch} (scope : grow key m s fs bits = .ok out)
    (len : fs.length = xs.length) (vl : vs.length = xs.length)
    (has : ∀ (i : Nat) (b : Field) x v, fs[i]? = some b → xs[i]? = some x → vs[i]? = some v →
      Holds D (on && (b.binding key).mode.live) v x)
    (rec : ∀ (b : Mode) x v, .elim key p m bs x ∈ inputs key p m bs xs bits → Holds D (on && b.live) v x →
      Runs (fun n => again n v) (Holds D (on && b.live) · (.elim key p m bs x))) :
    ∃ more, out.ctx.reverse = s.ctx.reverse ++ more ∧
      Fed D on again (vs.zip bits) more (inputs key p m bs xs bits) := by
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
        Holds D (on && (b.binding key).mode.live) v x := fun i b x v a b c => has (i+1) _ x v a b c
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
def Billed (D : Fams) (S : Scope) (on : Bool) (key : String) (p : Routes) (bs : List Expr) (k : Uses) :=
  ∃ f ps, D.sig.find key = some f ∧ Branches D S on f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps ∧ Bill ps k

theorem armAt {S on n key cs ps} {k : Uses} (h : Branches D S on n key cs ps) (bill : ∀ q ∈ ps, UK3.Pays q.1 q.2 k) :
    ∀ {c}, c ∈ cs → ∃ u, Admit D S on c.2.2 u ∧ ∀ i, used u i → used k i := by
  induction cs generalizing ps with
  | nil => intro c m; cases m
  | cons c cs ih =>
    intro z m
    cases h with
    | branch _ a rest =>
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,a,fun i h => h.pays (bill _ (List.mem_cons_self ..))⟩
      · exact ih rest (fun q m => bill q (List.mem_cons_of_mem _ m)) m

def Folds (D : Fams) (T : Expr) := ∀ on live g S r k n key p M bs cs x w a,
  Expr.elim key p M (bs.map (place (run r ∘ S.sub))) x = T → bs.mapM (genAt (families D.sig) n S.sub live) = .ok cs → Types D.sig [] T a →
  Holds D on w x → Billed D S on key p bs k →
  Frame D on live g S r (fun i => used k i ∧ (∃ b ∈ bs, Reads b i) ∧ i < S.names.length) →
  Runs (fun m => dispatchAt m g p cs w) (Holds D on · T)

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
      | nil => exact ⟨_,.empty⟩
      | cons c cs ih => cases br with | branch s a r => obtain ⟨_,a⟩ := idleAdmit a; obtain ⟨_,r⟩ := ih _ r; exact ⟨_,.branch s a r⟩
    exact ⟨_,⟨f,qs,found,br,OneContext.spentBill qs⟩,nofun⟩

theorem foldsAt (sig : Param.Tidy D.sig) {T} (ih : ∀ t, Under t T → Evals D t) (ihf : ∀ t, Under t T → Folds D t) :
    Folds D T := by
  intro on live g S r k n key p M bs cs x w a e gen j hw bill fr
  apply Runs.succ
  subst e
  obtain ⟨f,ix,l,ffound,routes,arms,jx,size,bare,motive,methods⟩ := Param.declNeeds ⟨_,j⟩
  have el : Elimination D.sig [] key p M (bs.map (place (run r ∘ S.sub))) f (ix.take f.params) := ⟨ffound,routes,arms,size,bare,⟨_,motive⟩,methods⟩
  cases hw with
  | absent => simp only [dispatchAt]; exact .of .absent
  | type q h => exact (noType sig q h jx (.refl _) rfl (by simp)).elim
  | pair q =>
    obtain ⟨_,_,_,_,q,_,r⟩ := (Param.multiType sig jx q).form
    cases Canonical.Join.head (q.symm.trans r) rfl rfl
  | fn q =>
    rw [place] at q
    obtain ⟨_,_,q⟩ := (Param.multiType sig jx q).form
    cases Canonical.Join.head q rfl rfl
  | @node _ k' j' xs vs _ f0 row path found tag flen vlen has =>
    have to : Star (.elim key p M (bs.map (place (run r ∘ S.sub))) x) (.elim key p M (bs.map (place (run r ∘ S.sub))) (.intro k' j' xs)) :=
      path.map (.elim key p M _ ·) (fun r => .elim (.same _) (.same _) r)
    have subj := Param.multiType sig jx path
    obtain ⟨_,_,_,_,_,q⟩ := subj.form
    cases Canonical.Join.head q rfl rfl
    cases found.symm.trans ffound
    have lt := (List.getElem?_eq_some_iff.mp tag).choose
    have pj : p[j']? = some (p[j']'(by rw [routes]; exact lt)) := List.getElem?_eq_getElem _
    generalize p[j']'(by rw [routes]; exact lt) = bits at pj
    have bl : bs.length = f.shape.rows.length := by simpa using arms
    have bj : bs[j']? = some (bs[j']'(by omega)) := List.getElem?_eq_getElem _
    generalize bs[j']'(by omega) = b at bj
    have arm : (bs.map (place (run r ∘ S.sub)))[j']? = some (place (run r ∘ S.sub) b) := by simp [bj]
    obtain ⟨c,cj,gc⟩ := (mapAt gen).1 b bj
    have z : f.shape.rows.zipIdx[j']? = some (row,j') := by simp [tag]
    obtain ⟨row2,sc1,tag2,scope,fn,le,width,_,near,front,reach⟩ := Param.armParts sig el subj (.refl _) rfl arm pj
    cases tag.symm.trans tag2
    obtain ⟨b1,b2,growOK⟩ := Param.scopeOK scope
    have typed := reach.typed
    rw [List.reverse_reverse] at typed
    have red : step (.elim key p M (bs.map (place (run r ∘ S.sub))) (.intro key j' xs)) =
        some (apps (place (run r ∘ S.sub) b) (inputs key p M (bs.map (place (run r ∘ S.sub))) xs bits)) :=
      dispatch arm pj (by omega)
    have un : Under (apps (place (run r ∘ S.sub) b) (inputs key p M (bs.map (place (run r ∘ S.sub))) xs bits)) _ :=
      (Upto.star to).over (reduct (headRed red))
    rw [← Param.inputsSkip key p M _ _ le b1] at un
    simp only [dispatchAt,pj,cj]
    have bmem := List.mem_of_getElem? bj
    obtain ⟨ua,ad,ub⟩ : ∃ ua, Admit D S on b ua ∧ ∀ i, used ua i → used k i := by
      obtain ⟨f3,ps,found3,br,bl⟩ := bill
      cases found.symm.trans found3
      exact armAt br (fun q m => bl.pays m) (List.mem_of_getElem? (zipAt z (zipAt pj bj)))
    refine (ih _ (.single (.inr (.elimB (List.mem_of_getElem? arm)))) on live g S r ua n b c _ rfl gc fn ad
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
    rw [halves]
    simp only [feedAppend]
    have params : ∀ (i : Nat) x v, (xs.take f.params)[i]? = some x → (vs.take f.params)[i]? = some v → Holds D false v x := by
      intro i x v hx hv
      have l : i < f.params := by have := (List.getElem?_eq_some_iff.mp hx).choose; simp at this; omega
      rw [List.getElem?_take_of_lt l] at hx hv
      have lf : i < row.fields.length := by omega
      exact (has i _ x v (List.getElem?_eq_getElem lf) hx hv).loose
    refine (feedParams sig (again := fun m => dispatchAt m g p cs) ih fn front .nil near.symm (by simp; omega) params hf ((Upto.head _ _).under un)).bind fun vf hf => ?_
    obtain ⟨more,e,fed⟩ := fedGrow (D := D) (on := on) (again := fun m => dispatchAt m g p cs) growOK
      (by simp; omega) (by simp; omega) (vs := vs.drop f.params) (xs := xs.drop f.params) (fun i b x v hb hx hv => by
        rw [List.getElem?_drop] at hb hx hv; exact has _ b x v hb hx hv) (by
        intro b x v mem hx
        have i := List.mem_iff_getElem?.mp mem
        obtain ⟨_,ty⟩ := Param.instHas typed _ mem
        obtain ⟨k',bill',same⟩ := bill.less (b := b.live)
        exact ihf _ ((memApps mem).under un) (on && b.live) live g S r k' n key p M bs cs x v _ rfl gen ty hx
          bill' (fr.use (by simp; exact fun a _ => a) fun o i h => ⟨same o ▸ h.1,h.2⟩))
    rw [List.reverse_nil,List.nil_append] at e
    rw [← e] at fed
    refine (feedRuns sig ih fed (seen := []) (r := sc1.goal key j' row M) typed ?_ hf un).mono fun v h => ?_
    · have fn := Param.applyGiven fn front .nil near.symm
      simpa [arrows,Branch.expected,List.foldr_reverse] using fn
    · rw [Param.inputsSkip key p M _ _ le b1] at h
      exact h.back (to.trans (.cons (headPar red) .refl))

/-! ### Evaluation -/

/-- A part whose binder has mode `b` runs as far as it exists at run time. -/
theorem argRuns {on live g S r P} {b : Mode} {x : Expr} {c n v}
    (ih : ∀ on u c, genAt (families D.sig) n S.sub live x = .ok c → Admit D S on x u →
      Frame D on live g S r (Asked S x u) → Runs (fun m => evalAt m g c) (Holds D on · (place (run r ∘ S.sub) x)))
    (gen : genAt (families D.sig) n S.sub live x = .ok c) (ad : Admit D S (on && b.consumes) x v) (fr : Frame D on live g S r P)
    (h : b.live = true → ∀ i, Asked S x v i → P i) :
    Runs (fun m => evalAt m g c) (Holds D (on && b.live) · (place (run r ∘ S.sub) x)) := by
  cases l : b.live with
  | false =>
    obtain ⟨u,ad⟩ := idleAdmit ad
    rw [Bool.and_false]
    exact ih _ u c gen ad (fr.use nofun nofun)
  | true =>
    rw [live_consumes l,Bool.and_true] at ad
    rw [Bool.and_true]
    exact ih _ v c gen ad (fr.use id fun _ => h l)

theorem onlyRuns {on live g S r P} {b : Mode} {x : Expr} {c n v}
    (ih : ∀ on u c, genAt (families D.sig) n S.sub live x = .ok c → Admit D S on x u →
      Frame D on live g S r (Asked S x u) → Runs (fun m => evalAt m g c) (Holds D on · (place (run r ∘ S.sub) x)))
    (gen : only b.live (genAt (families D.sig) n S.sub live x) = .ok c) (ad : Admit D S (on && b.consumes) x v) (fr : Frame D on live g S r P)
    (h : b.live = true → ∀ i, Asked S x v i → P i) :
    Runs (fun m => evalAt m g c) (Holds D (on && b.live) · (place (run r ∘ S.sub) x)) := by
  cases l : b.live with
  | false =>
    simp only [l,only,Bool.false_eq_true,ite_false,pureOK] at gen
    subst c
    apply Runs.succ
    simp only [evalAt,Bool.and_false]
    exact .of .absent
  | true =>
    simp only [l,only,ite_true] at gen
    rw [← l]
    exact argRuns ih gen ad fr h

/-- Each argument pays for its own reads. -/
theorem handsAt {S on ms xs u} (h : Hands D S on ms xs u) {i : Nat} {b x} (hb : ms[i]? = some b) (hx : xs[i]? = some x) :
    ∃ w, Admit D S (on && b.consumes) x w ∧ (b.live = true → ∀ j, used w j → used u j) := by
  induction ms generalizing xs u i with
  | nil => simp at hb
  | cons m ms ih =>
    cases h with
    | cons a _ rest =>
      cases i with
      | zero => cases hb; cases hx; exact ⟨_,a,fun l j h => (h.scale l).left⟩
      | succ i =>
        obtain ⟨w,s,h⟩ := ih rest (by simpa using hb) (by simpa using hx)
        exact ⟨w,s,fun l j k => (h l j k).right⟩

theorem fieldRuns {on g key} {go : Expr → E Code} {pl : Expr → Expr} : ∀ {fs : List Field} {xs : List Expr} {cs}, fs.length = xs.length →
    (∀ (i : Nat) (b : Field) x c, fs[i]? = some b → xs[i]? = some x → only (b.binding key).mode.live (go x) = .ok c →
      Runs (fun m => evalAt m g c) (Holds D (on && (b.binding key).mode.live) · (pl x))) →
    (fs.zip xs).mapM (fun (f,x) => only (f.binding key).mode.live (go x)) = .ok cs →
    Runs (fun m => cs.mapM (evalAt m g)) (fun vs => vs.length = xs.length ∧
      ∀ (i : Nat) (b : Field) x v, fs[i]? = some b → (xs.map pl)[i]? = some x → vs[i]? = some v →
        Holds D (on && (b.binding key).mode.live) v x) := by
  intro fs
  induction fs with
  | nil =>
    intro xs cs len _ gen
    cases xs with
    | cons => simp at len
    | nil => simp only [List.zip_nil_left,List.mapM_nil,pureOK] at gen; subst cs; exact .of (by simp)
  | cons f fs rec =>
    intro xs cs len one gen
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp only [List.zip_cons_cons,List.mapM_cons,bindOK,pureOK] at gen
      obtain ⟨c,gc,cs,gs,rfl⟩ := gen
      simp only [List.mapM_cons]
      refine (one 0 f x c rfl rfl gc).bind fun v hv => (rec (by simpa using len)
        (fun i b x c hb hx => one (i+1) b x c hb hx) gs).bind fun vs hvs => .of ⟨by simp [hvs.1],?_⟩
      intro i b y w hb hy hw
      cases i with
      | zero => cases hb; cases hy; cases hw; exact hv
      | succ i => exact hvs.2 i b y w (by simpa using hb) (by simpa using hy) (by simpa using hw)

theorem putPush : OneContext.put = Compute.push := by funext s x i; cases i <;> rfl
theorem twoPlace (s : Sub) (x y t : Expr) : UK2.subst [y,x] (place (up (up s)) t) = place (OneContext.put (OneContext.put s x) y) t := by
  rw [← runPlug,OneContext.runPlace]
  congr 1; funext i
  match i with
  | 0 => simp [Function.comp_apply,up,runVar,OneContext.put,plug]
  | 1 => simp [Function.comp_apply,up,lift,mapVars,plug,OneContext.put]
  | i+2 =>
    simp only [Function.comp_apply,up,lift_add,runPlug,OneContext.put]
    exact (cancel [y,x] 0 (s i)).trans (lift_zero _)

theorem evalsAt (sig : Param.Tidy D.sig) {T} (ih : ∀ t, Under t T → Evals D t) (ihf : ∀ t, Under t T → Folds D t) :
    Evals D T := by
  intro on live g S r u n
  induction n generalizing on live g S u with
  | zero => intro t c a _ gen; exact absurd gen nofun
  | succ n self =>
  intro t code a e gen j ad fr
  -- The parts of `t` run, each with its own usage.
  have part : ∀ {x}, Child (place (run r ∘ S.sub) x) T → Has D.sig [] (place (run r ∘ S.sub) x) → ∀ on u c,
      genAt (families D.sig) n S.sub live x = .ok c → Admit D S on x u → Frame D on live g S r (Asked S x u) →
      Runs (fun m => evalAt m g c) (Holds D on · (place (run r ∘ S.sub) x)) :=
    fun ch ⟨_,ty⟩ on u c gc ad fr => ih _ (.single (.inr ch)) on live g S r u n _ c _ rfl gc ty ad fr
  apply Runs.succ
  cases ad with
  | @var i _ _ l =>
    simp only [genAt,pureOK] at gen
    rw [place] at e; subst e
    split at gen
    · subst code
      simp only [evalAt]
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
      subst code
      simp only [evalAt]
      cases on with
      | false => exact .of .absent
      | true => exact (no (by simp [(fr.slot i rfl ⟨by simp [used,delta],readsVar.mpr rfl,l⟩).1])).elim
  | univ | pi | sigma | fam =>
    simp only [genAt,pureOK] at gen
    subst code
    simp only [evalAt]
    refine .of (.type .refl ?_)
    subst e
    simp only [place,former]
  | @lam b _ A _ _ e' v k _ _ body close =>
    simp only [genAt,bindOK,pureOK] at gen
    obtain ⟨c,gc,rfl⟩ := gen
    simp only [evalAt]
    refine .of ?_
    subst e
    have next : ∀ i, Asked (S.bind ⟨b,S.at_ A⟩) e' v (i+1) → Asked S (.lam k b A e') (tail v) i :=
      fun i h => ⟨h.1,readsLam.mpr (.inr h.2.1),by simpa [Scope.bind] using h.2.2⟩
    exact .fn .refl gc fr.loose fr.typed body (fun o => (close o).1) (fun i o h => fr.slot i o (next i h)) (fun i w o h => fr.full i w o (next i h))
  | @redex b _ A _ _ x v e' u' k q ty arg gives _ adx ade close =>
    simp only [genAt,bindOK,pureOK] at gen
    obtain ⟨ce,ge,cx,gx,rfl⟩ := gen
    have scope : bound S.sub x = (S.put b (S.at_ x)).sub := by funext i; cases i <;> rfl
    have closed : run r (S.at_ x) = place (run r ∘ S.sub) x := OneContext.runPlace ..
    have sub : run r ∘ (S.put b (S.at_ x)).sub = OneContext.put (run r ∘ S.sub) (place (run r ∘ S.sub) x) := by
      rw [← closed]; exact OneContext.runPut ..
    rw [place,← sub] at e
    rw [scope] at ge
    have hx := Param.substitution sig arg fr.typed
    rw [closed] at hx
    simp only [evalAt]
    refine Runs.bind (P := fun w => w = .fn g ce) ?_ fun _ hf => ?_
    · exact Runs.succ (by simp only [evalAt]; exact .of rfl)
    subst hf
    have run_ : Runs (fun m => evalAt m g cx) (fun w => Holds D false w (place (run r ∘ S.sub) x) ∧ (on = true → Reads e' 0 → Holds D (on && b.live) w (place (run r ∘ S.sub) x))) := by
      by_cases h : (free e').headD false = true
      · simp only [h,only,ite_true] at gx
        have h0 : Reads e' 0 := by rwa [headAt] at h
        have mono : b.live = true → ∀ i, Asked S x v i → Asked S (.app (.lam k b A e') x) (plus (times b.weight v) (tail u')) i :=
          fun l i h => ⟨(h.1.scale l).left,readsRedex.mpr (.inr ⟨h0,h.2.1⟩),h.2.2⟩
        have up' : Upto (place (run r ∘ S.sub) x) T := by
          obtain ⟨q,w⟩ := occurs (run r ∘ (S.put b (S.at_ x)).sub) e' 0 h0
          rw [e,sub] at w
          have := Param.typedFixed hx q nofun
          exact (show Inside (place (run r ∘ S.sub) x) T by rw [← this]; exact w).upto
        refine (argRuns (P := Asked S (.app (.lam k b A e') x) (plus (times b.weight v) (tail u'))) ?_ gx adx fr mono).mono fun w h => ⟨h.loose,fun _ _ => h⟩
        intro on' v' c' gc ad' fr'
        rcases up' with same | under
        · have := self on' live g S v' x c' (S.at_ A |> run r) same gc (same ▸ hx) ad' fr'
          rwa [← same] at this
        · exact ih _ under on' live g S r v' n x c' _ rfl gc hx ad' fr'
      · simp only [h,only,Bool.false_eq_true,ite_false,pureOK] at gx
        subst cx
        refine Runs.succ ?_
        simp only [evalAt]
        exact .of ⟨.absent,fun _ h' => (h (by rw [headAt]; exact h')).elim⟩
    refine run_.bind fun vx hv => ?_
    simp only [enter]
    exact self (on := on) (live := b.live::live) (g := vx::g) (S := S.put b (S.at_ x)) (u := u') e' ce a e ge j ade
      (fr.given (closed ▸ hv.1)
        (fun i h => ⟨used.right h.1,readsRedex.mpr (.inl h.2.1),by simpa [Scope.put] using h.2.2⟩)
        (fun o h => by
          have l := fitsLive (close o) h.1
          exact ⟨l,by have := hv.2 o h.2.1; rw [o,l] at this; exact closed ▸ this⟩))
  | @app f k b A B _ _ uf x v no tf adf adx gives =>
    have e0 := e
    rw [place.eq_8 _ _ _ (by rintro k b a e rfl; contradiction)] at e; subst e
    have gen' : ∃ cf cx, genAt (families D.sig) n S.sub live f = .ok cf ∧ genAt (families D.sig) n S.sub live x = .ok cx ∧ code = .call cf cx := by
      cases f <;> first | (exfalso; contradiction) | (
        simp only [genAt,bindOK,pureOK] at gen
        obtain ⟨cf,gf,cx,gx,rfl⟩ := gen
        exact ⟨cf,cx,gf,gx,rfl⟩)
    obtain ⟨cf,cx,gf,gx,rfl⟩ := gen'
    obtain ⟨_,_,_,_,jf,jx⟩ := Param.needs j
    have tf := Param.substitution sig tf fr.typed
    rw [show run r (S.at_ f) = place (run r ∘ S.sub) f from OneContext.runPlace ..,runPi] at tf
    simp only [evalAt]
    exact (part .appL ⟨_,jf⟩ _ uf _ gf adf (fr.use id fun _ i h => ⟨h.1.left,(readsApp no).mpr (.inl h.2.1),h.2.2⟩)).bind fun vf hf =>
      (argRuns (part .appR ⟨_,jx⟩) gx adx fr fun l i h => ⟨used.right (h.1.scale l),(readsApp no).mpr (.inr h.2.1),h.2.2⟩).bind fun vx hx =>
        enterRuns sig ih j (.inl rfl) hf hx ⟨_,_,_,_,tf,.refl _⟩
  | @intro key f i row _ _ xs _ found tag hands _ =>
    simp only [genAt,bindOK,findFamily found,Except.ok.injEq,exists_eq_left',tag,pureOK] at gen
    obtain ⟨cs,gs,rfl⟩ := gen
    rw [place,OneContext.placeMap] at e; subst e
    obtain ⟨f2,row2,found2,tag2,args,_⟩ := j.form
    cases found.symm.trans found2
    cases tag.symm.trans tag2
    have len : row.fields.length = xs.length := by simpa using (Param.instLength args).symm
    simp only [evalAt]
    refine (fieldRuns (D := D) (on := on) (pl := place (run r ∘ S.sub)) len (fun i b x c hb hx gc => ?_) gs).bind fun vs h =>
      .of (.node .refl found tag (by simpa using len) (by simpa using h.1) h.2)
    have mem := List.mem_of_getElem? hx
    obtain ⟨w,ad,h⟩ := handsAt hands (i := i) (b := (b.binding key).mode) (by simp [hb]) hx
    exact onlyRuns (part (.intro (List.mem_map_of_mem mem)) (Param.instHas args _ (List.mem_map_of_mem mem))) gc ad fr
      fun l i k => ⟨h l i k.1,readsIntro.mpr ⟨x,mem,k.2.1⟩,k.2.2⟩
  | @pack b c l' r' _ a' w _ x ux y uy view ada adx ady _ _ =>
    have shape : ∃ b c A B cx cy, Star (S.at_ a') (.sigma b c A B) ∧ only b.live (genAt (families D.sig) n S.sub live x) = .ok cx ∧
        only c.live (genAt (families D.sig) n S.sub live y) = .ok cy ∧ code = .pair b.live c.live cx cy := by
      simp only [genAt] at gen
      split at gen
      · simp only [bindOK,pureOK] at gen
        obtain ⟨cx,gx,cy,gy,rfl⟩ := gen
        exact ⟨_,_,_,_,_,_,by rw [OneContext.atSigma]; exact .refl,gx,gy,rfl⟩
      · rw [bindOK] at gen
        obtain ⟨S',h,gen⟩ := gen
        split at gen
        · simp only [bindOK,pureOK] at gen
          obtain ⟨cx,gx,cy,gy,rfl⟩ := gen
          exact ⟨_,_,_,_,_,_,Compute.star h,gx,gy,rfl⟩
        · exact absurd gen nofun
    obtain ⟨b',c',A,B,cx,cy,path,gx,gy,rfl⟩ := shape
    obtain ⟨rfl,rfl,_⟩ := (path.join.symm.trans view).sigma
    rw [place] at e; subst e
    obtain ⟨_,_,_,_,_,_,hx,hy⟩ := Param.packNeeds ⟨_,j⟩
    simp only [evalAt]
    refine (onlyRuns (part .packL ⟨_,hx⟩) gx adx fr fun l i h => ⟨(h.1.scale l).left,readsPack.mpr (.inr (.inl h.2.1)),h.2.2⟩).bind fun v hv =>
      (onlyRuns (part .packR ⟨_,hy⟩) gy ady fr fun l i h => ⟨used.right (h.1.scale l),readsPack.mpr (.inr (.inr h.2.1)),h.2.2⟩).bind fun w hw => .of ?_
    have path' := path.map (run r) (fun h => h.sub (fun _ => .same _))
    rw [runSigma,show run r (S.at_ a') = place (run r ∘ S.sub) a' from OneContext.runPlace ..] at path'
    exact .pair (Compute.starPack path' .refl .refl) hv hw
  | @split b c A B _ _ x ux m w t' v tx _ adx _ adt close =>
    simp only [genAt,bindOK,pureOK] at gen
    obtain ⟨cx,gx,ct,gt,rfl⟩ := gen
    rw [place] at e; subst e
    have jx := Param.substitution sig tx fr.typed
    rw [show run r (S.at_ x) = place (run r ∘ S.sub) x from OneContext.runPlace ..,runSigma] at jx
    simp only [evalAt]
    refine (part .splitX ⟨_,jx⟩ on ux _ gx adx (fr.use id fun _ i h => ⟨h.1.left,readsSplit.mpr (.inl h.2.1),h.2.2⟩)).bind fun w hw => ?_
    cases hw with
    | absent => exact .of .absent
    | type p h => exact (noType sig p h jx (.refl _) rfl (by simp)).elim
    | node p =>
      obtain ⟨_,_,_,_,_,q⟩ := (Param.multiType sig jx p).form
      cases Canonical.Join.head q rfl rfl
    | fn p =>
      rw [place] at p
      obtain ⟨_,_,q⟩ := (Param.multiType sig jx p).form
      cases Canonical.Join.head q rfl rfl
    | @pair _ A1 B1 x1 y1 _ v1 v2 b1 c1 p hx hy =>
      have path : Star (.split (place (run r ∘ S.sub) x) (place (up (run r ∘ S.sub)) m) (place (up (up (run r ∘ S.sub))) t'))
          (.split (.pack (.sigma b1 c1 A1 B1) x1 y1) (place (up (run r ∘ S.sub)) m) (place (up (up (run r ∘ S.sub))) t')) :=
        Compute.starSplit p .refl .refl
      have red : Red (.split (.pack (.sigma b1 c1 A1 B1) x1 y1) (place (up (run r ∘ S.sub)) m) (place (up (up (run r ∘ S.sub))) t'))
          (place (OneContext.put (OneContext.put (run r ∘ S.sub) x1) y1) t') := by
        rw [← twoPlace]; exact .pair
      have whole := path.trans (.cons red.par .refl)
      obtain ⟨_,_,_,_,q,args,s⟩ := (Param.multiType sig jx p).form
      obtain ⟨rfl,rfl,h1,h2⟩ := (q.symm.trans s).sigma
      obtain ⟨rfl,rfl,_⟩ := s.sigma
      cases args with
      | cons a0 rest =>
      cases rest with
      | cons h _ =>
      rw [runEmpty,id_eq] at a0
      have ty2 : Types D.sig [] y1 (run (OneContext.put r x1) B) := by
        rw [putPush,← Compute.beta]; exact h.cast (h2.plugBoth _)
      have fr2 := (fr.push (b := ⟨b1,A⟩) (P' := fun i => Asked ((S.bind ⟨b1,A⟩).bind ⟨c1,B⟩) t' v (i+1)) (bit := true) hx (a0.cast h1)
        (fun i h => ⟨used.right h.1,readsSplit.mpr (.inr (.inr h.2.1)),by simpa [Scope.bind] using h.2.2⟩)
        (fun o h => fitsLive (u := fun _ => v 1) (close o).1 h.1) (fun _ => rfl)).push (b := ⟨c1,B⟩) (P' := Asked ((S.bind ⟨b1,A⟩).bind ⟨c1,B⟩) t' v) (bit := true) hy ty2
        (fun i h => h) (fun o h => fitsLive (close o).2 h.1) (fun _ => rfl)
      refine (ih _ ((Upto.star path).over (reduct red)) on _ _ _ _ v n t' ct a (by rw [← bindPut,← bindPut]; rfl) gt (Param.multiType sig j whole) adt fr2).mono fun w h => h.back whole
  | @elim key f _ m w _ x ux ps p bs found routes arms adm adx br =>
    simp only [genAt,bindOK,pureOK] at gen
    obtain ⟨cs,gs,cx,gx,rfl⟩ := gen
    rw [place,OneContext.placeMap] at e; subst e
    obtain ⟨_,_,_,_,_,_,jx,_⟩ := Param.declNeeds ⟨_,j⟩
    simp only [evalAt]
    exact (part .elimX ⟨_,jx⟩ _ ux _ gx adx (fr.use id fun _ i h => ⟨h.1.left,readsElim.mpr (.inl h.2.1),h.2.2⟩)).bind fun w hw =>
      foldsAt sig ih ihf on live g S r _ n key p _ bs cs _ w _ rfl gs j hw ⟨f,ps,found,br,OneContext.spentBill ps⟩
        (fr.use id fun _ i h => ⟨used.right h.1,readsElim.mpr (.inr (.inr h.2.1)),h.2.2⟩)

theorem allAt (sig : Param.Tidy D.sig) {T} (acc : Acc Under T) : Evals D T ∧ Folds D T := by
  induction acc with
  | intro T _ ih => exact ⟨evalsAt sig (fun t u => (ih t u).1) (fun t u => (ih t u).2),
      foldsAt sig (fun t u => (ih t u).1) (fun t u => (ih t u).2)⟩

/-! ### Making the code -/

theorem mapRuns {go : Nat → α → E β} {P : β → Prop} (xs : List α) (h : ∀ x ∈ xs, Runs (fun n => go n x) P) :
    Runs (fun n => xs.mapM (go n)) (fun _ => True) := by
  induction xs with
  | nil => exact .of trivial
  | cons x xs ih =>
    simp only [List.mapM_cons]
    exact (h x (List.mem_cons_self ..)).bind fun _ _ =>
      (ih fun y m => h y (List.mem_cons_of_mem _ m)).bind fun _ _ => .of trivial

theorem genRuns (ok : Param.Ready D.sig) {S on t u} (a : Admit D S on t u) : Param.Formed D.sig S.ctx → Has D.sig S.ctx (S.at_ t) →
    ∀ live, Runs (fun n => genAt (families D.sig) n S.sub live t) (fun _ => True) := by
  have only' : ∀ {s live x} (l : Bool), Runs (fun n => genAt (families D.sig) n s live x) (fun _ => True) →
      Runs (fun n => only l (genAt (families D.sig) n s live x)) (fun _ => True) := by
    intro s live x l h
    cases l with
    | false => exact .of trivial
    | true => exact h
  induction a using Admit.rec
    (motive_2 := fun S _ _ xs _ _ => Param.Formed D.sig S.ctx → (∀ x ∈ xs, Has D.sig S.ctx (S.at_ x)) →
      ∀ x ∈ xs, ∀ live, Runs (fun n => genAt (families D.sig) n S.sub live x) (fun _ => True))
    (motive_3 := fun S _ _ _ cs _ _ => Param.Formed D.sig S.ctx → (∀ c ∈ cs, Has D.sig S.ctx (S.at_ c.2.2)) →
      ∀ c ∈ cs, ∀ live, Runs (fun n => genAt (families D.sig) n S.sub live c.2.2) (fun _ => True)) with
  | var | univ | pi | sigma | fam => intro _ _ live; apply Runs.succ; simp only [genAt]; exact .of trivial
  | lam _ _ _ _ _ y =>
    intro w j live; apply Runs.succ; simp only [genAt]
    rw [OneContext.atLam] at j
    obtain ⟨u,v⟩ := Param.needs j.choose_spec
    exact (y (OneContext.formedOn w u) v _).bind fun _ _ => .of trivial
  | @redex b S _ _ _ x _ _ _ _ _ _ arg _ _ _ _ _ _ x' y =>
    intro w j live; apply Runs.succ; simp only [genAt]
    rw [OneContext.atRedex] at j
    have scope : bound S.sub x = (S.put b (S.at_ x)).sub := by funext i; cases i <;> rfl
    rw [scope]
    refine (y w j (b.live::live)).bind fun _ _ => (only' _ (x' w ⟨_,arg⟩ _)).bind fun _ _ => .of trivial
  | @app f _ _ _ _ _ _ _ x _ no f' _ _ _ x' y =>
    intro w j live
    rw [OneContext.atApp no] at j
    obtain ⟨_,_,_,_,_,z⟩ := Param.needs j.choose_spec
    have parts : Runs (fun n => do return Code.call (← genAt (families D.sig) n _ live f) (← genAt (families D.sig) n _ live x)) (fun _ => True) :=
      (x' w ⟨_,f'⟩ live).bind fun _ _ => (y w ⟨_,z⟩ live).bind fun _ _ => .of trivial
    apply Runs.succ
    cases f <;> first | (cases no; done) | (simp only [genAt]; exact parts)
  | @pack b c _ _ S a _ _ x _ y _ v _ _ _ _ _ _ x' y' =>
    intro w j live; apply Runs.succ; simp only [genAt]
    rw [OneContext.atPack] at j
    obtain ⟨⟨_,i⟩,_,_,_,_,_,hx,hy⟩ := Param.packNeeds j
    have parts : ∀ b c : Mode, Runs (fun n => do
        return Code.pair b.live c.live (← only b.live (genAt (families D.sig) n S.sub live x)) (← only c.live (genAt (families D.sig) n S.sub live y))) (fun _ => True) :=
      fun b c => (only' _ (x' w ⟨_,hx⟩ _)).bind fun _ _ => (only' _ (y' w ⟨_,hy⟩ _)).bind fun _ _ => .of trivial
    split
    · exact parts _ _
    · obtain ⟨n,S',h⟩ := Compute.ends (Param.rawSN ok w i)
      obtain ⟨st,fin⟩ := Compute.correct (h n (Nat.le_refl _))
      obtain ⟨z,p,q⟩ := st.join.symm.trans v
      cases Compute.starSettled p fin
      obtain ⟨_,_,rfl,_⟩ := q.sigma
      exact Runs.bind (P := (· = _)) ⟨_,rfl,n,h⟩ fun _ e => by subst e; exact parts _ _
  | @split b c a e S _ _ _ _ _ _ _ f ty _ _ _ _ x _ z =>
    intro w j live; apply Runs.succ; simp only [genAt]
    rw [OneContext.atSplit (.index (.sigma b c a e)) ⟨b,a⟩ ⟨c,e⟩] at j
    obtain ⟨_,z'⟩ := Param.splitNeeds ok f j
    obtain ⟨l,r⟩ := Param.needs ty.choose_spec
    exact (x w ⟨_,f⟩ _).bind fun _ _ => (z (OneContext.formedOn (OneContext.formedOn w l) r) ⟨_,z'⟩ _).bind fun _ _ => .of trivial
  | intro found tag _ _ x =>
    intro w j live; apply Runs.succ; simp only [genAt]
    rw [OneContext.atIntro] at j
    obtain ⟨_,_,_,_,i⟩ := Param.declNeeds j
    refine Runs.bind (P := (· = _)) ⟨_,rfl,0,fun _ _ => findFamily found⟩ fun _ e => ?_
    subst e
    simp only [tag]
    exact (mapRuns _ fun z m => only' _ (x w (OneContext.allMap (Param.instHas i)) z.2 (List.of_mem_zip m).2 live)).bind fun _ _ => .of trivial
  | elim _ lp lb _ _ _ _ y z =>
    rename_i f S _ _ _ _ _ _ p bs _ _ _ _ _
    intro w j live; apply Runs.succ; simp only [genAt]
    rw [OneContext.atElim] at j
    obtain ⟨_,_,_,_,lp',lb',s,_,_,_,i⟩ := Param.declNeeds j
    refine (mapRuns (P := fun _ => True) bs fun b m => ?_).bind fun _ _ => (y w ⟨_,s⟩ _).bind (P := fun _ => True) (Q := fun _ => True) fun _ _ => .of trivial
    obtain ⟨i',hb⟩ := List.mem_iff_getElem?.mp m
    have lt := (List.getElem?_eq_some_iff.mp hb).choose
    have a : f.shape.rows.zipIdx[i']? = some (f.shape.rows[i']'(by omega),i') := by simp
    have c : p[i']? = some (p[i']'(by omega)) := List.getElem?_eq_getElem _
    exact z w (OneContext.casesMem (OneContext.allMap (OneContext.armsAll lp' lb' i))) _ (List.mem_of_getElem? (zipAt a (zipAt c hb))) live
  | nil => rename_i m _; cases m
  | cons _ _ _ a b =>
    rename_i w j x m live
    rcases List.mem_cons.mp m with rfl | m
    · exact a w (j _ (List.mem_cons_self ..)) live
    · exact b w (fun x n => j x (List.mem_cons_of_mem _ n)) _ m live
  | empty => rename_i m _; cases m
  | branch _ _ _ a b =>
    rename_i w j x m live
    rcases List.mem_cons.mp m with rfl | m
    · exact a w (j _ (List.mem_cons_self ..)) live
    · exact b w (fun x n => j x (List.mem_cons_of_mem _ n)) _ m live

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
theorem shows (l : Nat) : ∀ {v t u b}, Holds D true v t → Star t u → Compute.settled u = true →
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
      have list : ∀ (fs : List Field) (xs us : List Expr) (vs : List Value) out, us.length = xs.length → vs.length = xs.length →
          (∀ (i : Nat) (b : Field) x v, fs[i]? = some b → xs[i]? = some x → vs[i]? = some v →
            Holds D (true && (b.binding k).mode.live) v x) →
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
    ∃ zs, UK3.Compute.Stars (xs.map f) zs ∧ UK3.Compute.Stars (xs.map g) zs := by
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
  induction r,t using OneContext.place.induct (motive_2 := fun r xs => ∀ x ∈ xs, ∀ s : Sub, (∀ i, Reads x i → Join (s i) (r i)) → Join (run s x) (place r x)) with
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
    have red : Red (.app (.lam k b (run s a) (run (up s) e)) (run s x)) (run (OneContext.put s (run s x)) e) := by
      rw [putPush,← Compute.beta]; exact .beta
    refine Join.trans ⟨_,.cons red.par .refl,.refl⟩ (v _ fun | 0,m => ?_ | i+1,m => h i (readsRedex.mpr (.inl m)))
    exact u s fun i n => h i (readsRedex.mpr (.inr ⟨m,n⟩))
  | case8 r f x no u v =>
    intro s h
    have no' : OneContext.IsLambda f = false := by cases f <;> first | rfl | exact (no _ _ _ _ rfl).elim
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
    rw [place,OneContext.placeMap,runFam]
    obtain ⟨_,p,q⟩ := joinStars fun x m => u x m s fun i n => h i (readsFam.mpr ⟨x,m,n⟩)
    exact ⟨_,p.under _ .fam,q.under _ .fam⟩
  | case12 r k j xs u =>
    intro s h
    rw [place,OneContext.placeMap,runIntro]
    obtain ⟨_,p,q⟩ := joinStars fun x m => u x m s fun i n => h i (readsIntro.mpr ⟨x,m,n⟩)
    exact ⟨_,p.under _ .intro,q.under _ .intro⟩
  | case13 r k p m bs x u v w =>
    intro s h
    rw [place,OneContext.placeMap,runElim]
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

/-- The kernel's values stand for what the names stand for. -/
theorem answerEntries {n} : ∀ {is : List Item} {r g}, OneContext.Whole is →
    entries (.global "") (fun _ => true) (fun _ g t => Val.eval n g t) is r = .ok g →
    Compute.FineAll 0 g ∧ ∀ i, r.getD i false = true → Join (Compute.scope 0 g i) ((OneContext.scope is).sub i) := by
  intro is
  induction is with
  | nil =>
    intro r g _ h
    simp only [entries,pureOK] at h; subst h
    exact ⟨trivial,fun i _ => by simp only [Compute.scope,Nat.zero_add]; exact ⟨_,.refl,.refl⟩⟩
  | cons it is ih =>
    intro r g w h
    obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (w it (List.mem_cons_self ..))
    have w := fun j m => w j (List.mem_cons_of_mem _ m)
    have sc : (OneContext.scope (it::is)).sub = OneContext.put (OneContext.scope is).sub ((OneContext.scope is).at_ t) := by
      simp only [OneContext.scope,Scope.add,e,Scope.put]
    simp only [entries,e,Bool.and_true] at h
    split at h
    · simp only [bindOK,pureOK] at h
      obtain ⟨g,gs,v,ev,rfl⟩ := h
      obtain ⟨fine,same⟩ := ih w gs
      simp only [eitherAt,Bool.or_eq_true] at same
      obtain ⟨fv,p⟩ := (Compute.sound 0 n).1 g fine t v ev
      refine ⟨⟨fv,fine⟩,fun i h => ?_⟩
      rw [sc]
      cases i with
      | zero => exact Join.trans ⟨_,.refl,p⟩ (joinPlace _ t _ fun i m => same i (.inl m))
      | succ i => exact same i (.inr (by rwa [tailAt]))
    · rename_i no
      simp only [bindOK,pureOK] at h
      obtain ⟨g,gs,rfl⟩ := h
      obtain ⟨fine,same⟩ := ih w gs
      refine ⟨⟨trivial,fine⟩,fun i h => ?_⟩
      rw [sc]
      cases i with
      | zero => rw [headAt] at no; exact (no h).elim
      | succ i => exact same i (by rwa [tailAt])

theorem answerSound {is : List Item} {n t w} (whole : OneContext.Whole is) (h : answerAt n is t = .ok w) :
    Star ((OneContext.scope is).at_ t) w ∧ Compute.settled w = true := by
  simp only [answerAt,bindOK] at h
  obtain ⟨g,gs,v,ev,rd⟩ := h
  obtain ⟨fine,same⟩ := answerEntries whole gs
  obtain ⟨fv,p⟩ := (Compute.sound 0 n).1 g fine t v ev
  obtain ⟨q,set⟩ := Compute.read n 0 v fv _ rd
  obtain ⟨z,a,b⟩ := Join.trans (Join.symm (joinPlace _ t _ same)) ⟨_,p.trans q,.refl⟩
  cases Compute.starSettled b set
  exact ⟨a,set⟩

/-! ### The entries -/

/-- What the machine holds for the entries: a value for every one that is asked for. -/
structure Loaded (D : Fams) (is : List Item) (r : List Bool) (g : List Value) : Prop where
  size : g.length = is.length
  loose : ∀ (i : Nat) (v : Value), g[i]? = some v → Holds D false v ((OneContext.scope is).sub i)
  full : ∀ (i : Nat) (it : Item) (v : Value), is[i]? = some it → it.mode.live = true → r.getD i false = true → g[i]? = some v →
    Holds D true v ((OneContext.scope is).sub i)

theorem namesOf (is : List Item) : (OneContext.scope is).names = is.map (·.mode) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [OneContext.scope,Scope.add]; cases i.body <;> simp [Scope.bind,Scope.put,ih]

/-- A term that is accepted over the entries runs over their values. -/
theorem evalInRuns (T : OneContext.Table D) {is r g} (h : OneContext.Built D is) (whole : OneContext.Whole is) (l : Loaded D is r g) {t a u}
    (ty : Types D.sig (OneContext.scope is).ctx ((OneContext.scope is).at_ t) a) (ad : Admit D (OneContext.scope is) true t u)
    (asks : ∀ i, Reads t i → r.getD i false = true)
    (fits : ∀ (i : Nat) (b : Mode), (is.map (·.mode))[i]? = some b → used u i → b.live = true) :
    Runs (fun n => evalIn (families D.sig) n is g t) (Holds D true · ((OneContext.scope is).at_ t)) := by
  have st := h.stands T
  have ctx := OneContext.wholeCtx whole
  have sn := Param.rawSN T.ready st.formed ty
  have idv : ∀ x, run Expr.var x = x := fun x => by rw [idRun]; rfl
  have sub : run Expr.var ∘ (OneContext.scope is).sub = (OneContext.scope is).sub := by funext i; exact idv _
  obtain ⟨c,_,n,gen⟩ := genRuns T.ready ad st.formed ⟨_,ty⟩ (is.map (·.mode.live))
  have slot : ∀ i, Asked (OneContext.scope is) t u i → ∃ it, is[i]? = some it ∧ it.mode.live = true := by
    intro i ⟨a,_,lt⟩
    rw [namesOf,List.length_map] at lt
    refine ⟨is[i],List.getElem?_eq_getElem lt,fits i _ (by simp [lt]) a⟩
  have := (allAt T.ready.tidy sn.below.transGen).1 true (is.map (·.mode.live)) g (OneContext.scope is) .var u n t c a (by rw [sub]; rfl)
    (gen n (Nat.le_refl _)) (ctx ▸ ty) ad ⟨fun i v e => by rw [idv]; exact l.loose i v e,
      fun i b e => by rw [ctx] at e; simp at e,
      fun i _ k => by
        obtain ⟨it,e,lv⟩ := slot i k
        exact ⟨by simp [e,lv],by rw [l.size]; exact (List.getElem?_eq_some_iff.mp e).choose⟩,
      fun i v _ k e => by
        obtain ⟨it,e',lv⟩ := slot i k
        rw [idv]; exact l.full i it v e' lv (asks i k.2.1) e⟩
  exact Runs.bind (P := (· = c)) ⟨c,rfl,n,gen⟩ fun _ e => by subst e; exact this

theorem used.spent {u : Uses} {i} (h : used u i) : (u i).get 0 ≠ 0 := by
  exact fun e => h (by rw [Param.noPaid e]; rfl)

theorem entriesRun (T : OneContext.Table D) : ∀ {is : List Item} (r : List Bool), OneContext.Built D is → OneContext.Whole is →
    Runs (fun n => entries .absent (·.mode.live) (evalIn (families D.sig) n) is r) (Loaded D is r) := by
  intro is
  induction is with
  | nil => intro r _ _; exact .of ⟨rfl,by simp,by simp⟩
  | cons it is ih =>
    intro r h whole
    obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (whole it (List.mem_cons_self ..))
    have w := fun j m => whole j (List.mem_cons_of_mem _ m)
    have sc : (OneContext.scope (it::is)).sub = OneContext.put (OneContext.scope is).sub ((OneContext.scope is).at_ t) := by
      simp only [OneContext.scope,Scope.add,e,Scope.put]
    cases h with
    | cons h ok =>
    simp only [entries,e]
    by_cases c : (r.headD false && it.mode.live) = true
    · simp only [c,ite_true]
      obtain ⟨c0,c1⟩ := Bool.and_eq_true _ _ |>.mp c
      refine (ih _ h w).bind fun g l => ?_
      obtain ⟨ty,_,u,ad,cap⟩ := ok.body t e
      rw [live_consumes c1] at ad
      have cap := cap (live_consumes c1)
      refine (evalInRuns T h w l ty ad (fun i m => by rw [eitherAt,show (free t).getD i false = true from m]; rfl) fun i b e m => ?_).bind fun v hv => .of ⟨by simp [l.size],?_,?_⟩
      · have := (cap i ⟨b,.univ 0⟩ (by simp only [Scope.frame,namesOf,List.getElem?_map,e,Option.map_some]) m.spent).2
        exact fitsLive (u := fun _ => u i) this m
      · intro i v' e'
        rw [sc]
        cases i with
        | zero => cases e'; exact hv.loose
        | succ i => exact l.loose i v' (by simpa using e')
      · intro i it' v' a b c e'
        rw [sc]
        cases i with
        | zero => cases e'; exact hv
        | succ i => exact l.full i it' v' (by simpa using a) b (by rw [eitherAt,tailAt,c,Bool.or_true]) (by simpa using e')
    · simp only [c,Bool.false_eq_true,ite_false]
      refine (ih _ h w).bind fun g l => .of ⟨by simp [l.size],?_,?_⟩
      · intro i v' e'
        rw [sc]
        cases i with
        | zero => cases e'; exact .absent
        | succ i => exact l.loose i v' (by simpa using e')
      · intro i it' v' a b k e'
        rw [sc]
        cases i with
        | zero => cases a; rw [headAt,k,b] at c; exact (c rfl).elim
        | succ i => exact l.full i it' v' (by simpa using a) b (by rwa [tailAt]) (by simpa using e')

/-! ### A larger bound never changes an answer -/

section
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
theorem Agree.only {a b : E Code} (h : Agree a b) (l : Bool) : Agree (Machine.only l a) (Machine.only l b) := by
  cases l
  · exact .refl
  · exact h

theorem genAgree {d : UK2.Env} (n) : ∀ m s live t, Agree (genAt d n s live t) (genAt d m s live t) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ h => absurd h nofun
  | succ n ih =>
    intro m s live t
    cases m with
    | zero => exact fun _ _ _ h => absurd h nofun
    | succ m =>
    cases t with
    | pack a x y =>
      have part : ∀ b c : Mode, Agree (do
          return Code.pair b.live c.live (← Machine.only b.live (genAt d n s live x)) (← Machine.only c.live (genAt d n s live y))) (do
          return Code.pair b.live c.live (← Machine.only b.live (genAt d m s live x)) (← Machine.only c.live (genAt d m s live y))) :=
        fun b c => ((ih _ _ _ _).only _).bind fun _ => ((ih _ _ _ _).only _).bind fun _ => .refl
      simp only [genAt]
      split
      · exact part _ _
      · refine Agree.bind (fun v w h k => Compute.agrees h k) fun v => ?_
        split
        · exact part _ _
        · exact .refl
    | app f x =>
      cases f <;> simp only [genAt]
      case lam => exact (ih _ _ _ _).bind fun _ => ((ih _ _ _ _).only _).bind fun _ => .refl
      all_goals exact (ih _ _ _ _).bind fun _ => (ih _ _ _ _).bind fun _ => .refl
    | _ =>
      simp only [genAt]
      first
      | exact .refl
      | exact (ih _ _ _ _).bind fun _ => .refl
      | exact (ih _ _ _ _).bind fun _ => (ih _ _ _ _).bind fun _ => .refl
      | exact (Agree.mapM (ih _ _ _) _).bind fun _ => (ih _ _ _ _).bind fun _ => .refl
      | refine Agree.refl.bind fun f => ?_
        split
        · exact (Agree.mapM (fun _ => (ih _ _ _ _).only _) _).bind fun _ => .refl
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

theorem viewNext {d : UK2.Env} (n) : ∀ v, Keeps (viewAt d n v) (viewAt d (n+1) v) := by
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

end

theorem Agree.evalIn {d : UK2.Env} (n m) (is g t) : Agree (evalIn d n is g t) (evalIn d m is g t) :=
  (genAgree n m _ _ _).bind fun c v w h k =>
    Except.ok.inj ((keepsUpto (fun n => (evalNext n).1 g c) (Nat.le_max_left n m) v h).symm.trans
      (keepsUpto (fun n => (evalNext n).1 g c) (Nat.le_max_right n m) w k))

theorem Agree.entries {d : UK2.Env} (n m) : ∀ is r,
    Agree (entries .absent (·.mode.live) (Machine.evalIn d n) is r) (entries .absent (·.mode.live) (Machine.evalIn d m) is r) := by
  intro is
  induction is with
  | nil => intro r; exact .refl
  | cons i is ih =>
    intro r
    simp only [Machine.entries]
    split
    · split
      · exact (ih _).bind fun g => (Agree.evalIn n m is g _).bind fun _ => .refl
      · exact (ih _).bind fun _ => .refl
    · exact (ih _).bind fun _ => .refl

theorem Agree.load {d : UK2.Env} (n m is t) : Agree (loadAt d n is t) (loadAt d m is t) :=
  (Agree.entries n m is _).bind fun g => Agree.evalIn n m is g t

/-- An accepted term over a finished module loads, and what is loaded stands for it. -/
theorem loadRuns (T : OneContext.Table D) {is : List Item} (h : OneContext.Built D is) (whole : OneContext.Whole is) {t a u}
    (ok : OneContext.TermOK D (OneContext.scope is) t a u) :
    Runs (fun n => loadAt (families D.sig) n is t) (Holds D true · ((OneContext.scope is).at_ t)) :=
  (entriesRun T (free t) h whole).bind fun g l =>
    evalInRuns T h whole l ok.typed ok.admit (fun _ m => m) fun i b e m =>
      fitsLive (u := fun _ => u i) (ok.budget i ⟨b,.univ 0⟩ (by simp only [Scope.frame,namesOf,List.getElem?_map,e,Option.map_some])) m

/-- Every term that the kernel accepts over a finished module runs over that
module, and the machine shows what the kernel computes: `w` is the result with
every body in its place, and what `answerAt` returns. Nothing is translated in
between, since `t` is the accepted term. -/
theorem runs (T : OneContext.Table D) {is : List Item} (h : OneContext.Built D is) (whole : OneContext.Whole is) {t a u}
    (ok : OneContext.TermOK D (OneContext.scope is) t a u) :
    ∃ v w, (∃ n, ∀ m ≥ n, loadAt (families D.sig) m is t = .ok v) ∧ Star ((OneContext.scope is).at_ t) w ∧ Compute.settled w = true ∧
      (∀ n w', answerAt n is t = .ok w' → w' = w) ∧
      ∀ l b, viewAt (families D.sig) l v = .ok b ↔ payload (families D.sig) l w = .ok b := by
  obtain ⟨v,hv,ev⟩ := loadRuns T h whole ok
  obtain ⟨n,w,e⟩ := Compute.ends (Param.rawSN T.ready (h.stands T).formed ok.typed)
  obtain ⟨p,s⟩ := Compute.correct (e n (Nat.le_refl _))
  refine ⟨v,w,ev,p,s,fun n w' a => ?_,fun l b => shows l hv p s⟩
  obtain ⟨p',s'⟩ := answerSound whole a
  exact Compute.starSettled (meets p' p s) s'

/-- Whatever the bounds are, a result that the machine shows is the one that the
kernel shows. -/
theorem agrees (T : OneContext.Table D) {is : List Item} (h : OneContext.Built D is) (whole : OneContext.Whole is) {t ty u}
    (ok : OneContext.TermOK D (OneContext.scope is) t ty u) {l n m r v w a b} (ev : loadAt (families D.sig) m is t = .ok v)
    (hw : answerAt n is t = .ok w) (ha : viewAt (families D.sig) l v = .ok a) (hb : payload (families D.sig) r w = .ok b) : a = b := by
  obtain ⟨v',w',⟨k,load⟩,_,_,same,sh⟩ := runs T h whole ok
  cases same _ _ hw
  cases Agree.load m k is t _ _ ev (load k (Nat.le_refl _))
  have x := keepsUpto (fun n => viewNext n v) (Nat.le_max_left l r) a ha
  have y := keepsUpto (fun n => viewNext n v) (Nat.le_max_right l r) b ((sh r b).mpr hb)
  exact Except.ok.inj (x.symm.trans y)

/-- The case of `yuta --run`. -/
theorem _root_.Surface.Kernel.runs (d : Kernel) (whole : OneContext.Whole d.module.items) {t ty} (ok : d.accepts t ty = true) :
    ∃ v w, (∃ n, ∀ m ≥ n, loadAt d.families m d.module.items (d.entry t) = .ok v) ∧
      (∀ n w', answerAt n d.module.items (d.entry t) = .ok w' → w' = w) ∧
      ∀ l b, viewAt d.families l v = .ok b ↔ payload d.families l w = .ok b := by
  simp only [Kernel.accepts,Bool.and_eq_true] at ok
  have good := ok.2
  split at good
  · rename_i h _
    rw [d.module.eq] at h
    obtain ⟨_,_,u,h⟩ := h
    obtain ⟨v,w,a,_,_,b,c⟩ := Machine.runs d.log.tabled.table.2 d.module.built whole h
    exact ⟨v,w,a,b,c⟩
  · contradiction

#print axioms runs
#print axioms agrees
#print axioms Surface.Kernel.runs
end Surface.Machine
