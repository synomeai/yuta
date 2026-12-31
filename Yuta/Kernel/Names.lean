import Yuta.Kernel.Module

/-! More names. A term may be moved to a context with more entries: its names
are renamed and pay the same. With `Built.fill` this is linking: put the entries
of one module into the other, then fill the holes. -/
namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Grant Fits Calls)

/-- A renaming of names with its inverse. -/
structure Ren where
  to : Nat → Nat
  back : Nat → Option Nat
  hit : ∀ i, back (to i) = some i
  only : ∀ i j, back j = some i → to i = j

def Ren.sub (r : Ren) : Sub := fun i => .var (r.to i)
def Ren.pull (r : Ren) (u : Uses) : Uses := fun j => match r.back j with
  | some i => u i
  | none => 0

def Ren.up (r : Ren) : Ren where
  to := fun | 0 => 0 | i+1 => r.to i+1
  back := fun | 0 => some 0 | j+1 => (r.back j).map (·+1)
  hit := by intro i; cases i <;> simp [r.hit]
  only := by
    intro i j e
    cases j with
    | zero => cases e; rfl
    | succ j =>
      rw [Option.map_eq_some_iff] at e
      obtain ⟨k,e,rfl⟩ := e
      simp [r.only k j e]

/-- One new name in front of the others. -/
def Ren.fresh : Ren where
  to := (·+1)
  back := fun | 0 => none | j+1 => some j
  hit := by intro i; rfl
  only := by intro i j e; cases j <;> simp_all

theorem Ren.upSub (r : Ren) : Yuta.Metatheory.up r.sub = r.up.sub := by funext i; cases i <;> simp [Yuta.Metatheory.up,Ren.sub,Ren.up,lift,mapVars]

section
variable (r : Ren)
theorem Ren.pullAt {j i} (e : r.back j = some i) (u : Uses) : r.pull u j = u i := by unfold Ren.pull; rw [e]
theorem Ren.pullNo {j} (e : r.back j = none) (u : Uses) : r.pull u j = 0 := by unfold Ren.pull; rw [e]
theorem Ren.pullZero : r.pull zero = zero := by
  funext j; cases e : r.back j with
  | some i => exact r.pullAt e _
  | none => exact r.pullNo e _
theorem Ren.pullPlus (u v : Uses) : r.pull (plus u v) = plus (r.pull u) (r.pull v) := by
  funext j
  change _ = r.pull u j + r.pull v j
  cases e : r.back j with
  | some i => rw [r.pullAt e,r.pullAt e,r.pullAt e]; rfl
  | none => rw [r.pullNo e,r.pullNo e,r.pullNo e,YutaUsage.Rig.za]
theorem Ren.pullTimes (a) (u : Uses) : r.pull (times a u) = times a (r.pull u) := by
  funext j
  change _ = a * r.pull u j
  cases e : r.back j with
  | some i => rw [r.pullAt e,r.pullAt e]; rfl
  | none => rw [r.pullNo e,r.pullNo e,YutaUsage.Rig.mc,YutaUsage.Rig.zm]
theorem Ren.pullDelta (i : Nat) : r.pull (delta i) = delta (r.to i) := by
  funext j; unfold Ren.pull delta
  split
  · rename_i k e
    have := r.only k j e
    by_cases h : i = k
    · subst h; simp [this]
    · have : r.to i ≠ j := by
        intro z; subst z; rw [r.hit] at e; exact h (Option.some.inj e)
      simp [h,this]
  · rename_i e
    have : r.to i ≠ j := by intro z; subst z; rw [r.hit] at e; cases e
    simp [this]
theorem Ren.pullTail (u : Uses) : tail (r.up.pull u) = r.pull (tail u) := by
  funext j; simp only [tail,Ren.pull,Ren.up]; cases r.back j <;> rfl
theorem Ren.pullTop (u : Uses) : r.up.pull u 0 = u 0 := rfl

theorem Ren.pullSpent (ps : Bills) : r.pull (spent ps) = spent (through r.pull ps) := by
  funext j
  cases e : r.back j with
  | some i =>
    have : ∀ c, cost (ps.map fun p => (p.1,⟨.univ 0,p.2⟩)) i c = cost ((through r.pull ps).map fun p => (p.1,⟨.univ 0,p.2⟩)) j c := by
      intro c; simp only [cost,through,List.all_map,Function.comp_def,r.pullAt e]
    rw [r.pullAt e]; unfold spent charge; simp only [this]
  | none =>
    have : ∀ c, cost ((through r.pull ps).map fun p => (p.1,⟨.univ 0,p.2⟩)) j c = 0 := by
      intro c
      unfold cost
      rw [ite_eq_left]
      simp only [through,List.all_map,List.all_eq_true,Function.comp]
      intro p _
      rw [r.pullNo e]; rfl
    rw [r.pullNo e]; unfold spent charge; simp only [this]
    apply YutaUsage.Grade.ext; intro c; match c with | 0 | 1 => rfl
end

/-! ## Terms -/

variable {D : Fams} {S S' : Scope}

/-- `S'` has the names of `S`, renamed, for the same things. -/
structure Wide (r : Ren) (S S' : Scope) : Prop where
  names : ∀ i, S'.names[r.to i]? = S.names[i]?
  ctx : S'.ctx = S.ctx
  sub : S'.sub ∘ r.to = S.sub

theorem Wide.bind {r} (w : Wide r S S') (b : Binder) : Wide r.up (S.bind b) (S'.bind b) := by
  refine ⟨fun i => ?_,by simp only [Scope.bind,w.ctx],?_⟩
  · cases i with
    | zero => rfl
    | succ i => simpa [Scope.bind,Ren.up] using w.names i
  · funext i
    cases i with
    | zero => rfl
    | succ i => simpa [Scope.bind,Ren.up,Yuta.Metatheory.up] using congrArg (lift 1) (congrFun w.sub i)

theorem Wide.put {r} (w : Wide r S S') (m : Grant) (x : Expr) : Wide r.up (S.put m x) (S'.put m x) := by
  refine ⟨fun i => ?_,w.ctx,?_⟩
  · cases i with
    | zero => rfl
    | succ i => simpa [Scope.put,Ren.up] using w.names i
  · funext i
    cases i with
    | zero => rfl
    | succ i => exact congrFun w.sub i

theorem lambdaRen (r : Ren) (f : Expr) : IsLambda (run r.sub f) = IsLambda f := by
  cases f <;> simp [IsLambda,runVar,Ren.sub,runGlobal,runUniv,runPi,runLam,runSigma,runApp,runPack,runSplit,runFam,runIntro,runElim]

theorem placeRen (s : Sub) (t : Expr) : ∀ (r : Ren) (s' : Sub), s' ∘ r.to = s → place s' (run r.sub t) = place s t := by
  have upEq : ∀ {r : Ren} {s s' : Sub}, s' ∘ r.to = s → Yuta.Metatheory.up s' ∘ r.up.to = Yuta.Metatheory.up s := by
    intro r s s' e; funext i; cases i with
    | zero => rfl
    | succ i => exact congrArg (lift 1) (congrFun e i)
  induction s, t using place.induct (motive_2 := fun s xs => ∀ (r : Ren) (s' : Sub), s' ∘ r.to = s → placeAll s' (xs.map (run r.sub)) = placeAll s xs) with
  | case1 s i => intro r s' e; rw [runVar,Ren.sub,place,place]; exact congrFun e i
  | case7 s k b a e x ih1 ih2 =>
    intro r s' h
    rw [runApp,runLam,place,place,ih1 r s' h,Ren.upSub]
    exact ih2 r.up _ (by funext i; cases i with | zero => rfl | succ i => exact congrFun h i)
  | case8 s f x no ih1 ih2 =>
    intro r s' h
    have l : IsLambda f = false := by cases f <;> first | rfl | exact (no _ _ _ _ rfl).elim
    rw [runApp,place.eq_8 _ _ _ no,place.eq_8 _ _ _ (by
      intro k b a e z; have := lambdaRen r f; rw [z,l] at this; cases this),ih1 r s' h,ih2 r s' h]
  | case14 s => rename_i r s' h; rfl
  | case15 s x xs a b => rename_i r s' h; rw [List.map_cons,placeAll,placeAll,a r s' h,b r s' h]
  | _ => intro r s' h; simp_all [place,runGlobal,runUniv,runPi,runLam,runSigma,runPack,runSplit,runFam,runIntro,runElim,Ren.upSub]

theorem Wide.at_ {r} (w : Wide r S S') (t : Expr) : S'.at_ (run r.sub t) = S.at_ t := placeRen _ t r _ w.sub
theorem Wide.all {r} (w : Wide r S S') (xs : List Expr) : (xs.map (run r.sub)).map S'.at_ = xs.map S.at_ := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => w.at_ x

theorem Wide.known {r} (w : Wide r S S') {i} (l : i < S.names.length) : r.to i < S'.names.length := by
  have := w.names i
  rw [List.getElem?_eq_getElem l] at this
  exact (List.getElem?_eq_some_iff.mp this).choose

theorem Wide.frame {r} (w : Wide r S S') {j i b} (e : r.back j = some i) (h : S'.frame[j]? = some b) : S.frame[i]? = some b := by
  have := w.names i
  rw [r.only i j e] at this
  simpa [Scope.frame,this] using h

theorem Wide.reusable {r} (w : Wide r S S') {u} (h : Reusable S.frame u) : Reusable S'.frame (r.pull u) := by
  intro j b f
  cases e : r.back j with
  | some i => rw [r.pullAt e]; exact h i b (w.frame e f)
  | none => rw [r.pullNo e]; exact YutaUsage.Rig.az _

/-- Restrict visible names, keeping the interpretation of names unchanged. -/
def Scope.limit (S : Scope) (n : Nat) : Scope := { S with names := S.names.take n }

theorem Scope.limitFrame {n : Nat} {i : Nat} {b} (h : (S.limit n).frame[i]? = some b) : S.frame[i]? = some b := by
  simp only [Scope.frame,Scope.limit,List.map_take,List.getElem?_take] at h
  split at h
  · exact h
  · contradiction

private theorem limitAt (S : Scope) (n : Nat) : (S.limit n).at_ = S.at_ := rfl
private theorem limitCtx (S : Scope) (n : Nat) : (S.limit n).ctx = S.ctx := rfl
private theorem limitBind (S : Scope) (n : Nat) (b : Binder) :
    (S.limit n).bind b = (S.bind b).limit (n+1) := rfl

def Ren.inRange (r : Ren) (S : Scope) (n i : Nat) := i < S.names.length → r.to i < n

private theorem visibleUp (r : Ren) (S : Scope) (n : Nat) (m : Grant) :
    Ren.inRange r.up { S with names := m::S.names } (n+1) 0 ∧
    ∀ i, Ren.inRange r S n i → Ren.inRange r.up { S with names := m::S.names } (n+1) (i+1) :=
  ⟨fun _ => Nat.zero_lt_succ _,fun _ h l => Nat.succ_lt_succ (h (Nat.lt_of_succ_lt_succ l))⟩

/-- Only a variable rule needs evidence that its renamed position survives. -/
theorem Admit.renameLimit {live t u} (a : Admit D S live t u) :
    ∀ {r S'}, Wide r S S' → ∀ n, On (Ren.inRange r S n) (footprint t) →
      Admit D (S'.limit n) live (run r.sub t) (r.pull u) := by
  induction a using Admit.induct
    (motive_2 := fun S live ms xs u _ => ∀ {r S'}, Wide r S S' →
      ∀ n, On (Ren.inRange r S n) (footprint.all xs) → Hands D (S'.limit n) live ms (xs.map (run r.sub)) (r.pull u))
    (motive_3 := fun S live n key cs ps _ => ∀ {r S'}, Wide r S S' →
      ∀ k, (∀ z ∈ cs, On (Ren.inRange r S k) (footprint z.2.2)) →
      Branches D (S'.limit k) live n key (cs.map fun c => (c.1,c.2.1,run r.sub c.2.2)) (through r.pull ps)) <;>
    (first | intro r S' w n h | rename_i r S' w n h) <;>
    try simp only [footprint,footprint.all,On.union,On.var] at h
  case var l =>
    rw [runVar,Ren.sub,r.pullDelta]
    apply Yuta.Typing.Derivation.useVar
    simp only [Accounting.localAt,Scope.limit,List.length_take]
    exact Nat.lt_min.mpr ⟨h l,w.known l⟩
  case univ => rw [runUniv,r.pullZero]; exact .useUniv
  case pi q _ _ x y =>
    rw [runPi,r.pullZero,Ren.upSub]
    exact .usePi (by dsimp only [Accounting.act, Accounting.bind]; rw [limitAt,w.at_,limitCtx,w.ctx]; exact q) (x w n h.1)
      (by dsimp only [Accounting.act, Accounting.bind]; rw [limitAt,w.at_]; exact y (w.bind _) _ (h.2.shift (visibleUp _ _ _ _)))
  case sigma q q' _ _ x y =>
    rw [runSigma,r.pullZero,Ren.upSub]
    exact .useSigma (by dsimp only [Accounting.act, Accounting.bind]; rw [limitAt,w.at_,limitCtx,w.ctx]; exact q)
      (by dsimp only [Accounting.act, Accounting.bind]; rw [limitBind,limitAt,limitAt,w.at_,(w.bind _).at_,limitCtx,w.ctx]; exact q') (x w n h.1)
      (by dsimp only [Accounting.act, Accounting.bind]; rw [limitAt,w.at_]; exact y (w.bind _) _ (h.2.shift (visibleUp _ _ _ _)))
  case lam q _ _ close x y =>
    rw [runLam,← r.pullTail,Ren.upSub]
    exact .useLam (by dsimp only [Accounting.act, Accounting.bind]; rw [limitAt,w.at_,limitCtx,w.ctx]; exact q) (x w n h.1)
      (by dsimp only [Accounting.act, Accounting.bind]; rw [limitAt,w.at_]; exact y (w.bind _) _ (h.2.shift (visibleUp _ _ _ _)))
      fun l => ⟨(close l).1,fun e i b f => by rw [r.pullTail]; exact w.reusable ((close l).2 e) i b (Scope.limitFrame f)⟩
  case redex q ty arg gives _ _ _ close a x y =>
    rw [runApp,runLam,r.pullPlus,r.pullTimes,← r.pullTail,Ren.upSub]
    exact .redex (by rw [limitAt,w.at_,limitCtx,w.ctx]; exact q) (by rw [limitAt,w.at_,limitCtx,w.ctx]; exact ty)
      (by rw [limitAt,w.at_,w.at_,limitCtx,w.ctx]; exact arg)
      (by rw [limitAt,w.at_,limitCtx,w.ctx]; exact gives) (a w n h.1.1) (x w n h.2)
      (by rw [limitAt,w.at_]; exact y (w.put _ _) _ (h.1.2.shift (visibleUp _ _ _ _))) close
  case app no f _ _ gives x y =>
    rw [runApp,r.pullPlus,r.pullTimes]
    exact .useApp (by dsimp only [Accounting.regular, Accounting.act]; rw [lambdaRen]; exact no) (by dsimp only [Accounting.regular, Accounting.act]; rw [limitAt,w.at_,limitCtx,w.ctx]; exact f) (x w n h.1) (y w n h.2)
      (by dsimp only [Accounting.gives]; rw [limitAt,w.at_,limitCtx,w.ctx]; exact gives)
  case pack v _ _ _ q q' a b c =>
    rw [runPack,r.pullPlus,r.pullTimes,r.pullTimes]
    exact .usePack (by dsimp only [Accounting.pair]; rw [limitAt,w.at_]; exact v) (a w n h.1.1) (b w n h.1.2) (c w n h.2)
      (by dsimp only [Accounting.gives]; rw [limitAt,w.at_,limitCtx,w.ctx]; exact q) (by dsimp only [Accounting.gives]; rw [limitAt,w.at_,limitCtx,w.ctx]; exact q')
  case split f ty _ _ _ close x y z =>
    rw [runSplit,r.pullPlus,← r.pullTail,← r.up.pullTail,Ren.upSub,Ren.upSub]
    rw [show 2 = 1+1 from rfl,Nat.shiftRight_add] at h
    exact .split (by rw [limitAt,w.at_,limitCtx,w.ctx]; exact f) (by rw [limitCtx,w.ctx]; exact ty) (x w n h.1.1)
      (y (w.bind _) _ (h.1.2.shift (visibleUp _ _ _ _)))
      (z ((w.bind _).bind _) _ ((h.2.shift (visibleUp _ _ _ _)).shift (visibleUp _ _ _ _))) close
  case fam f _ q x =>
    rw [runFam,r.pullZero]
    exact .useFam f (x w n h) (by dsimp only [Accounting.filled]; rw [limitAt,w.all,limitCtx,w.ctx]; exact q)
  case intro f t _ q x =>
    rw [runIntro]
    exact .useIntro f t (x w n h) (by dsimp only [Accounting.filled]; rw [limitAt,w.all,limitCtx,w.ctx]; exact q)
  case elim f lp lb _ _ _ x y z =>
    rw [runElim,r.pullPlus,r.pullSpent]
    refine .useElim f lp (by simpa using lb) (x w n h.1.1) (y w n h.2) ?_
    simp only [List.zip_map_right]; exact z w n fun _ mem => h.1.2.mem (List.of_mem_zip (List.of_mem_zip mem).2).2
  case nil => rw [r.pullZero]; exact .useNil
  case cons _ q _ x y =>
    rw [r.pullPlus,r.pullTimes]
    exact .useCons (x w n h.1) (by dsimp only [Accounting.gives]; rw [limitAt,w.at_,limitCtx,w.ctx]; exact q) (y w n h.2)
  case empty => exact .useEmpty
  case branch s _ _ x y => exact .useBranch s (x w n (h _ (List.mem_cons_self ..))) (y w n fun z m => h z (List.mem_cons_of_mem _ m))

/-- Renaming the names keeps what is accepted, and what is paid for each of them. -/
theorem Admit.rename {live t u} (a : Admit D S live t u) : ∀ {r S'}, Wide r S S' → Admit D S' live (run r.sub t) (r.pull u) := by
  intro r S' w
  have k := a.renameLimit w S'.names.length (fun _ _ l => w.known l)
  simpa [Scope.limit] using k

/-! ## Modules -/

/-- `S'` has the names of `S`, renamed, and what they stand for is moved by a typed map. -/
def Extends (D : Fams) (r : Ren) (S S' : Scope) := ∃ T, Follows D S T ∧ Wide r T S'

def Item.rename (r : Ren) (i : Item) : Item := ⟨i.mode,run r.sub i.ty,i.body.map (run r.sub)⟩

def Ren.same : Ren := ⟨id,some,fun _ => rfl,fun _ _ e => (Option.some.inj e).symm⟩

/-- Names from a cached judgment through two successive scope changes. -/
def Ren.then (r q : Ren) : Ren where
  to := q.to ∘ r.to
  back i := (q.back i).bind r.back
  hit i := by simp [q.hit,r.hit]
  only i j h := by
    obtain ⟨k,e,f⟩ := Option.bind_eq_some_iff.mp h
    rw [Function.comp_apply,r.only i k f,q.only k j e]

private theorem sameRen {r q : Ren} (f : r.to = q.to) (g : r.back = q.back) : r = q := by
  cases r; cases q; cases f; cases g; rfl

theorem Ren.up_same : Ren.same.up = Ren.same := by
  apply sameRen <;> funext i <;> cases i <;> rfl

theorem Ren.up_then (r q : Ren) : (r.then q).up = r.up.then q.up := by
  apply sameRen <;> funext i <;> cases i with
  | zero => rfl
  | succ i => first | rfl | simp only [Ren.then,Ren.up]; cases q.back i <;> rfl

theorem Follows.refl (n : Formed D.sig S.ctx) : Follows D S S := by
  have h := Follows.mk (S := S) (r := Expr.var) (h := S.ctx) (Renamed.moved
    ⟨fun i b e => by rw [idRun,id_eq]; exact .var e,n,fun i => ⟨i,rfl⟩,fun i m => ⟨i,rfl,m⟩⟩)
  have e : S.map Expr.var S.ctx = S := by
    simp only [Scope.map]
    congr 1
    funext i; exact congrFun idRun _
  rwa [e] at h

theorem Extends.refl (n : Formed D.sig S.ctx) : Extends D .same S S :=
  ⟨S,.refl n,fun _ => rfl,rfl,rfl⟩

/-- One typed substitution acts on every successful judgment in the source
scope. It may change the expanded type. Only the renaming acts on usage. -/
theorem Extends.substitution {r} (x : Extends D r S S') :
    ∃ σ : Sub, Maps D.sig σ S.ctx S'.ctx ∧ (∀ a, S'.at_ (run r.sub a) = run σ (S.at_ a)) ∧
      ∀ (_ : Ready D.sig) {t A live u}, Types D.sig S.ctx (S.at_ t) A → Admit D S live t u →
        Types D.sig S'.ctx (S'.at_ (run r.sub t)) (run σ A) ∧
        Admit D S' live (run r.sub t) (r.pull u) ∧
        ∀ m, Gives D.sig S.ctx m (S.at_ t) → Gives D.sig S'.ctx m (S'.at_ (run r.sub t)) := by
  obtain ⟨_,⟨move⟩,w⟩ := x
  rename_i σ g
  refine ⟨σ,by rw [w.ctx]; exact move.typed,fun a => (w.at_ a).trans (atMap ..),fun ok => fun j a => ?_⟩
  obtain ⟨body,copy⟩ := Judgment.move ok ⟨j,a⟩ move
  refine ⟨?_,body.2.rename w,fun m h => ?_⟩
  · rw [w.at_,w.ctx]; exact body.1
  · rw [w.at_,w.ctx]; exact fun on => copy (h on)

theorem Extends.reuse (ok : Ready D.sig) {r} (x : Extends D r S S') :
    ∃ σ : Sub, (∀ a, S'.at_ (run r.sub a) = run σ (S.at_ a)) ∧
      ∀ {t A live u}, Types D.sig S.ctx (S.at_ t) A → Admit D S live t u →
        Types D.sig S'.ctx (S'.at_ (run r.sub t)) (run σ A) ∧
        Admit D S' live (run r.sub t) (r.pull u) ∧
        ∀ m, Gives D.sig S.ctx m (S.at_ t) → Gives D.sig S'.ctx m (S'.at_ (run r.sub t)) := by
  obtain ⟨σ,_,place,send⟩ := x.substitution
  exact ⟨σ,place,send ok⟩

theorem Extends.item (ok : Ready D.sig) {r S' i} (x : Extends D r S S') (a : ItemOK D S i) : ItemOK D S' (i.rename r) := by
  obtain ⟨σ,place,send⟩ := x.reuse ok
  obtain ⟨l,ty⟩ := a.type
  obtain ⟨u,s⟩ := a.shown
  obtain ⟨ty',s',_⟩ := send ty s
  rw [runUniv] at ty'
  refine ⟨⟨l,ty'⟩,⟨_,s'⟩,fun t e => ?_⟩
  obtain ⟨t',e',rfl⟩ := Option.map_eq_some_iff.mp (show i.body.map _ = some t from e)
  obtain ⟨j,g,v,b,c⟩ := a.body t' e'
  obtain ⟨j',b',give⟩ := send j b
  rw [← place] at j'
  obtain ⟨_,⟨_⟩,w⟩ := x
  exact ⟨j',give _ g,_,b',fun l => w.reusable (c l)⟩

theorem Extends.add (ok : Ready D.sig) {r S' i} (x : Extends D r S S') (a : ItemOK D S i) : Extends D r.up (S.add i) (S'.add (i.rename r)) := by
  obtain ⟨T,f,w⟩ := x
  refine ⟨T.add i,f.add ok a,?_⟩
  unfold Scope.add Item.rename
  cases i.body with
  | none => simp only [Option.map_none,w.at_]; exact w.bind _
  | some t => simp only [Option.map_some,w.at_]; exact w.put _ _

/-- Exactly the new names must permit zero uses. The old names retain
their modes and charges even if the substitution fills a hole. -/
theorem Extends.term_iff (ok : Ready D.sig) {r S' t a u} (x : Extends D r S S') (j : TermOK D S t a u) :
    TermOK D S' (run r.sub t) (run r.sub a) (r.pull u) ↔
    ∀ i m, r.back i = none → S'.names[i]? = some m → Fits m 0 := by
  constructor
  · intro h i m fresh e
    have b := h.budget i ⟨m,.univ 0⟩ (by simp [Scope.frame,e])
    rw [r.pullNo fresh] at b
    exact b
  intro free
  obtain ⟨σ,place,send⟩ := x.reuse ok
  obtain ⟨typed,paid,_⟩ := send j.typed j.admit
  rw [← place] at typed
  obtain ⟨_,⟨_⟩,w⟩ := x
  refine ⟨typed,paid,fun i b e => ?_⟩
  cases h : r.back i with
  | some k => rw [r.pullAt h]; exact j.budget k b (w.frame h e)
  | none =>
    rw [r.pullNo h]
    simp only [Scope.frame,List.getElem?_map,Option.map_eq_some_iff] at e
    obtain ⟨m,e,rfl⟩ := e
    exact free i m h e

theorem Extends.term (ok : Ready D.sig) {r S' t a u} (x : Extends D r S S') (j : TermOK D S t a u)
    (free : ∀ i m, r.back i = none → S'.names[i]? = some m → Fits m 0) : TermOK D S' (run r.sub t) (run r.sub a) (r.pull u) :=
  (x.term_iff ok j).mpr free

/-- One new entry in front. -/
theorem Extends.fresh (T : Table D) (h : Built D is) {i : Item} (a : ItemOK D (scope is) i) : Extends D .fresh (scope is) (scope (i::is)) := by
  have n := (h.stands T).formed
  change Extends D .fresh (scope is) ((scope is).add i)
  unfold Scope.add
  cases i.body with
  | some t =>
    exact ⟨scope is,.refl n,fun _ => rfl,rfl,rfl⟩
  | none =>
    refine ⟨_,.mk (shifted n ⟨i.mode,_⟩ a.type).moved,fun _ => rfl,rfl,?_⟩
    funext j; exact (congrFun (runShift 1) _).symm

/-- The names of a module put over `n` entries that it does not know. -/
def Ren.over (n : Nat) : Ren where
  to := (·+n)
  back := fun j => if n ≤ j then some (j-n) else none
  hit := by intro i; rw [ite_eq_left (by omega)]; congr 1; omega
  only := by
    intro i j e
    split at e
    · have := Option.some.inj e; omega
    · cases e

theorem Extends.empty (T : Table D) (h : Built D is) : Extends D (.over is.length) (scope []) (scope is) := by
  have n := (h.stands T).formed
  have len : (scope is).names.length = is.length := by
    clear h n
    induction is with
    | nil => rfl
    | cons i is ih => unfold scope Scope.add; cases i.body <;> simp [Scope.bind,Scope.put,ih]
  refine ⟨_,.mk (r := fun i => (scope is).sub (i+is.length)) (h := (scope is).ctx)
    ⟨fun i b e => (by cases e),n,fun i m => (by simp [marks,scope] at m),fun i l => absurd l (Nat.not_lt_zero i)⟩,fun i => ?_,rfl,?_⟩
  · simp only [Ren.over,Scope.map,scope,List.getElem?_nil]
    exact List.getElem?_eq_none (by omega)
  · funext i; simp only [Function.comp,Scope.map,scope,runVar,Ren.over]

def along (r : Ren) : List Item → Ren
  | [] => r
  | _::late => (along r late).up

/-- The entries `late` of a module, with the names below them renamed. -/
def renamed (r : Ren) : List Item → List Item
  | [] => []
  | i::late => i.rename (along r late)::renamed r late

/-- Entries accepted over one module are accepted over any extension of it. -/
theorem Built.over (T : Table D) {base base' : List Item} {r : Ren} (h' : Built D base') (x : Extends D r (scope base) (scope base')) :
    ∀ {late : List Item}, Built D (late ++ base) →
      Built D (renamed r late ++ base') ∧ Extends D (along r late) (scope (late ++ base)) (scope (renamed r late ++ base'))
  | [],_ => ⟨h',x⟩
  | _::_,.cons h i =>
    let ⟨a,y⟩ := Built.over T h' x h
    ⟨.cons a (y.item T.ready i),y.add T.ready i⟩

/-- An entry may be put anywhere: the later ones need no new check. -/
theorem Built.insert (T : Table D) {late : List Item} {i : Item} (h : Built D is) (a : ItemOK D (scope is) i) (l : Built D (late ++ is)) :
    Built D (renamed .fresh late ++ i::is) := (Built.over T (.cons h a) (.fresh T h a) l).1

/-- Two modules over one table can stand side by side. -/
theorem Built.beside (T : Table D) {first second : List Item} (a : Built D first) (b : Built D second) :
    Built D (renamed (.over first.length) second ++ first) ∧
    Extends D (along (.over first.length) second) (scope second) (scope (renamed (.over first.length) second ++ first)) := by
  have := Built.over T a (.empty T a) (late := second) (by rwa [List.append_nil])
  rwa [List.append_nil] at this

#print axioms Admit.rename
#print axioms Extends.reuse
#print axioms Extends.term_iff
#print axioms Extends.term
#print axioms Built.insert
#print axioms Built.beside
end Yuta.Admission
