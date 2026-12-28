import Yuta.Kernel.OneContext.Module

/-! More names. A term may be moved to a context with more entries: its names
are renamed and pay the same. With `Built.fill` this is linking: put the entries
of one module into the other, then fill the holes. -/
namespace OneContext
open UK2 UK3 Expr Param
open YutaUsage (Mode Fits Calls)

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

theorem Ren.upSub (r : Ren) : UK3.up r.sub = r.up.sub := by funext i; cases i <;> simp [UK3.up,Ren.sub,Ren.up,lift,mapVars]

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
    | succ i => simpa [Scope.bind,Ren.up,UK3.up] using congrArg (lift 1) (congrFun w.sub i)

theorem Wide.put {r} (w : Wide r S S') (m : Mode) (x : Expr) : Wide r.up (S.put m x) (S'.put m x) := by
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
  have upEq : ∀ {r : Ren} {s s' : Sub}, s' ∘ r.to = s → UK3.up s' ∘ r.up.to = UK3.up s := by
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

theorem Wide.capture {r} (w : Wide r S S') {u} (h : Capture S.frame u) : Capture S'.frame (r.pull u) := by
  intro j b f
  cases e : r.back j with
  | some i => rw [r.pullAt e]; exact h i b (w.frame e f)
  | none => rw [r.pullNo e]; exact .inr rfl

theorem Wide.reusable {r} (w : Wide r S S') {u} (h : Reusable S.frame u) : Reusable S'.frame (r.pull u) := by
  intro j b f
  cases e : r.back j with
  | some i => rw [r.pullAt e]; exact h i b (w.frame e f)
  | none => rw [r.pullNo e]; exact fun n => absurd rfl n

/-- Renaming the names keeps what is accepted, and what is paid for each of them. -/
theorem Admit.rename {live t u} (a : Admit D S live t u) : ∀ {r S'}, Wide r S S' → Admit D S' live (run r.sub t) (r.pull u) := by
  induction a using Admit.rec
    (motive_2 := fun S live ms xs u _ => ∀ {r S'}, Wide r S S' → Hands D S' live ms (xs.map (run r.sub)) (r.pull u))
    (motive_3 := fun S live n key cs ps _ => ∀ {r S'}, Wide r S S' →
      Branches D S' live n key (cs.map fun c => (c.1,c.2.1,run r.sub c.2.2)) (through r.pull ps)) with
  | var l => intro r S' w; rw [runVar,Ren.sub,r.pullDelta]; exact .var (w.known l)
  | univ => intro r S' w; rw [runUniv,r.pullZero]; exact .univ
  | pi q _ _ x y =>
    intro r S' w
    rw [runPi,r.pullZero,Ren.upSub]
    exact .pi (by rw [w.at_,w.ctx]; exact q) (x w) (y (by rw [w.at_]; exact w.bind _))
  | @sigma b c T a _ e _ _ q q' _ _ x y =>
    intro r S' w
    have w' : Wide r.up (T.bind ⟨b,T.at_ a⟩) (S'.bind ⟨b,S'.at_ (run r.sub a)⟩) := by rw [w.at_]; exact w.bind _
    rw [runSigma,r.pullZero,Ren.upSub]
    exact .sigma (by rw [w.at_,w.ctx]; exact q) (by rw [w'.at_,w.at_,w.ctx]; exact q') (x w) (y w')
  | lam q _ _ close x y =>
    intro r S' w
    rw [runLam,← r.pullTail,Ren.upSub]
    exact .lam (by rw [w.at_,w.ctx]; exact q) (x w) (y (by rw [w.at_]; exact w.bind _))
      fun l => ⟨(close l).1,fun e => by rw [r.pullTail]; exact w.capture ((close l).2 e)⟩
  | redex q ty arg gives _ _ _ close a x y =>
    intro r S' w
    rw [runApp,runLam,r.pullPlus,r.pullTimes,← r.pullTail,Ren.upSub]
    exact .redex (by rw [w.at_,w.ctx]; exact q) (by rw [w.at_,w.ctx]; exact ty) (by rw [w.at_,w.at_,w.ctx]; exact arg)
      (by rw [w.at_,w.ctx]; exact gives) (a w) (x w) (y (by rw [w.at_]; exact w.put _ _)) close
  | app no f _ _ gives x y =>
    intro r S' w
    rw [runApp,r.pullPlus,r.pullTimes]
    exact .app (by rw [lambdaRen]; exact no) (by rw [w.at_,w.ctx]; exact f) (x w) (y w) (by rw [w.at_,w.ctx]; exact gives)
  | pack v _ _ _ q q' a b c =>
    intro r S' w
    rw [runPack,r.pullPlus,r.pullTimes,r.pullTimes]
    exact .pack (by rw [w.at_]; exact v) (a w) (b w) (c w) (by rw [w.at_,w.ctx]; exact q) (by rw [w.at_,w.ctx]; exact q')
  | split f ty _ _ _ close x y z =>
    intro r S' w
    rw [runSplit,r.pullPlus,← r.pullTail,← r.up.pullTail,Ren.upSub,Ren.upSub]
    exact .split (by rw [w.at_,w.ctx]; exact f) (by rw [w.ctx]; exact ty) (x w) (y (w.bind _)) (z ((w.bind _).bind _)) close
  | fam f _ q x =>
    intro r S' w
    rw [runFam,r.pullZero]
    exact .fam f (x w) (by rw [w.all,w.ctx]; exact q)
  | intro f t _ q x =>
    intro r S' w
    rw [runIntro]
    exact .intro f t (x w) (by rw [w.all,w.ctx]; exact q)
  | elim f lp lb _ _ _ x y z =>
    intro r S' w
    rw [runElim,r.pullPlus,r.pullSpent]
    refine .elim f lp (by simpa using lb) (x w) (y w) ?_
    simp only [List.zip_map_right]; exact z w
  | nil => rename_i r S' w; rw [r.pullZero]; exact .nil
  | cons _ q _ x y =>
    rename_i r S' w
    rw [r.pullPlus,r.pullTimes]
    exact .cons (x w) (by rw [w.at_,w.ctx]; exact q) (y w)
  | empty => exact .empty
  | branch s _ _ x y => rename_i r S' w; exact .branch s (x w) (y w)

/-! ## Modules -/

/-- `S'` has the names of `S`, renamed, and what they stand for is moved by a typed map. -/
def Extends (D : Fams) (r : Ren) (S S' : Scope) := ∃ T, Follows D S T ∧ Wide r T S'

def Item.rename (r : Ren) (i : Item) : Item := ⟨i.mode,run r.sub i.ty,i.body.map (run r.sub)⟩

def Item.moved (r : Ren) (i : Item) : Item :=
  let move := Shared.vars (atDepth r.sub) 0
  ⟨i.mode,move i.ty,i.body.map move⟩

@[csimp] theorem Item.rename_eq : @Item.rename = @Item.moved := by
  unfold Item.moved
  rw [← Shared.vars_eq]
  rfl

theorem Extends.item (ok : Ready D.sig) {r S' i} (x : Extends D r S S') (a : ItemOK D S i) : ItemOK D S' (i.rename r) := by
  obtain ⟨T,f,w⟩ := x
  have a := f.item ok a
  obtain ⟨u,s⟩ := a.shown
  refine ⟨by rw [Item.rename,w.at_,w.ctx]; exact a.type,⟨_,s.rename w⟩,fun t e => ?_⟩
  obtain ⟨t',e',rfl⟩ := Option.map_eq_some_iff.mp (show i.body.map _ = some t from e)
  obtain ⟨j,g,v,s,c⟩ := a.body t' e'
  exact ⟨by rw [Item.rename,w.at_,w.at_,w.ctx]; exact j,by rw [w.at_,w.ctx]; exact g,_,s.rename w,fun l => w.reusable (c l)⟩

theorem Extends.add (ok : Ready D.sig) {r S' i} (x : Extends D r S S') (a : ItemOK D S i) : Extends D r.up (S.add i) (S'.add (i.rename r)) := by
  obtain ⟨T,f,w⟩ := x
  refine ⟨T.add i,f.add ok a,?_⟩
  unfold Scope.add Item.rename
  cases i.body with
  | none => simp only [Option.map_none,w.at_]; exact w.bind _
  | some t => simp only [Option.map_some,w.at_]; exact w.put _ _

theorem Extends.term (ok : Ready D.sig) {r S' t a u} (x : Extends D r S S') (j : TermOK D S t a u)
    (free : ∀ i m, r.back i = none → S'.names[i]? = some m → Fits m 0) : TermOK D S' (run r.sub t) (run r.sub a) (r.pull u) := by
  obtain ⟨T,f,w⟩ := x
  have j := f.term ok j
  refine ⟨by rw [w.at_,w.at_,w.ctx]; exact j.typed,j.admit.rename w,fun i b e => ?_⟩
  cases h : r.back i with
  | some k => rw [r.pullAt h]; exact j.budget k b (w.frame h e)
  | none =>
    rw [r.pullNo h]
    simp only [Scope.frame,List.getElem?_map,Option.map_eq_some_iff] at e
    obtain ⟨m,e,rfl⟩ := e
    exact free i m h e

/-- One new entry in front. -/
theorem Extends.fresh (T : Table D) (h : Built D is) {i : Item} (a : ItemOK D (scope is) i) : Extends D .fresh (scope is) (scope (i::is)) := by
  have n := (h.stands T).formed
  change Extends D .fresh (scope is) ((scope is).add i)
  unfold Scope.add
  cases i.body with
  | some t =>
    refine ⟨scope is,?_,fun _ => rfl,rfl,rfl⟩
    have := Follows.mk (S := scope is) (r := fun i => .var i) (h := (scope is).ctx) (Renamed.moved
      ⟨fun i b e => by rw [runIdentity]; exact .var e,n,fun i => ⟨i,rfl⟩,fun i m => ⟨i,rfl,m⟩⟩)
    have e : (scope is).map (fun i => .var i) (scope is).ctx = scope is := by
      simp only [Scope.map]
      congr 1
      funext i; exact runIdentity _
    rwa [e] at this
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
#print axioms Extends.term
#print axioms Built.insert
#print axioms Built.beside
end OneContext
