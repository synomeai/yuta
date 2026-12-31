import Yuta.Kernel.Terms
import Yuta.Kernel.PlacementPreservation
import Yuta.Kernel.CanonicalValues

/-! A module is a context. Its holes, laws, hidden types and definitions are
entries, and a hole is filled by giving its entry a body. -/
namespace Yuta.Admission
open Yuta.Term Yuta.Metatheory Expr Yuta.Typing
open YutaUsage (Mode Fits Calls)
open Yuta.Metatheory.Usage (Upper replaceTop)
open Yuta.Typing (Spends)

variable {D : Fams} {S : Scope} {is : List Item}

theorem Built.stands (T : Table D) (h : Built D is) : Stands D (scope is) := by
  induction h with
  | nil => exact ⟨.nil,fun i l => absurd l (Nat.not_lt_zero i)⟩
  | @cons is i _ ok ih =>
    unfold scope Scope.add
    cases b : i.body with
    | none => exact ih.bind T.ready _ ok.type
    | some t =>
      obtain ⟨j,_,_,a,_⟩ := ok.body t b
      exact ih.put ⟨_,j⟩ (a.shown T.ready ih ⟨_,j⟩)

structure Bounds (D : Fams) (S : Scope) (F : Uses → Uses) : Prop extends Pays D S F where
  reusable : ∀ u, Reusable S.frame u → Reusable (Yuta.Typing.frame D.sig S.ctx) (F u)
  budget : ∀ u, Budget S.frame u → Budget (Yuta.Typing.frame D.sig S.ctx) (F u)

theorem withinReusable {r u v} (h : Reusable r v) (k : Within u v) : Reusable r u := by
  intro i b e n
  have m : (v i).get 0 ≠ 0 := fun z => n (((k i 0).2 (by rw [z]; decide)).trans z)
  exact ⟨(h i b e m).1,Usage.fits k i (h i b e m).2⟩

theorem Built.bounds (T : Table D) (h : Built D is) : ∃ F, Bounds D (scope is) F := by
  induction h with
  | nil =>
    have e : ∀ {i : Nat} {b : Binder}, (Yuta.Typing.frame D.sig [])[i]? = some b → False := by
      intro i b h; simp [Yuta.Typing.frame,Yuta.Typing.resources,flat,T.closed] at h
    exact ⟨id,⟨idLinear,fun _ _ _ _ h => (e h).elim,fun i m h => by simp [scope] at h⟩,fun _ _ _ _ h => (e h).elim,fun _ _ _ _ h => (e h).elim⟩
  | @cons is i h ok ih =>
    obtain ⟨F,p⟩ := ih
    unfold scope Scope.add
    cases b : i.body with
    | none =>
      refine ⟨extend F,p.toPays.bind T.ready _,fun u h j a e => ?_,fun u h j a e => ?_⟩
      · cases j with
        | zero => cases e; exact h 0 ⟨i.mode,.univ 0⟩ rfl
        | succ j => exact p.reusable (tail u) (fun j a e => h (j+1) a e) j a e
      · cases j with
        | zero => cases e; exact h 0 ⟨i.mode,.univ 0⟩ rfl
        | succ j => exact p.budget (tail u) (fun j a e => h (j+1) a e) j a e
    | some t =>
      obtain ⟨j,_,v,a,cap⟩ := ok.body t b
      obtain ⟨w,free,image⟩ : ∃ w, Reusable (Yuta.Typing.frame D.sig (scope is).ctx) w ∧
          (i.mode.consumes = true → Spends (flat D.sig) (scope is).ctx ((scope is).at_ t) w) := by
        by_cases m : i.mode.consumes = true
        · have r := cap m
          have r' := p.reusable _ r
          obtain ⟨w,s,k⟩ := a.pays T.ready m ⟨_,j⟩ p.toPays (captureUpper r.capture) (captureUpper r'.capture)
          exact ⟨w,withinReusable r' k,fun _ => s⟩
        · exact ⟨zero,reusableZero,fun h => absurd h m⟩
      refine ⟨replaceTop w ∘ extend F,p.toPays.put T.ready (b := ⟨i.mode,_⟩) j image (captureUpper (free.scale _).capture),fun u h => ?_,fun u h j a e => ?_⟩
      · exact (free.scale _).add (p.reusable _ fun j a e => h (j+1) a e)
      · exact fitsAdd (p.budget (tail u) (fun j a e => h (j+1) a e) j a e) (free.scale _ j a e)

/-- With every body in its place an accepted term has its type, its evidence
and an account within the budget, and so has everything that it reduces to. -/
theorem Built.safeAt (T : Table D) (h : Built D is) {t a u t'}
    (ty : Types D.sig (scope is).ctx ((scope is).at_ t) a)
    (ad : Admit D (scope is) true t u) (cap : Budget (scope is).frame u)
    (p : Star ((scope is).at_ t) t') :
    Types D.sig (scope is).ctx t' a ∧ Shown D (scope is).ctx t' ∧
    ∃ w, Spends (flat D.sig) (scope is).ctx t' w ∧ Budget (Yuta.Typing.frame D.sig (scope is).ctx) w := by
  obtain ⟨F,f⟩ := h.bounds T
  have st := h.stands T
  have paid := f.budget _ cap
  obtain ⟨evidence,w,s,k⟩ := Judgment.place T.ready ⟨ty,ad⟩ st f.toPays cap.upper paid.upper
  obtain ⟨z,s,q⟩ := multiUse T.ready.tidy ty p s (paid.upper.lower k)
  exact ⟨multiType T.ready.tidy ty p,multiShown T.ready T.plain st.formed evidence ⟨_,ty⟩ p,
    z,s,paid.within (Usage.trans q k)⟩

theorem Built.safe (T : Table D) (h : Built D is) {t a u t'} (ok : TermOK D (scope is) t a u) (p : Star ((scope is).at_ t) t') :
    Types D.sig (scope is).ctx t' ((scope is).at_ a) ∧ Shown D (scope is).ctx t' ∧
    ∃ w, Spends (flat D.sig) (scope is).ctx t' w ∧ Budget (Yuta.Typing.frame D.sig (scope is).ctx) w :=
  h.safeAt T ok.typed ok.admit ok.budget p

/-! ## Filling a hole -/

theorem ItemOK.move (ok : Ready D.sig) {i : Item} (a : ItemOK D S i) {r h} (m : Moved D r S.ctx h) : ItemOK D (S.map r h) i := by
  obtain ⟨u,s⟩ := a.shown
  obtain ⟨l,ty⟩ := a.type
  obtain ⟨ann,_⟩ := Judgment.move ok ⟨ty,s⟩ m
  refine ⟨⟨l,by rw [← runUniv (s := r)]; exact ann.1⟩,⟨u,ann.2⟩,fun t b => ?_⟩
  obtain ⟨j,g,v,s,c⟩ := a.body t b
  obtain ⟨body,copy⟩ := Judgment.move ok ⟨j,s⟩ m
  exact ⟨by rw [atMap r h i.ty]; exact body.1,fun on => copy (g on),v,body.2,c⟩

/-- `S'` has the names of `S`, and what they stand for is moved by a typed map. -/
inductive Follows (D : Fams) (S : Scope) : Scope → Prop where
  | mk : Moved D r S.ctx h → Follows D S (S.map r h)

theorem Follows.item (ok : Ready D.sig) {S' i} (f : Follows D S S') (a : ItemOK D S i) : ItemOK D S' i := by
  cases f with | mk m => exact a.move ok m

theorem Follows.add (ok : Ready D.sig) {S' i} (f : Follows D S S') (a : ItemOK D S i) : Follows D (S.add i) (S'.add i) := by
  cases f with
  | @mk r h m =>
    unfold Scope.add
    cases i.body with
    | none =>
      have := Follows.mk (S := S.bind ⟨i.mode,S.at_ i.ty⟩) (m.under ok (b := i.mode) a.type)
      rw [mapBind,onBinder,← atMap (h := h)] at this
      exact this
    | some t =>
      have := Follows.mk (S := S.put i.mode (S.at_ t)) m
      rw [mapPut,← atMap (h := h)] at this
      exact this

theorem Follows.term (ok : Ready D.sig) {S' t a u} (f : Follows D S S') (j : TermOK D S t a u) : TermOK D S' t a u := by
  cases f with
  | @mk r h m =>
    obtain ⟨body,_⟩ := Judgment.move ok ⟨j.typed,j.admit⟩ m
    exact ⟨by rw [atMap r h a]; exact body.1,body.2,j.budget⟩

/-- Substituting for a newly bound variable fills precisely its slot. -/
theorem Scope.plugBind (S : Scope) (b : Binder) (x : Expr) :
    (S.bind b).map (plug [x]) S.ctx = S.put b.mode x := by
  simp only [Scope.put,Scope.bind,Scope.map,Scope.mk.injEq,true_and]
  funext i
  cases i with
  | zero => simp only [Function.comp,up,runVar]; rfl
  | succ i => simp only [Function.comp,up,Sub.put]; rw [runPlug]; exact dropOne _ _

theorem fillHole (T : Table D) (h : Built D is) {m a t} (ok : ItemOK D (scope is) ⟨m,a,some t⟩) :
    Follows D (scope (⟨m,a,none⟩::is)) (scope (⟨m,a,some t⟩::is)) := by
  have st := h.stands T
  obtain ⟨j,g,_,s,_⟩ := ok.body t rfl
  have := Follows.mk (S := (scope is).bind ⟨m,(scope is).at_ a⟩) (plugMoved (b := ⟨m,_⟩) st.formed j g (s.shown T.ready st ⟨_,j⟩))
  rw [Scope.plugBind] at this
  exact this

/-- Giving a hole its body keeps every later entry, with no new check. -/
theorem Built.fill (T : Table D) {m a t} : ∀ {late : List Item}, Built D (late ++ ⟨m,a,none⟩::is) → ItemOK D (scope is) ⟨m,a,some t⟩ →
    Built D (late ++ ⟨m,a,some t⟩::is) ∧ Follows D (scope (late ++ ⟨m,a,none⟩::is)) (scope (late ++ ⟨m,a,some t⟩::is))
  | [],.cons h _,ok => ⟨.cons h ok,fillHole T h ok⟩
  | _::_,.cons h i,ok => by
    obtain ⟨h',f⟩ := Built.fill T h ok
    exact ⟨.cons h' (f.item T.ready i),f.add T.ready i⟩

/-- A term accepted before a hole is filled is accepted after, and the names pay the same. -/
theorem TermOK.fill (T : Table D) {m a t} {late : List Item} (h : Built D (late ++ ⟨m,a,none⟩::is)) (ok : ItemOK D (scope is) ⟨m,a,some t⟩)
    {x A u} (j : TermOK D (scope (late ++ ⟨m,a,none⟩::is)) x A u) : TermOK D (scope (late ++ ⟨m,a,some t⟩::is)) x A u :=
  (h.fill T ok).2.term T.ready j

/-! ## A closed module -/

def Whole (is : List Item) := ∀ i ∈ is, i.body.isSome = true

theorem wholeCtx (w : Whole is) : (scope is).ctx = [] := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (w i (List.mem_cons_self ..))
    simp only [scope,Scope.add,e]
    exact ih fun j m => w j (List.mem_cons_of_mem _ m)

/-- When every entry has a body, a term computes to a value of its type. -/
theorem Built.canonical (T : Table D) (K : Declared D.sig) (w : Whole is) {t a u} (ok : TermOK D (scope is) t a u) :
    ∃ v, Star ((scope is).at_ t) v ∧ Value D.sig ((scope is).at_ a) v := by
  have j := ok.typed
  rw [wholeCtx w] at j
  exact K.canonical T.closed j

theorem Built.consistent (T : Table D) (K : Declared D.sig) (w : Whole is) {key f xs t u} (found : D.sig.find key = some f)
    (none : f.shape.rows = []) : ¬ TermOK D (scope is) t (.fam key xs) u := by
  intro ok
  have j := ok.typed
  rw [wholeCtx w,atFam] at j
  exact K.consistent T.closed found none j

/-- A definition of a family gives an inhabitant in the whole context, even
if the definition is a law whose uses are not counted. -/
theorem Built.inhabitedFamily (tidy : Tidy D.sig) (h : Built D is) {m key xs t}
    (mem : (⟨m,.fam key xs,some t⟩ : Item) ∈ is) :
    ∃ x ys, Types D.sig (scope is).ctx x (.fam key ys) := by
  induction h with
  | nil => cases mem
  | @cons is i _ a ih =>
    rcases List.mem_cons.mp mem with rfl | earlier
    · have j := (a.body t rfl).1
      rw [atFam] at j
      exact ⟨_,_,j⟩
    obtain ⟨x,ys,j⟩ := ih earlier
    unfold scope Scope.add
    cases i.body with
    | some _ => exact ⟨_,_,j⟩
    | none =>
      have z := weaken tidy j ⟨i.mode,(scope is).at_ i.ty⟩
      simp only [lift,mapVars] at z
      exact ⟨_,_,z⟩

/-- A context proving an empty family admits no typed substitution into the
empty context. Both linking and filling provide such substitutions. -/
theorem noClosedMap {d : Sig} (K : Declared d) (cl : d.holes = []) {g s}
    (maps : Maps d s g []) {key f xs t} (found : d.find key = some f)
    (empty : f.shape.rows = []) (j : Types d g t (.fam key xs)) : False := by
  have typed := substitution K.tidy j maps
  rw [runFam] at typed
  exact K.consistent cl found empty typed

/-! ## Successive fillings -/

/-- Some of the holes of `is` have been filled, one after another, each by a term
that was accepted over what stands before it. -/
inductive Filling (D : Fams) : List Item → List Item → Prop where
  | refl (is : List Item) : Filling D is is
  | step {is : List Item} {late m a t js} : ItemOK D (scope js) ⟨m,a,some t⟩ →
      Filling D is (late ++ ⟨m,a,none⟩::js) → Filling D is (late ++ ⟨m,a,some t⟩::js)

/-- Iterate a scope property preserved by a single typed substitution.
Each step obtains the next well-formed interface from the same fill. -/
theorem Filling.transport (T : Table D) {is js} (h : Built D is) (f : Filling D is js)
    (P : Scope → Prop) (send : ∀ {S U}, Follows D S U → P S → P U)
    (start : P (scope is)) : Built D js ∧ P (scope js) := by
  induction f with
  | refl => exact ⟨h,start⟩
  | step body _ ih =>
    obtain ⟨built,moved⟩ := ih.1.fill T body
    exact ⟨built,send moved ih.2⟩

/-- What was accepted over the holes is accepted after they are filled. -/
theorem Filling.term (T : Table D) {is js} (h : Built D is) (f : Filling D is js) {x A u}
    (ok : TermOK D (scope is) x A u) : Built D js ∧ TermOK D (scope js) x A u :=
  f.transport T h (fun S => TermOK D S x A u) (fun m => m.term T.ready) ok

/-- The typed substitution for a single step, lifted past later entries. -/
private theorem fillingMap (tidy : Tidy D.sig) {js m a t}
    (ok : ItemOK D (scope js) ⟨m,a,some t⟩) (late : List Item) :
    ∃ s h, Maps D.sig s (scope (late ++ ⟨m,a,none⟩::js)).ctx h ∧
      (scope (late ++ ⟨m,a,none⟩::js)).map s h = scope (late ++ ⟨m,a,some t⟩::js) := by
  induction late with
  | nil =>
    exact ⟨_,_,plugTyped (b := ⟨m,(scope js).at_ a⟩) (ok.body t rfl).1,
      (scope js).plugBind ⟨m,(scope js).at_ a⟩ ((scope js).at_ t)⟩
  | cons i late ih =>
    obtain ⟨s,h,M,e⟩ := ih
    simp only [List.cons_append,scope,Scope.add,← e]
    cases i.body with
    | none =>
      refine ⟨_,_,mapsNext tidy M ⟨i.mode,_⟩,?_⟩
      rw [mapBind,onBinder,atMap]
    | some v =>
      refine ⟨s,h,M,?_⟩
      simp only [mapPut,atMap]

theorem Filling.maps (tidy : Tidy D.sig) {js} (f : Filling D is js) :
    ∃ s, Maps D.sig s (scope is).ctx (scope js).ctx := by
  induction f with
  | refl => exact ⟨.var,fun i b e => by rw [idRun]; exact .var e⟩
  | @step late m a t js body _ ih =>
    obtain ⟨r,prev⟩ := ih
    obtain ⟨s,h,next,e⟩ := fillingMap tidy body late
    rw [← e]
    refine ⟨run s ∘ r,fun i b get => ?_⟩
    rw [← runRun]
    exact substitution tidy (prev i b get) next

theorem Filling.conflictOfTypes (K : Declared D.sig) (cl : D.sig.holes = []) {is js} (f : Filling D is js)
    (w : Whole js) {key g xs t} (found : D.sig.find key = some g) (none : g.shape.rows = [])
    (ok : Types D.sig (scope is).ctx t (.fam key xs)) : False := by
  obtain ⟨s,maps⟩ := f.maps K.tidy
  rw [wholeCtx w] at maps
  exact noClosedMap K cl maps found none ok

/-- A contradiction rules out every complete filling. -/
theorem Filling.conflict (T : Table D) (K : Declared D.sig) {is js} (_h : Built D is) (f : Filling D is js) (w : Whole js)
    {key g xs t u} (found : D.sig.find key = some g) (none : g.shape.rows = [])
    (ok : TermOK D (scope is) t (.fam key xs) u) : False := by
  have j := ok.typed
  rw [atFam] at j
  exact f.conflictOfTypes K T.closed w found none j

#print axioms Built.inhabitedFamily
#print axioms noClosedMap
#print axioms Filling.term
#print axioms Filling.conflictOfTypes
#print axioms Filling.conflict
#print axioms Built.safe
#print axioms TermOK.fill
#print axioms Built.canonical
#print axioms Built.consistent
end Yuta.Admission
