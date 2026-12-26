import research.OneContext.Paying
import research.Parameters.Canonical

/-! A module is a context. Its holes, laws, hidden types and definitions are
entries, and a hole is filled by giving its entry a body. -/
namespace OneContext
open UK2 UK3 Expr Param
open YutaUsage (Mode Fits Calls)
open UK3.Usage (Upper replaceTop)
open Param (Spends)

/-- An entry as it is written: `x :ᵐ A` or `x :ᵐ A := t`. -/
structure Item where
  mode : Mode
  ty : Expr
  body : Option Expr := none

def Scope.add (S : Scope) (i : Item) : Scope := match i.body with
  | none => S.bind ⟨i.mode,S.at_ i.ty⟩
  | some t => S.put i.mode (S.at_ t)

def scope : List Item → Scope
  | [] => {}
  | i::is => (scope is).add i

/-- What an entry must satisfy. No entry asks for evidence that its own values
can be copied: a body stands at every mention. -/
structure ItemOK (D : Fams) (S : Scope) (i : Item) : Prop where
  type : TypeOf D.sig S.ctx (S.at_ i.ty)
  shown : ∃ u, Admit D S false i.ty u
  body : ∀ t, i.body = some t → Types D.sig S.ctx (S.at_ t) (S.at_ i.ty) ∧ Gives D.sig S.ctx i.mode (S.at_ t) ∧
    ∃ u, Admit D S i.mode.consumes t u ∧ (i.mode.consumes = true → Reusable S.frame u)

inductive Built (D : Fams) : List Item → Prop where
  | nil : Built D []
  | cons : Built D is → ItemOK D (scope is) i → Built D (i::is)

/-- The table of families is closed: what a family needs of a Spec is a parameter. -/
structure Table (D : Fams) : Prop where
  ready : Ready D.sig
  plain : Plain D.sig
  closed : D.sig.holes = []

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
  reusable : ∀ u, Reusable S.frame u → Reusable (Param.frame D.sig S.ctx) (F u)
  budget : ∀ u, Budget S.frame u → Budget (Param.frame D.sig S.ctx) (F u)

theorem withinReusable {r u v} (h : Reusable r v) (k : Within u v) : Reusable r u := by
  intro i b e n
  have m : (v i).get 0 ≠ 0 := fun z => n (((k i 0).2 (by rw [z]; decide)).trans z)
  exact ⟨(h i b e m).1,Usage.fits k i (h i b e m).2⟩

theorem Built.bounds (T : Table D) (h : Built D is) : ∃ F, Bounds D (scope is) F := by
  induction h with
  | nil =>
    have e : ∀ {i : Nat} {b : Binder}, (Param.frame D.sig [])[i]? = some b → False := by
      intro i b h; simp [Param.frame,Param.resources,flat,T.closed] at h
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
      obtain ⟨w,free,image⟩ : ∃ w, Reusable (Param.frame D.sig (scope is).ctx) w ∧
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

/-- A term of the written type `a`, accepted over a module. -/
structure TermOK (D : Fams) (S : Scope) (t a : Expr) (u : Uses) : Prop where
  typed : Types D.sig S.ctx (S.at_ t) (S.at_ a)
  admit : Admit D S true t u
  budget : Budget S.frame u

/-- With every body in its place an accepted term has its type, its evidence
and an account within the budget, and so has everything that it reduces to. -/
theorem Built.safe (T : Table D) (h : Built D is) {t a u t'} (ok : TermOK D (scope is) t a u) (p : Star ((scope is).at_ t) t') :
    Types D.sig (scope is).ctx t' ((scope is).at_ a) ∧ Shown D (scope is).ctx t' ∧
    ∃ w, Spends (flat D.sig) (scope is).ctx t' w ∧ Budget (Param.frame D.sig (scope is).ctx) w := by
  obtain ⟨F,f⟩ := h.bounds T
  have st := h.stands T
  have hi := Usage.upperBudget (budget_iff.mpr (f.budget _ ok.budget))
  obtain ⟨w,s,k⟩ := ok.admit.pays T.ready rfl ⟨_,ok.typed⟩ f.toPays (Usage.upperBudget (budget_iff.mpr ok.budget)) hi
  obtain ⟨z,s,q⟩ := multiUse T.ready.tidy ok.typed p s (hi.lower k)
  exact ⟨multiType T.ready.tidy ok.typed p,multiShown T.ready T.plain st.formed (ok.admit.shown T.ready st ⟨_,ok.typed⟩) ⟨_,ok.typed⟩ p,
    z,s,budget_iff.mp ((Usage.trans q k).budget (budget_iff.mpr (f.budget _ ok.budget)))⟩

/-! ## Filling a hole -/

theorem ItemOK.move (ok : Ready D.sig) {i : Item} (a : ItemOK D S i) {r h} (m : Moved D r S.ctx h) : ItemOK D (S.map r h) i := by
  obtain ⟨u,s⟩ := a.shown
  refine ⟨by rw [atMap]; exact moveType ok m a.type,⟨u,s.move ok ⟨_,a.type.choose_spec⟩ m⟩,fun t b => ?_⟩
  obtain ⟨j,g,v,s,c⟩ := a.body t b
  exact ⟨by rw [atMap,atMap]; exact substitution ok.tidy j m.typed,by rw [atMap]; exact g.sub ok m ⟨_,j⟩,v,s.move ok ⟨_,j⟩ m,c⟩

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
  | mk m => exact ⟨by rw [atMap,atMap]; exact substitution ok.tidy j.typed m.typed,j.admit.move ok ⟨_,j.typed⟩ m,j.budget⟩

theorem fillHole (T : Table D) (h : Built D is) {m a t} (ok : ItemOK D (scope is) ⟨m,a,some t⟩) :
    Follows D (scope (⟨m,a,none⟩::is)) (scope (⟨m,a,some t⟩::is)) := by
  have st := h.stands T
  obtain ⟨j,g,_,s,_⟩ := ok.body t rfl
  have := Follows.mk (S := (scope is).bind ⟨m,(scope is).at_ a⟩) (plugMoved (b := ⟨m,_⟩) st.formed j g (s.shown T.ready st ⟨_,j⟩))
  have e : ((scope is).bind ⟨m,(scope is).at_ a⟩).map (plug [(scope is).at_ t]) (scope is).ctx = (scope is).put m ((scope is).at_ t) := by
    simp only [Scope.put,Scope.bind,Scope.map,Scope.mk.injEq,true_and]
    funext i
    cases i with
    | zero => simp only [Function.comp,up,runVar]; rfl
    | succ i => simp only [Function.comp,up,put]; rw [runPlug]; exact (dropOne _ _).symm
  rw [e] at this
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

#print axioms Built.safe
#print axioms TermOK.fill
#print axioms Built.canonical
#print axioms Built.consistent
end OneContext
