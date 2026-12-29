import research.MeaningRereadTyped
import Yuta.Surface.Image
import Yuta.Surface.Runs
import Yuta.Kernel.OneContext.Names

namespace Right.Expansion11
open Surface Surface.Reread UK2 OneContext
open UK3 hiding place
open UK3.Compute (Stars starElim starSplit starPack)
open OneContext.Moves (starPi starSigma starLam starInst starSpine)
open Typed11 (HasType AllTyped)
open Surface.Reread.SigMap (starsFront starsMap)

def Under (s : Sub) (a b : Expr) :=
  Star (place s a) (place s b) ∧
  ∀ k m A t, a = .lam k m A t → ∃ B u, b = .lam k m B u ∧ Star (place (up s) t) (place (up s) u)

variable {s : Sub} {a b x y : Expr}

theorem plain (h : Star (place s a) (place s b)) (no : IsLambda a = false) : Under s a b :=
  ⟨h,by rintro _ _ _ _ rfl; contradiction⟩

theorem appStep (f : Under s a b) (arg : Star (place s x) (place s y)) :
    Under s (.app a x) (.app b y) := by
  refine plain ?_ rfl
  by_cases l : IsLambda a = false
  · rw [place.eq_8 _ _ _ (by rintro k m A t rfl; contradiction)]
    refine (show Star (.app (place s a) (place s x)) (.app (place s b) (place s y)) from
      starSpine f.1 (.cons arg .nil)).trans ?_
    by_cases h : IsLambda b = false
    · rw [place.eq_8 s b y (by rintro _ _ _ _ rfl; contradiction)]; exact .refl
    cases b <;> try contradiction
    rw [place,place,← Machine.betaPlace]
    exact .cons (.beta (.same _) (.same _)) .refl
  · cases a <;> try contradiction
    obtain ⟨B,u,rfl,j⟩ := f.2 _ _ _ _ rfl
    rw [place,place,← Machine.betaPlace,← Machine.betaPlace]
    exact starInst j (.cons arg .nil)

theorem placeLift (s : Sub) (t : Expr) :
    place (up s) (lift 1 t) = lift 1 (place s t) := by
  rw [← runShift,runPlace]
  exact placeRen _ t Ren.fresh _ (by funext i; simp [Ren.fresh,up,runShift])

theorem idle (f : Needs) (c) (h : Star (place s a) (place s b)) :
    Star (place s (f.idle c a)) (place s (f.idle c b)) := by
  unfold Needs.idle
  induction f.types.zipIdx with
  | nil => exact h
  | cons q qs ih =>
    simp only [List.foldr_cons,place,placeLift]
    exact starLam .refl (ih.map (lift 1) (fun p => p.shifted _))

theorem noApps {a} (no : IsLambda a = false) (xs : List Expr) :
    IsLambda (apps a xs) = false := by
  induction xs generalizing a with
  | nil => exact no
  | cons _ _ ih => exact ih rfl

theorem appList {a} (no : IsLambda a = false) {xs ys}
    (h : Stars (xs.map (place s)) (ys.map (place s))) :
    Star (place s (apps a xs)) (place s (apps a ys)) := by
  have eq (u : Expr) (n : IsLambda u = false) (zs : List Expr) :
      place s (apps u zs) = apps (place s u) (zs.map (place s)) := by
    induction zs generalizing u with
    | nil => rfl
    | cons z zs ih =>
      change place s (apps (.app u z) zs) = apps (.app (place s u) (place s z)) _
      rw [ih _ rfl,place.eq_8 _ _ _ (by rintro _ _ _ _ rfl; contradiction)]
  rw [eq a no,eq a no]
  exact starSpine .refl h

def placed (d : Kernel) (n : Nat) (t : Expr) :=
  place (raises d.module.scope.sub n) (d.writeAt n t)

def Aligned (d : Kernel) (defs : List (String × Expr)) :=
  ∀ k t, defs.lookup k = some t → ∀ n, Star (placed d n (.global k)) (placed d n t)


variable {d : Kernel} {defs : List (String × Expr)}

theorem noLook (d : Kernel) (k : String) (n) : IsLambda (d.look k n) = false := by
  unfold Kernel.look
  split <;> rfl

theorem expansion (al : Aligned d defs) (t : Expr) (n : Nat) :
    Under (raises d.module.scope.sub n) (d.writeAt n t) (d.writeAt n (expand defs t)) := by
  let names := fun k i => (d.needs.get? k).map (·.bind d.look i)
  unfold Kernel.writeAt
  induction t using Expr.rec (motive_2 := fun ts => ∀ n, Stars
      ((writeAll d.look names n ts).map (place (raises d.module.scope.sub n)))
      ((writeAll d.look names n (ts.map (expand defs))).map (place (raises d.module.scope.sub n)))) generalizing n with
  | nil => exact .nil
  | cons t ts ih it =>
    rename_i n
    simp only [List.map_cons,writeAll]
    exact .cons (ih n).1 (it n)
  | global k =>
    refine plain ?_ (by rw [write]; exact noLook ..)
    rw [expand]
    cases h : defs.lookup k with
    | none => exact .refl
    | some t => exact al k t h n
  | var | univ => simp only [expand,write]; exact plain .refl rfl
  | pi _ _ _ _ ih it =>
    simp only [expand,write]; refine plain ?_ rfl
    rw [place,place]; exact starPi (ih n).1 (it (n+1)).1
  | sigma _ _ _ _ ih it =>
    simp only [expand,write]; refine plain ?_ rfl
    rw [place,place]; exact starSigma (ih n).1 (it (n+1)).1
  | lam _ _ _ _ ih it =>
    simp only [expand,write]
    constructor
    · rw [place,place]; exact starLam (ih n).1 (it (n+1)).1
    · rintro _ _ _ _ e; cases e; exact ⟨_,_,rfl,(it (n+1)).1⟩
  | app _ _ ih it => simp only [expand,write]; exact appStep (ih n) (it n).1
  | pack _ _ _ ih it ir =>
    simp only [expand,write]; refine plain ?_ rfl
    rw [place,place]; exact starPack (ih n).1 (it n).1 (ir n).1
  | split _ _ _ ih it ir =>
    simp only [expand,write]; refine plain ?_ rfl
    rw [place,place]; exact starSplit (ih n).1 (it (n+1)).1 (ir (n+2)).1
  | fam k xs ih =>
    simp only [expand,write]
    split
    · refine plain ?_ rfl
      rw [place,place,placeMap,placeMap,List.map_append,List.map_append]
      exact (starsFront _ (ih n)).under (.fam _) .fam
    · exact plain (appList (noLook ..) (ih n)) (noApps (noLook ..) _)
  | intro k j xs ih =>
    simp only [expand,write]; refine plain ?_ rfl
    rw [place,place,placeMap,placeMap,List.map_append,List.map_append]
    exact (starsFront _ (ih n)).under (.intro _ _) .intro
  | elim k p m bs x im ib ix =>
    simp only [expand,write]; refine plain ?_ rfl
    rw [place,place,placeMap,placeMap]
    refine starElim (idle _ _ (im n).1) ?_ (ix n).1
    have mapIdle (f : Needs) (s : Sub) {us vs : List Expr}
        (h : Stars (us.map (place s)) (vs.map (place s))) :
        Stars ((us.map (f.idle .once)).map (place s)) ((vs.map (f.idle .once)).map (place s)) := by
      induction us generalizing vs with
      | nil => cases vs <;> cases h; exact .nil
      | cons u us ih =>
        cases vs <;> cases h
        exact .cons (idle _ _ (by assumption)) (ih (by assumption))
    exact mapIdle _ _ (ib n)

theorem expanded {t a} (al : Aligned d defs) (j : HasType d t a) :
    HasType d (expand defs t) a := Typed11.preserved j (expansion al t 0).1
#print axioms expanded

/-- A table entry comes from a named declaration, and substituting
its body in any binder context is a forward reduction. -/
structure TableOK (w : World) (xs : List (String × Expr)) : Prop where
  names : Aligned w.env.kernel xs
  typed : ∀ e ∈ xs, ∃ g ∈ w.env.globals, g.name = e.1 ∧ HasType w.env.kernel e.2 g.binding.ty

def Entries (w : World) :=
  ∀ g ∈ w.env.globals, ∀ t, g.source = .definition t →
    HasType w.env.kernel t g.binding.ty ∧
    ∀ n, Star (placed w.env.kernel n (.global g.name)) (placed w.env.kernel n t)

variable {w : World}

theorem TableOK.push {g : UK2.Entry} {t} (p : TableOK w defs) (h : Entries w)
    (mem : g ∈ w.env.globals) (src : g.source = .definition t) :
    TableOK w ((g.name,expand defs t)::defs) := by
  obtain ⟨j,red⟩ := h g mem t src
  constructor
  · intro k u e n
    rw [List.lookup_cons] at e
    split at e
    · rename_i eq
      have := eq_of_beq eq
      subst k
      cases e
      exact (red n).trans (expansion p.names t n).1
    · exact p.names k u e n
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨g,mem,rfl,expanded p.names j⟩
    · exact p.typed x hx

theorem fold (ok : TableOK w w.defs) (h : Entries w) (use : List String)
    (xs : List UK2.Entry) (sub : ∀ g ∈ xs, g ∈ w.env.globals) :
    TableOK w (xs.foldr (fun g ds => match g.source with
      | .definition t => if use.any (fun l => g.name == l || g.name.startsWith (l ++ ".case ")) then (g.name,expand ds t)::ds else ds
      | _ => ds) w.defs) := by
  induction xs with
  | nil => exact ok
  | cons g xs ih =>
    have tail := ih fun x m => sub x (.tail _ m)
    rw [List.foldr_cons]
    cases src : g.source <;> simp only
    · exact tail
    · exact tail
    · split
      · exact tail.push h (sub _ (.head _)) src
      · exact tail

theorem runningOK (ok : TableOK w w.defs) (h : Entries w) : TableOK w (running w) := by
  unfold running
  dsimp only
  repeat' first | exact ok | exact fold ok h _ _ (fun _ m => m) | split

theorem runningTyped (ok : TableOK w w.defs) (h : Entries w) : AllTyped w :=
  (runningOK ok h).typed

#print axioms runningTyped

/-- The worlds used by Reread.everything, before the local update of defs. -/
def worlds (b : Surface.Built) : List World :=
  b.world :: (b.parts.map (·.part.world) ++ b.trials.map (·.2.2))

/-- The remaining input to runningTyped, stated at the build boundary. -/
def FromBuild : Prop :=
  ∀ {ms b}, Surface.build ms = .ok b → ∀ w ∈ worlds b, TableOK w w.defs ∧ Entries w

theorem fromBuild (source : FromBuild) {ms b} (ok : Surface.build ms = .ok b) :
    ∀ w ∈ worlds b, AllTyped w :=
  fun w m => (source ok w m).elim runningTyped

theorem constant {env env' : Surface.Env} {k m a t}
    (ok : env.constant k m a (some t) = .ok env') :
    HasType env.kernel t a := by
  unfold Surface.Env.constant Surface.Env.attempt at ok
  by_cases seen : env.globals.any (·.name == k)
  · simp [seen,bind,Except.bind,Except.mapError,throw,throwThe,MonadExceptOf.throw] at ok
  · cases h : env.kernel.push (.const k ⟨m,a⟩ (some t)) with
    | some e => exact Typed11.pushed h
    | none =>
      unfold Kernel.push at h
      simp [seen,Surface.Env.pushUsing,Surface.Env.advance,h,bind,Except.bind,pure,Except.pure,Except.mapError,throw,throwThe,MonadExceptOf.throw] at ok

#print axioms constant
#print axioms fromBuild
end Right.Expansion11
