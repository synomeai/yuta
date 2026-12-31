import Yuta.Surface.Entry
import Yuta.Kernel.Similar
import Yuta.Kernel.Live
import Yuta.Kernel.Moves

/-! The kernel term of a term of the elaborator. `θ` gives every name a closed
term, and every family of the elaborator a family of the kernel with its first
arguments: the equality of the type `A` is the kernel's one equality family at
`A`. So `θ.act` writes these arguments in front, and a motive and the branches
skip them (`Needs.idle`), as `Surface.write` does. It commutes with
substitution (`SigMap.actSub`) and computation (`SigMap.star`). -/
namespace Surface.Reread
open Yuta.Term Yuta.Term.Expr Yuta.Metatheory
open Yuta.Admission.Many (Under)
open Compute (Stars starPack starSplit starElim)
open Yuta.Admission.Moves (starPi starSigma starLam starInst starSpine starArgs)

structure SigMap where
  fam : String → Needs := fun k => {name := k}
  glob : String → Expr := .global

namespace SigMap

def act (θ : SigMap) : Expr → Expr
  | .univ l => .univ l
  | .var i => .var i
  | .global key => θ.glob key
  | .pi k b a t => .pi k b (θ.act a) (θ.act t)
  | .lam k b a t => .lam k b (θ.act a) (θ.act t)
  | .app f x => .app (θ.act f) (θ.act x)
  | .sigma b c a t => .sigma b c (θ.act a) (θ.act t)
  | .pack s x y => .pack (θ.act s) (θ.act x) (θ.act y)
  | .split x m t => .split (θ.act x) (θ.act m) (θ.act t)
  | .fam key xs => .fam (θ.fam key).name ((θ.fam key).args ++ xs.map θ.act)
  | .intro key j xs => .intro (θ.fam key).name j ((θ.fam key).args ++ xs.map θ.act)
  | .elim key p m bs x => .elim (θ.fam key).name (p.map (List.replicate (θ.fam key).args.length false ++ ·)) ((θ.fam key).idle .many (θ.act m))
      ((bs.map θ.act).map ((θ.fam key).idle .once)) (θ.act x)


private def actShared (θ : SigMap) := Yuta.Term.Shared.run {
    glob := fun _ => θ.glob
    fam := fun _ k xs => .fam (θ.fam k).name ((θ.fam k).args ++ xs)
    intro := fun _ k i xs => .intro (θ.fam k).name i ((θ.fam k).args ++ xs)
    elim := fun _ k p m bs x =>
      .elim (θ.fam k).name (p.map (List.replicate (θ.fam k).args.length false ++ ·))
        ((θ.fam k).idle .many m) (bs.map ((θ.fam k).idle .once)) x
  } (fun _ => θ.act) (by intro d t; cases t <;> rw [act] <;> rfl) 0

@[csimp] private theorem act_eq : @act = @actShared := by
  funext θ t; unfold actShared; rw [Yuta.Term.Shared.run_eq]

def binder (θ : SigMap) (b : Binder) : Binder := ⟨b.mode,θ.act b.ty⟩

/-- The terms that `θ` gives have no variables, and one family of the kernel
has the same number of first arguments wherever it is used. -/
structure Closed (θ : SigMap) : Prop where
  glob : ∀ key s, run s (θ.glob key) = θ.glob key
  args : ∀ key, ∀ a ∈ (θ.fam key).args, ∀ s, run s a = a
  types : ∀ key, (θ.fam key).Closed
  even : ∀ key, (θ.fam key).types.length = (θ.fam key).args.length
  alike : ∀ key key', (θ.fam key).name = (θ.fam key').name → (θ.fam key).args.length = (θ.fam key').args.length

/-- What substitution and computation need of `θ`: all but the last clause. -/
structure Steady (θ : SigMap) : Prop where
  glob : ∀ key s, run s (θ.glob key) = θ.glob key
  args : ∀ key, ∀ a ∈ (θ.fam key).args, ∀ s, run s a = a
  types : ∀ key, (θ.fam key).Closed
  even : ∀ key, (θ.fam key).types.length = (θ.fam key).args.length
theorem Closed.steady {θ : SigMap} (cl : θ.Closed) : θ.Steady := ⟨cl.glob,cl.args,cl.types,cl.even⟩
instance {θ : SigMap} : Coe θ.Closed θ.Steady := ⟨Closed.steady⟩

variable {θ η : SigMap}

theorem Steady.argsRun (cl : θ.Steady) (key s) : (θ.fam key).args.map (run s) = (θ.fam key).args :=
  (List.map_congr_left fun a m => cl.args key a m s).trans (List.map_id _)
theorem Steady.idle (cl : θ.Steady) (key c s t) : (θ.fam key).idle c (run s t) = run s ((θ.fam key).idle c t) := by
  have := Needs.idleMove (θ.fam key) (cl.types key) c s t
  rwa [Needs.move,cl.argsRun] at this
theorem Steady.idles (cl : θ.Steady) (key c s ts) : (List.map ((θ.fam key).idle c) ts).map (run s) = (ts.map (run s)).map ((θ.fam key).idle c) := by
  rw [List.map_map,List.map_map]; exact List.map_congr_left fun t _ => (cl.idle ..).symm

theorem Closed.argsRun (cl : θ.Closed) (key s) : (θ.fam key).args.map (run s) = (θ.fam key).args := cl.steady.argsRun key s
theorem Closed.idle (cl : θ.Closed) (key c s t) : (θ.fam key).idle c (run s t) = run s ((θ.fam key).idle c t) := cl.steady.idle key c s t
theorem Closed.idles (cl : θ.Closed) (key c s ts) : (List.map ((θ.fam key).idle c) ts).map (run s) = (ts.map (run s)).map ((θ.fam key).idle c) := cl.steady.idles key c s ts

theorem natural (cl : θ.Steady) (s r : Sub)
    (stable : ∀ n i, θ.act (lift n (s i)) = lift n (r i)) (t : Expr) :
    θ.act (run s t) = run r (θ.act t) := by
  suffices ∀ d, θ.act (mapVars (atDepth s) d t) = mapVars (atDepth r) d (θ.act t) from this 0
  have idle : ∀ key c d t, (θ.fam key).idle c (mapVars (atDepth r) d t) = mapVars (atDepth r) d ((θ.fam key).idle c t) := by
    intro key c d t; rw [← runUnder]; exact cl.idle ..
  have args : ∀ key d, (θ.fam key).args.map (mapVars (atDepth r) d) = (θ.fam key).args := by
    intro key d; rw [← runUnder]; exact cl.argsRun ..
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ d, (xs.map (mapVars (atDepth s) d)).map θ.act =
      (xs.map θ.act).map (mapVars (atDepth r) d)) with
  | var => intro d; simp only [mapVars,act]; split <;> simp [act,atDepth,stable]
  | global key => intro d; simp only [mapVars,act]; rw [← runUnder]; exact (cl.glob key _).symm
  | fam _ _ a => intro d; simp only [mapVars,act,a,List.map_append,args]
  | intro _ _ _ a => intro d; simp only [mapVars,act,a,List.map_append,args]
  | elim key p m bs x a b c =>
    intro d; simp only [mapVars,act,a,b,c,idle]
    congr 1
    simp only [List.map_map]
    exact List.map_congr_left fun t _ => idle ..
  | _ => intros; simp only [mapVars,act,List.map_nil,List.map_cons, *]

theorem actLift (cl : θ.Steady) (n t) : θ.act (lift n t) = lift n (θ.act t) := by
  rw [← runShift]
  apply natural cl
  intros; simp [lift,mapVars,act]
theorem actRun (cl : θ.Steady) (s t) : θ.act (run s t) = run (θ.act ∘ s) (θ.act t) :=
  natural cl _ _ (fun n i => actLift cl n (s i)) _
theorem actSub (cl : θ.Steady) (xs t) : θ.act (Yuta.Term.subst xs t) = Yuta.Term.subst (xs.map θ.act) (θ.act t) := by
  rw [← runPlug,← runPlug,actRun cl]
  congr 1
  funext i
  simp only [Function.comp_apply,plug,List.getElem?_map,List.length_map]
  cases xs[i]? <;> simp [act]
theorem actApps (t : Expr) (xs : List Expr) : θ.act (apps t xs) = apps (θ.act t) (xs.map θ.act) := by
  induction xs generalizing t <;> simp_all [apps,act]

/-! ### Computation -/

/-- What skips the first arguments is itself once it has them. -/
theorem idleUnder (f : Needs) (c t) : Under f.types.length (f.idle c t) t := by
  unfold Needs.idle
  have : ∀ qs : List (Expr × Nat), Under qs.length (qs.foldr (fun (a,i) t => .lam c .index (Yuta.Term.subst (f.args.take i).reverse a) (lift 1 t)) t) t := by
    intro qs
    induction qs with
    | nil => exact .bare
    | cons q qs ih => exact .under ih
  simpa using this f.types.zipIdx
theorem idleStar (f : Needs) (c) {t u} (h : Star t u) : Star (f.idle c t) (f.idle c u) := by
  unfold Needs.idle
  generalize f.types.zipIdx = qs
  induction qs with
  | nil => exact h
  | cons q qs ih => exact starLam .refl (ih.map _ fun p => p.shifted 1)

theorem inputsKept {key p m bs as xs bits} : inputs key p m bs (as ++ xs) (List.replicate as.length false ++ bits) = as ++ inputs key p m bs xs bits := by
  induction as with
  | nil => rfl
  | cons a as ih => unfold inputs at *; simp [List.replicate_succ,ih]
theorem actInputs (key p m bs xs bits) : (inputs key p m bs xs bits).map θ.act =
    inputs (θ.fam key).name (p.map (List.replicate (θ.fam key).args.length false ++ ·)) ((θ.fam key).idle .many (θ.act m)) ((bs.map θ.act).map ((θ.fam key).idle .once)) (xs.map θ.act) bits := by
  induction xs generalizing bits with
  | nil => simp [inputs]
  | cons x xs ih =>
    cases bits with
    | nil => simp [inputs]
    | cons bit bits => unfold inputs at *; cases bit <;> simp [ih,act]

theorem starsFront (as : List Expr) {xs ys} (h : Stars xs ys) : Stars (as ++ xs) (as ++ ys) := by
  induction as with | nil => exact h | cons a _ ih => exact .cons .refl ih
theorem starsMap (f : Expr → Expr) (k : ∀ {t u}, Star t u → Star (f t) (f u)) {xs ys} (h : Stars xs ys) : Stars (xs.map f) (ys.map f) := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons (k a) ih
/-- Computing below the head. -/
theorem elimStar {k p m m' bs bs' x x'} (a : Star (θ.act m) (θ.act m')) (b : Stars (bs.map θ.act) (bs'.map θ.act)) (c : Star (θ.act x) (θ.act x')) :
    Star (θ.act (.elim k p m bs x)) (θ.act (.elim k p m' bs' x')) := by
  rw [act,act]; exact starElim (idleStar _ _ a) (starsMap _ (idleStar _ _) b) c

/-- **What a term computes to, its image computes to.** -/
theorem par (cl : θ.Steady) {t u} (p : Par t u) : Star (θ.act t) (θ.act u) := by
  induction p using Par.rec
      (motive_2 := fun xs ys _ => Stars (xs.map θ.act) (ys.map θ.act)) with
  | global | univ | var => exact .refl
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | pi _ _ a b => rw [act,act]; exact starPi a b
  | sigma _ _ a b => rw [act,act]; exact starSigma a b
  | lam _ _ a b => rw [act,act]; exact starLam a b
  | app _ _ a b => rw [act,act]; exact starSpine a (.cons b .nil)
  | pack _ _ _ a b c => rw [act,act]; exact ((a.map (.pack · _ _) (.pack · (.same _) (.same _))).trans (b.map (.pack _ · _) (.pack (.same _) · (.same _)))).trans (c.map (.pack _ _ ·) (.pack (.same _) (.same _) ·))
  | split _ _ _ a b c => rw [act,act]; exact ((a.map (.split · _ _) (.split · (.same _) (.same _))).trans (b.map (.split _ · _) (.split (.same _) · (.same _)))).trans (c.map (.split _ _ ·) (.split (.same _) (.same _) ·))
  | fam _ a => rw [act,act]; exact (starsFront _ a).under (.fam _) .fam
  | intro _ a => rw [act,act]; exact (starsFront _ a).under (.intro _ _) .intro
  | elim _ _ _ a b c => exact elimStar a b c
  | beta _ _ a b =>
    rw [act,act,actSub cl]
    exact (starSpine (starLam .refl a) (.cons b .nil)).trans (.cons (.beta (.same _) (.same _)) .refl)
  | pair _ _ _ a b c =>
    rw [act,act,actSub cl]
    exact (starSplit (starPack .refl b c) .refl a).trans (.cons (.pair (.same _) (.same _) (.same _)) .refl)
  | @iota m m' bs bs' xs xs' j b' p bits key _ _ _ arm route len a b c =>
    have r : Star (θ.act (.intro key j xs)) (θ.act (.intro key j xs')) := by rw [act,act]; exact (starsFront _ c).under (.intro _ _) .intro
    refine (elimStar a b r).trans ?_
    rw [act,act,actApps,actInputs]
    have one := Par.iota (key := (θ.fam key).name) (j := j) (p := p.map (List.replicate (θ.fam key).args.length false ++ ·)) (bits := List.replicate (θ.fam key).args.length false ++ bits)
      (b' := (θ.fam key).idle .once (θ.act b')) (.same ((θ.fam key).idle .many (θ.act m'))) (.same ((List.map θ.act bs').map ((θ.fam key).idle .once)))
      (.same ((θ.fam key).args ++ List.map θ.act xs')) (by simp only [List.getElem?_map,arm]; rfl) (by simp only [List.getElem?_map,route]; rfl) (by simp [len])
    refine .cons one ?_
    rw [inputsKept]
    exact (idleUnder (θ.fam key) .once _).star _ (cl.even key).symm _
theorem star (cl : θ.Steady) {t u} (p : Star t u) : Star (θ.act t) (θ.act u) := by
  induction p with
  | refl => exact .refl
  | cons p _ ih => exact (par cl p).trans ih
theorem join (cl : θ.Steady) {t u} (p : Star t u) : Join (θ.act t) (θ.act u) := (star cl p).join

/-- Without names and first arguments nothing changes. -/
theorem actId (t : Expr) : (SigMap.act {}) t = t := by
  induction t using Expr.rec (motive_2 := fun xs => xs.map (SigMap.act {}) = xs) with
  | elim k p m bs x a b c =>
    have id_ : ∀ c, Needs.idle {name := k} c = id := fun c => rfl
    simp only [act,a,b,c,id_,List.map_id,id]
    congr 1; simp
  | _ => simp_all [act]
end SigMap

/-! ### Constants of a term -/

variable {L : String → Prop} {θ η : SigMap}
mutual
/-- A term with no other variables than its own is not changed by a substitution above them. -/
theorem actedIn (cl : θ.Closed) (s : Sub) : ∀ {t n}, In L n t → Yuta.Metatheory.run (raises s n) (θ.act t) = θ.act t
  | .univ _,_,_ => by simp [SigMap.act]
  | .var i,n,h => by rw [SigMap.act]; exact belowVar (L := L) s h
  | .global k,_,_ => by simp only [SigMap.act]; exact cl.glob k _
  | .pi ..,n,h => by simp only [SigMap.act]; rw [runPi,actedIn cl s h.1]; exact congrArg _ (actedIn cl s h.2)
  | .lam ..,n,h => by simp only [SigMap.act]; rw [runLam,actedIn cl s h.1]; exact congrArg _ (actedIn cl s h.2)
  | .sigma ..,n,h => by simp only [SigMap.act]; rw [runSigma,actedIn cl s h.1]; exact congrArg _ (actedIn cl s h.2)
  | .app ..,_,h => by simp only [SigMap.act]; rw [runApp,actedIn cl s h.1,actedIn cl s h.2]
  | .pack ..,_,h => by simp only [SigMap.act]; rw [runPack,actedIn cl s h.1,actedIn cl s h.2.1,actedIn cl s h.2.2]
  | .split ..,n,h => by
    simp only [SigMap.act]; rw [runSplit,actedIn cl s h.1]
    exact congr (congrArg _ (actedIn cl s h.2.1)) (actedIn cl s h.2.2)
  | .fam ..,_,h => by simp only [SigMap.act]; rw [runFam,List.map_append,cl.argsRun,actedAll cl s h]
  | .intro ..,_,h => by simp only [SigMap.act]; rw [runIntro,List.map_append,cl.argsRun,actedAll cl s h]
  | .elim ..,n,h => by
    simp only [SigMap.act]
    rw [runElim,← cl.idle,actedIn cl s h.1,actedIn cl s h.2.2,cl.idles,actedAll cl s h.2.1]
theorem actedAll (cl : θ.Closed) (s : Sub) : ∀ {xs n}, Ins L n xs → (xs.map θ.act).map (Yuta.Metatheory.run (raises s n)) = xs.map θ.act
  | [],_,_ => rfl
  | _::_,_,h => by rw [List.map_cons,List.map_cons,actedIn cl s h.1,actedAll cl s h.2]
end
mutual
/-- **Two choices of values that agree on the constants of a term.** -/
theorem actIn (f : η.fam = θ.fam) (g : ∀ k, L k → η.glob k = θ.glob k) : ∀ {t n}, In L n t → η.act t = θ.act t
  | .univ _,_,_ | .var _,_,_ => by simp only [SigMap.act]
  | .global k,_,h => by simp only [SigMap.act]; exact g k h
  | .pi ..,_,h | .lam ..,_,h | .sigma ..,_,h | .app ..,_,h => by simp only [SigMap.act,actIn f g h.1,actIn f g h.2]
  | .pack ..,_,h | .split ..,_,h => by simp only [SigMap.act,actIn f g h.1,actIn f g h.2.1,actIn f g h.2.2]
  | .fam ..,_,h | .intro ..,_,h => by simp only [SigMap.act,f]; rw [actAll f g h]
  | .elim ..,_,h => by simp only [SigMap.act,f,actIn f g h.1,actIn f g h.2.2]; rw [actAll f g h.2.1]
theorem actAll (f : η.fam = θ.fam) (g : ∀ k, L k → η.glob k = θ.glob k) : ∀ {xs n}, Ins L n xs → xs.map η.act = xs.map θ.act
  | [],_,_ => rfl
  | _::_,_,h => by rw [List.map_cons,List.map_cons,actIn f g h.1,actAll f g h.2]
end
end Surface.Reread
