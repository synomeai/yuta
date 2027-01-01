import Yuta.Kernel_Inversion
import Yuta.Kernel_StrongReduction
import Yuta.Kernel_ComputeSoundness

/-! `Yuta.Term.computeAt` returns the normal form of every strongly normalizing term
once its bound is large enough. Each call works on a reduct or a part of the
term that its caller works on. -/
namespace Yuta.Metatheory.Compute
open Yuta.Term Expr Yuta.Term.Val

theorem agrees {b n t u w} (h : computeAt b t = .ok u) (k : computeAt n t = .ok w) : u = w :=
  unique (confluence (star h) (star k)) (correct h).2 (correct k).2

#print axioms agrees

/-- Some bound is enough, and so is any larger one. -/
def Ends (r : Nat → E α) := ∃ n v, ∀ m ≥ n, r m = .ok v

theorem Ends.of {v : α} : Ends (fun _ => .ok v) := ⟨0,v,fun _ _ => rfl⟩

theorem Ends.succ {r : Nat → E α} (h : Ends fun n => r (n+1)) : Ends r := by
  obtain ⟨n,v,h⟩ := h
  refine ⟨n+1,v,fun m le => ?_⟩
  obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  exact h m (by omega)

theorem Ends.bind {a : Nat → E α} {f : Nat → α → E β} (h : Ends a)
    (k : ∀ v n, a n = .ok v → Ends fun n => f n v) : Ends fun n => a n >>= f n := by
  obtain ⟨n,v,h⟩ := h
  obtain ⟨m,w,k⟩ := k v n (h n (Nat.le_refl _))
  exact ⟨max n m,w,fun l le => by simp only [h l (by omega)]; exact k l (by omega)⟩

theorem mapEnds {go : Nat → α → E β} (xs : List α)
    (h : ∀ x ∈ xs, Ends fun n => go n x) : Ends fun n => xs.mapM (go n) := by
  induction xs with
  | nil => exact .of
  | cons x xs ih =>
    simp only [List.mapM_cons]
    exact (h x (List.mem_cons_self ..)).bind fun _ _ _ =>
      (ih fun y m => h y (List.mem_cons_of_mem _ m)).bind fun _ _ _ => .of

/-! ### The order that the recursion follows -/

abbrev Under (u t : Expr) := Relation.TransGen Below u t
def Upto (u t : Expr) := u = t ∨ Under u t

theorem Upto.under {a b c} (h : Upto a b) (k : Under b c) : Under a c := by
  rcases h with rfl | h
  · exact k
  · exact h.trans k

theorem Upto.over {a b c} (h : Upto b c) (k : Under a b) : Under a c := by
  rcases h with rfl | h
  · exact k
  · exact k.trans h

theorem Upto.part {a b c} (h : Child a b) (k : Upto b c) : Upto a c := .inr (k.over (.single (.inr h)))
theorem reduct {t u} (h : Red t u) : Under u t := .single (.inl h)

theorem Upto.reds {t u} (h : Reds t u) : Upto u t := by
  induction h with
  | refl => exact .inl rfl
  | cons r _ ih => exact .inr (ih.under (reduct r))

theorem Upto.star {t u} (h : Star t u) : Upto u t := .reds h.reds

theorem redApps {t u} (h : Red t u) (xs) : Red (Yuta.Term.apps t xs) (Yuta.Term.apps u xs) := by
  induction xs generalizing t u with
  | nil => exact h
  | cons x xs ih => exact ih (.appL h)

theorem Upto.apps {t u} (h : Star t u) (xs) : Upto (Yuta.Term.apps u xs) (Yuta.Term.apps t xs) :=
  .reds (h.reds.map (Yuta.Term.apps · xs) (fun r => redApps r xs))

theorem Upto.head (t xs) : Upto t (Yuta.Term.apps t xs) := by
  induction xs generalizing t with
  | nil => exact .inl rfl
  | cons x xs ih => exact .part .appL (ih (.app t x))

/-! ### Evaluation -/

theorem feedEnds {N T key p m bs} {ap : Nat → Val → Val → E Val} {again : Nat → Val → E Val}
    (gc : ∀ n f x, Fine N f → Fine N x → Good N (.app (term N f) (term N x)) (ap n f x))
    (gr : ∀ n x, Fine N x → Good N (.elim key p m bs (term N x)) (again n x))
    (hc : ∀ f x, Fine N f → Fine N x → Under (.app (term N f) (term N x)) T → Ends fun n => ap n f x)
    (hr : ∀ x, Fine N x → Under (.elim key p m bs (term N x)) T → Ends fun n => again n x) :
    ∀ (xs : List (Val × Bool)) f, (∀ x ∈ xs, Fine N x.1) → Fine N f →
      Under (apps (term N f) (inputs key p m bs (xs.map fun x => term N x.1) (xs.map Prod.snd))) T →
      Ends fun n => feed (ap n) (again n) f xs := by
  intro xs
  induction xs with
  | nil => intro f _ _ _; exact .of
  | cons z xs ih =>
    intro f all hf un
    obtain ⟨x,r⟩ := z
    have hx := all _ (List.mem_cons_self ..)
    have rest : ∀ y ∈ xs, Fine N y.1 := fun y m => all y (List.mem_cons_of_mem _ m)
    simp only [feed]
    cases r with
    | false =>
      simp only [List.map_cons,inputs,apps] at un
      refine (hc f x hf hx ((Upto.head _ _).under un)).bind fun f' n e => ?_
      obtain ⟨hf',s⟩ := gc n f x hf hx _ e
      simp only [Bool.false_eq_true,ite_false]
      exact ih f' rest hf' ((Upto.apps s _).under un)
    | true =>
      simp only [List.map_cons,inputs,apps] at un
      refine (hc f x hf hx ((Upto.part .appL (Upto.head _ _)).under un)).bind fun f' n e => ?_
      obtain ⟨hf',s⟩ := gc n f x hf hx _ e
      simp only [ite_true]
      refine (hr x hx ((Upto.part .appR (Upto.head _ _)).under un)).bind fun y n e => ?_
      obtain ⟨hy,a⟩ := gr n x hx _ e
      have two := starApp s a
      refine (hc f' y hf' hy ((Upto.star two).under ((Upto.head _ _).under un))).bind fun f2 n e => ?_
      obtain ⟨h2,b⟩ := gc n f' y hf' hy _ e
      exact ih f2 rest h2 ((Upto.apps (two.trans b) _).under un)

theorem evalEnds {T} (acc : Acc Under T) :
    (∀ N g t, FineAll N g → run (scope N g) t = T → Ends fun n => eval n g t) ∧
    (∀ N g k p m bs x, FineAll N g → Fine N x →
      Expr.elim k p (run (scope N g) m) (bs.map (run (scope N g))) (term N x) = T →
      Ends fun n => Val.dispatch n g k p m bs x) := by
  induction acc with
  | intro T _ ih =>
    have ev : ∀ {N g t}, FineAll N g → Under (run (scope N g) t) T → Ends fun n => eval n g t :=
      fun hg u => (ih _ u).1 _ _ _ hg rfl
    have ap : ∀ {N} f x, Fine N f → Fine N x → Under (.app (term N f) (term N x)) T →
        Ends fun n => call (eval n) f x := by
      intro N f x hf hx u
      cases f with
      | fn g k b a t =>
        simp only [call]
        simp only [Fine] at hf
        refine ev (N := N) (by simp only [FineAll]; exact ⟨hx,hf⟩) (.trans (reduct ?_) u)
        rw [scopePush,← beta]
        simp only [term,runLam]
        exact .beta
      | _ => exact .of
    have dis : ∀ N g k p m bs x, FineAll N g → Fine N x →
        Expr.elim k p (run (scope N g) m) (bs.map (run (scope N g))) (term N x) = T →
        Ends fun n => Val.dispatch n g k p m bs x := by
      intro N g k p m bs x hg hx e
      apply Ends.succ
      cases x with
      | node l j xs =>
        simp only [Val.dispatch,Val.dispatchLayer]
        split
        · rename_i b bits q
          obtain ⟨rfl,ba,pa,len⟩ := armSome q
          simp only [Fine] at hx
          have child : Child (run (scope N g) b) T := by
            subst e; exact .elimB (List.mem_map_of_mem (List.mem_of_getElem? ba))
          refine (ev hg (.single (.inr child))).bind fun f n e' => ?_
          obtain ⟨hf,s⟩ := (sound N n).1 g hg b f e'
          have l : (xs.zip bits).map (fun x => term N x.1) = xs.map (term N) := by
            rw [show (fun x : Val × Bool => term N x.1) = term N ∘ Prod.fst from rfl,← List.map_map,
              List.map_fst_zip (by omega)]
          refine feedEnds (N := N) (T := T) (key := k) (p := p) (m := run (scope N g) m) (bs := bs.map (run (scope N g)))
            (fun n => callGood (sound N n).1) (fun n => (sound N n).2 g hg k p m bs) ap
            (fun x hx u => (ih _ u).2 _ _ _ _ _ _ _ hg hx rfl)
            _ f (fun x m => fineMem hx _ (List.of_mem_zip m).1) hf ?_
          rw [l,List.map_snd_zip (by omega)]
          refine (Upto.apps s _).under (reduct ?_)
          subst e
          simp only [term,termsMap]
          exact .iota (by simp [ba]) pa (by simpa using len)
        · exact .of
      | _ => simp only [Val.dispatch,Val.dispatchLayer]; exact .of
    refine ⟨?_,dis⟩
    intro N g t hg e
    apply Ends.succ
    have part : ∀ {s}, Child (run (scope N g) s) T → Ends fun n => eval n g s := fun c => ev hg (.single (.inr c))
    cases t with
    | var | global | univ | lam | pi | sigma => simp only [eval,Val.evalLayer]; exact .of
    | fam k xs =>
      simp only [eval,Val.evalLayer]; rw [runFam] at e; subst e
      exact (mapEnds xs fun x m => part (.fam (List.mem_map_of_mem m))).bind fun _ _ _ => .of
    | intro k j xs =>
      simp only [eval,Val.evalLayer]; rw [runIntro] at e; subst e
      exact (mapEnds xs fun x m => part (.intro (List.mem_map_of_mem m))).bind fun _ _ _ => .of
    | pack s x y =>
      simp only [eval,Val.evalLayer]; rw [runPack] at e; subst e
      exact (part .packS).bind fun _ _ _ => (part .packL).bind fun _ _ _ =>
        (part .packR).bind fun _ _ _ => .of
    | app f x =>
      simp only [eval,Val.evalLayer]; rw [runApp] at e; subst e
      refine (part .appL).bind fun f' n p => (part .appR).bind fun x' m q => ?_
      obtain ⟨hf,s⟩ := (sound N n).1 g hg _ _ p
      obtain ⟨hx,r⟩ := (sound N m).1 g hg _ _ q
      cases f' with
      | fn g' k b a t =>
        simp only [call]
        simp only [Fine] at hf
        refine ev (N := N) (by simp only [FineAll]; exact ⟨hx,hf⟩) ((Upto.star (starApp s r)).over (reduct ?_))
        rw [scopePush,← beta]
        simp only [term,runLam]
        exact .beta
      | _ => exact .of
    | split x m t =>
      simp only [eval,Val.evalLayer]; rw [runSplit] at e; subst e
      refine (part .splitX).bind fun w n p => ?_
      obtain ⟨hw,s⟩ := (sound N n).1 g hg _ _ p
      cases w with
      | pair a x' y' =>
        simp only [Fine] at hw
        refine ev (N := N) (by simp only [FineAll]; exact ⟨hw.2.2,hw.2.1,hg⟩)
          ((Upto.star (starSplit s .refl .refl)).over (reduct ?_))
        rw [scopePush,scopePush,← two]
        simp only [term]
        exact .pair
      | _ => exact .of
    | elim k p m bs x =>
      simp only [eval,Val.evalLayer]; rw [runElim] at e
      refine (part (e ▸ .elimX)).bind fun w n q => ?_
      obtain ⟨hw,s⟩ := (sound N n).1 g hg _ _ q
      have path : Star T (.elim k p (run (scope N g) m) (bs.map (run (scope N g))) (term N w)) :=
        e ▸ s.map (.elim k p _ _ ·) (fun r => .elim (.same _) (.same _) r)
      rcases Upto.star path with eq | u
      · exact dis N g k p m bs w hg hw eq
      · exact (ih _ u).2 _ _ _ _ _ _ _ hg hw rfl

/-! ### Reading the result -/

theorem readEnds {T} (acc : Acc Under T) : ∀ d v, Fine d v → term d v = T →
    Ends fun n => readback n d v := by
  induction acc with
  | intro T h ih =>
    intro d v fv e
    have go : ∀ {d v}, Fine d v → Child (term d v) T → Ends fun n => readback n d v :=
      fun f c => ih _ (.single (.inr c)) _ _ f rfl
    have run' : ∀ {d g t}, FineAll d g → Child (run (scope d g) t) T →
        Ends fun n => eval n g t >>= readback n d := by
      intro d g t hg c
      refine ((evalEnds (h _ (.single (.inr c)))).1 d g t hg rfl).bind fun w n e => ?_
      obtain ⟨hw,s⟩ := (sound d n).1 g hg _ _ e
      exact ih _ ((Upto.star s).under (.single (.inr c))) _ _ hw rfl
    have under : ∀ {g t}, FineAll d g → Child (run (up (scope d g)) t) T →
        Ends fun n => eval n (.level d::g) t >>= readback n (d+1) := by
      intro g t hg c
      obtain ⟨a,b⟩ := open_ d hg
      exact run' a (b ▸ c)
    apply Ends.succ
    subst e
    cases v with
    | free | level | global | univ => simp only [readback,Val.readLayer]; exact .of
    | fn g k b a t =>
      simp only [Fine] at fv
      simp only [term,runLam] at run' under
      simp only [readback,Val.readLayer]
      exact (run' fv .lamL).bind fun _ _ _ => (under fv .lamR).bind fun _ _ _ => .of
    | pi g k b a t =>
      simp only [Fine] at fv
      simp only [term,runPi] at run' under
      simp only [readback,Val.readLayer]
      exact (run' fv .piL).bind fun _ _ _ => (under fv .piR).bind fun _ _ _ => .of
    | sigma g k b a t =>
      simp only [Fine] at fv
      simp only [term,runSigma] at run' under
      simp only [readback,Val.readLayer]
      exact (run' fv .sigmaL).bind fun _ _ _ => (under fv .sigmaR).bind fun _ _ _ => .of
    | fam k xs =>
      simp only [Fine] at fv
      simp only [term,termsMap] at go
      simp only [readback,Val.readLayer]
      exact (mapEnds xs fun x m => go (fineMem fv x m) (.fam (List.mem_map_of_mem m))).bind fun _ _ _ => .of
    | node k j xs =>
      simp only [Fine] at fv
      simp only [term,termsMap] at go
      simp only [readback,Val.readLayer]
      exact (mapEnds xs fun x m => go (fineMem fv x m) (.intro (List.mem_map_of_mem m))).bind fun _ _ _ => .of
    | pair s x y =>
      simp only [Fine] at fv
      simp only [term] at go
      simp only [readback,Val.readLayer]
      exact (go fv.1 .packS).bind fun _ _ _ => (go fv.2.1 .packL).bind fun _ _ _ =>
        (go fv.2.2 .packR).bind fun _ _ _ => .of
    | app f x =>
      simp only [Fine] at fv
      simp only [term] at go
      simp only [readback,Val.readLayer]
      exact (go fv.1 .appL).bind fun _ _ _ => (go fv.2.1 .appR).bind fun _ _ _ => .of
    | split x g m t =>
      simp only [Fine] at fv
      simp only [term] at go run' under
      simp only [readback,Val.readLayer]
      obtain ⟨o,o'⟩ := open_ d fv.2.1
      obtain ⟨q,q'⟩ := open_ (d+1) o
      refine (go fv.1 .splitX).bind fun x' _ _ => (under fv.2.1 .splitM).bind fun m' _ _ => ?_
      have last := run' q (t := t) (by rw [q',o']; exact .splitT)
      obtain ⟨n,v,last⟩ := last
      refine ⟨n,.split x' m' v,fun l le => ?_⟩
      have := last l le
      simp only [bindOK] at this
      obtain ⟨_,a,b⟩ := this
      simp only [a,b,Bind.bind,Except.bind]
      rfl
    | elim g k p m bs x =>
      simp only [Fine] at fv
      simp only [term] at go run'
      simp only [readback,Val.readLayer]
      exact (run' fv.2.1 .elimM).bind fun _ _ _ =>
        (mapEnds bs fun b m => run' fv.2.1 (.elimB (List.mem_map_of_mem m))).bind fun _ _ _ =>
        (go fv.1 .elimX).bind fun _ _ _ => .of

/-- `computeAt` answers on every strongly normalizing term. -/
theorem ends {t} (sn : SN t) : Ends fun n => computeAt n t := by
  have acc := sn.below.transGen
  refine ((evalEnds acc).1 0 [] t trivial (by rw [scopeNil]; rfl)).bind fun v n e => ?_
  obtain ⟨hv,s⟩ := (sound 0 n).1 [] trivial t v e
  rw [scopeNil] at s
  exact readEnds (sn.reds s.reds).below.transGen 0 v hv rfl

#print axioms ends
end Yuta.Metatheory.Compute

theorem Yuta.Metatheory.SN.halts {t} (h : Yuta.Metatheory.SN t) : Yuta.Metatheory.Halts t := by
  obtain ⟨n,u,e⟩ := Yuta.Metatheory.Compute.ends h
  exact ⟨n,u,e n (Nat.le_refl _)⟩
#print axioms Yuta.Metatheory.SN.halts
