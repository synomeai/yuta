import Yuta.Kernel.UseSplit
import Yuta.Surface.Interpolation
open Yuta.Term Yuta.Metatheory Expr Yuta.Admission Yuta.Admission.Interpolation Yuta.Typing

/-! Canonical forms in a context containing an abstract argument.
The method of Param.valueOr extends to a variable whose type cannot
reduce to a type former, and a predicate variable returning a universe. -/
namespace Yuta.Admission.Free
open Yuta.Metatheory.Compute (settled headSettled)
open Yuta.Metatheory.Canonical (Join.head)
variable {d : Sig} {g : Ctx} {t a b : Expr} {l : Nat}

theorem apart {x u : Expr} {k} (p : Join (app (var 1) x) u)
    (h : Canonical.head u = some k) : False := by
  obtain ⟨_,s,r⟩ := p
  obtain ⟨ys,e,m⟩ := Many.starVars (xs := [x]) (n := 1) s
  have z := Canonical.Star.head r h
  rw [e] at z
  cases m with
  | cons _ tail => cases tail; contradiction

inductive Shape (d : Sig) (g : Ctx) (a : Expr) : Expr → Prop
  | value : Join (univ i) a → Shape d g a z
  | arg : (∀ {u k}, Join a u → Canonical.head u = some k → False) → Shape d g a (var 0)
  | pred : Join (predTy i) a → Shape d g a (var 1)
  | fn : Join (pi k m A B) a → Shape d g a (lam k m A body)
  | pair : Join (sigma m n A B) a → Shape d g a (pack S x y)
  | data : d.find key = some f → f.shape.rows[j]? = some row →
      Insts d g [] (row.fields.map (Field.binding key)) xs →
      Join (fam key ix) a → Shape d g a (intro key j xs)

def frame2 (l : Nat) (A : Expr) : Ctx :=
  [⟨lin,app (var 0) A⟩,Binder.index (predTy l)]

theorem normal (closed : d.holes = []) (j : Types d g t a)
    (n : settled t = true)
    (e : ∀ i z, g[i]? = some z → ∀ u, Join (lift (i+1) z.ty) u → Shape d g u (var i)) :
    ∀ u, Join a u → Shape d g u t := by
  induction j using Types.induct (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
  | @var _ i b h =>
    exact e i b h
  | global h => simp [Selected,Sig.hole?,closed] at h
  | univ | pi | sigma | fam => exact fun _ h => .value h
  | lam => exact fun _ h => .fn h
  | pack _ v _ => exact fun _ h => .pair (v.symm.trans h)
  | intro f r i => exact fun _ h => .data f r i h
  | conv _ v ih => exact fun u h => ih n e u (v.trans h)
  | @app _ _ _ _ _ _ _ x _ v _ ih =>
    have stuck := headSettled _ n
    simp only [settled,Bool.and_eq_true] at n
    cases ih n.1.2 e _ v with
    | fn => simp [Yuta.Term.step] at stuck
    | pred h =>
      obtain ⟨_,_,_,q⟩ := h.pi
      intro _ p
      have r := q.plugBoth [x]
      rw [← runPlug,runUniv,runPlug] at r
      exact .value (r.trans p)
    | arg h => exact (h (.refl _) rfl).elim
    | value h | pair h | data _ _ _ h => cases Join.head h rfl rfl
  | split _ v _ _ ih =>
    have stuck := headSettled _ n
    simp only [settled,Bool.and_eq_true] at n
    cases ih n.1.1.2 e _ v with
    | pair => simp [Yuta.Term.step] at stuck
    | arg h => exact (h (.refl _) rfl).elim
    | value h | fn h | pred h | data _ _ _ h => cases Join.head h rfl rfl
  | elim found routes arms _ v _ _ _ ms ih _ _ =>
    have stuck := headSettled _ n
    simp only [settled,Bool.and_eq_true] at n
    cases ih n.2 e _ v with
    | data f tag args h =>
      cases Join.head h rfl rfl
      cases found.symm.trans f
      exact absurd stuck (fires routes arms ms tag args)
    | arg h => exact (h (.refl _) rfl).elim
    | value h | fn h | pred h | pair h => cases Join.head h rfl rfl
  | _ => trivial

theorem onlyArg (closed : d.holes = []) (j : Types d (frame2 l a) t (app (var 1) b))
    (n : settled t = true) : t = var 0 := by
  refine (show ∀ z, Shape d (frame2 l a) (app (var 1) b) z → z = var 0 from ?_) t
    (normal closed j n ?_ _ (.refl _))
  rotate_left
  · intro i z h u p
    match i with
    | 0 =>
      simp [frame2] at h
      subst z
      have q : Join (app (var 1) (lift 1 a)) u := by simpa [lift,mapVars] using p
      exact .arg (fun r => apart (q.trans r))
    | 1 =>
      simp [frame2] at h
      subst z
      exact .pred (i := l) (by simpa [predTy,Binder.index,lift,mapVars] using p)
    | i+2 => simp [frame2] at h
  intro z hz
  cases hz with
  | arg => rfl
  | value h | pred h | fn h | pair h | data _ _ _ h => exact (apart h.symm rfl).elim

private theorem ap {f x A B : Expr} {k m}
    (j : Types d g f (pi k m A B)) (h : Types d g x A) :
    Types d g (app f x) (subst [x] B) :=
  .app j (.refl _) (.cons (by rw [runEmpty]; exact h) .nil)

theorem call {p : Expr} (j : Types d g p (eqAt l a b))
    (v : Types d g (var 1) (predTy l)) (x : Types d g (var 0) (app (var 1) a)) :
    Types d g (app (app p (var 1)) (var 0)) (app (var 1) b) := by
  have sub (z : Expr) : run (plug [var 1]) (testAt z) = app (var 1) z := by
    rw [testAt,runApp,runVar,runPlug,dropOne]
    rfl
  unfold eqAt at j
  have f := ap j v
  have rl : run (up (plug [var 1])) (lift 1 (testAt b)) = lift 1 (app (var 1) b) :=
    (runLift _ 1 _).trans (congrArg (lift 1) (sub b))
  rw [← runPlug,runPi,sub,rl] at f
  have y := ap f x
  rw [dropOne] at y
  exact y

theorem generic (D : Declared d) (closed : d.holes = []) (A : Types d [] a (univ l))
    (p : Types d [] t (eqAt l a b)) :
    Star (app (app (lift 2 t) (var 1)) (var 0)) (var 0) ∧ Join a b := by
  let B := Binder.index (predTy l)
  let C : Binder := ⟨lin,testAt a⟩
  have P : Types d [] (predTy l) (univ (l+1)) := by
    simpa [predTy] using (Yuta.Typing.Derivation.pi (g := []) (d := d) (k := .many) (b := .index)
      (l := l+1) (r := l+1) .univ .univ)
  have V : Types d [B] (var 0) (predTy l) := by
    simpa [B,Binder.index,lift,mapVars,predTy] using
      (Yuta.Typing.Derivation.var (d := d) (g := [B]) (i := 0) (b := B) rfl)
  have X := weaken D.tidy A B
  rw [← runShift,runUniv,runShift] at X
  have W : Types d [B] (testAt a) (univ l) := by
    simpa [testAt,← runPlug] using ap (B := univ l) V X
  have formed : Yuta.Typing.Formed d [C,B] := .cons (.cons .nil P) W
  have V' : Types d [C,B] (var 1) (predTy l) := by
    simpa [lift,mapVars,predTy] using weaken D.tidy V C
  have X' : Types d [C,B] (var 0) (app (var 1) (lift 2 a)) := by
    have w := Yuta.Typing.Derivation.var (resolve := Yuta.Typing.Selected) (conversion := true) (d := d) (g := [C,B]) (i := 0) (b := C) rfl
    change Types _ _ _ (lift 1 (app (var 0) (lift 1 a))) at w
    rw [← runShift 1,runApp,runVar,runShift,lift_add] at w
    exact w
  have p' := weaken D.tidy (weaken D.tidy p B) C
  rw [lift_add,lift_add,← runShift,runEqAt,runShift] at p'
  have r := call p' V' X'
  obtain ⟨path,n⟩ := Yuta.Decision.Total.reaches (strong D formed r)
  have e := onlyArg (l := l) (a := lift 1 a) closed (multiType D.tidy r path) n
  rw [e] at path
  have join := typeUnique X' (multiType D.tidy r path)
  have m := (Many.Join.vars (n := 1) (k := 1) (xs := [lift 2 a]) (ys := [lift 2 b]) join).2
  have q := (Many.meetAt m (i := 0) (x := lift 2 a) (y := lift 2 b) rfl rfl).plugBoth [var 0,var 1]
  have drop (z : Expr) : subst [var 0,var 1] (lift 2 z) = z := by
    simpa using dropPrefix [var 0,var 1] [] z
  rw [drop,drop] at q
  exact ⟨path,q⟩

private theorem instantiateArg {p : Expr}
    (path : Star (app (app (lift 2 p) (var 1)) (var 0)) (var 0)) (P x : Expr) :
    Star (app (app p P) x) x := by
  have h := path.map (run (plug [x,P])) (fun r =>
    r.sub (fun _ => Par.same _))
  have drop : run (plug [x,P]) (lift 2 p) = p := by
    rw [runPlug]; simpa using dropPrefix [x,P] [] p
  rw [runApp,runApp,drop,runVar,runVar] at h
  exact h

theorem erase (D : Declared d) (closed : d.holes = []) (A : Types d [] a (univ l))
    (p : Types d [] t (eqAt l a b)) (P x : Expr) :
    Star (app (app t P) x) x := by
  exact instantiateArg (generic D closed A p).1 P x


theorem eraseMove (D : Declared d) (closed : d.holes = []) (A : Types d [] a (univ l))
    (p : Types d [] t (eqAt l a b)) (x : Expr) :
    Star (move l t x) x := erase D closed A p (ident l) x


theorem closedInstance (D : Declared d) (cl : d.holes = []) {s : Sub} (mu : Maps d s g [])
    (A : Types d g a (univ l)) (p : Types d g t (eqAt l a b)) (x : Expr) :
    Star (run s (move l t x)) (run s x) ∧ Join (run s a) (run s b) := by
  have h := substitution D.tidy A mu
  rw [runUniv] at h
  have j := substitution D.tidy p mu
  rw [runEqAt] at j
  simp only [move,ident,runApp,runLam,runUniv,runVar]
  exact ⟨eraseMove D cl h j _,(generic D cl h j).2⟩

theorem sameNF (D : Declared d) (cl : d.holes = [])
    (A : Types d [] a (univ l)) (p : Types d [] t (eqAt l a b))
    {x} (j : Types d [] x a) :
    Yuta.Decision.Total.nf (move l t x) (strong D .nil (moveTyped p j)) =
    Yuta.Decision.Total.nf x (strong D .nil j) := by
  obtain ⟨r,n⟩ := Yuta.Decision.Total.reaches (strong D .nil (moveTyped p j))
  obtain ⟨q,k⟩ := Yuta.Decision.Total.reaches (strong D .nil j)
  obtain ⟨_,s,w⟩ := confluence r ((eraseMove D cl A p x).trans q)
  exact (Compute.starSettled s n).trans (Compute.starSettled w k).symm

theorem eraseSafe {D : Fams} {xs : List Yuta.Admission.Item} {y B u x}
    (T : Tabled D) (built : Built D xs) (j : TermOK D (scope xs) y B u)
    (A : Types D.sig [] a (univ l)) (p : Types D.sig [] t (eqAt l a b))
    (placed : (scope xs).at_ y = move l t x) :
    Types D.sig (scope xs).ctx x ((scope xs).at_ B) ∧ Shown D (scope xs).ctx x ∧
    ∃ w, Spends (flat D.sig) (scope xs).ctx x w ∧ Budget (Yuta.Typing.frame D.sig (scope xs).ctx) w :=
  Built.safe T.table.2 built j (by rw [placed]; exact eraseMove T.table.1 T.table.2.closed A p x)

theorem openCounterexample (d : Sig) : ∃ (g : Ctx) (e : Expr),
    Types d g e (eqAt 2 (univ 1) (univ 1)) ∧ ¬ Join (move 2 e (univ 0)) (univ 0) := by
  let h : Binder := ⟨lin,eqAt 2 (univ 1) (univ 1)⟩
  refine ⟨[h],var 0,?_,opaqueWitness⟩
  have j := Yuta.Typing.Derivation.var (resolve := Yuta.Typing.Selected) (conversion := true) (d := d) (g := [h]) (i := 0) (b := h) rfl
  change Types _ _ _ (lift 1 (eqAt 2 (univ 1) (univ 1))) at j
  rw [← runShift,runEqAt,runUniv] at j
  exact j


/-- The call modes and the argument mode do not affect the result.
They still matter for admission and cannot be dropped from the input check. -/
def poly (k k' : YutaUsage.Calls) (m : YutaUsage.Grant) (l : Nat) :=
  pi k .index (univ l) (pi k' m (var 0) (var 1))

theorem polyErase (D : Declared d) (closed : d.holes = []) {k k' m}
    (j : Types d [] t (poly k k' m l)) (A x : Expr) :
    Star (app (app t A) x) x := by
  let B := Binder.index (univ l)
  let C : Binder := ⟨m,var 0⟩
  let G := [C,B]
  have v : Types d [B] (var 0) (univ l) := by
    simpa [B,Binder.index,lift,mapVars] using
      (Yuta.Typing.Derivation.var (d := d) (g := [B]) (i := 0) (b := B) rfl)
  have w : Yuta.Typing.Formed d G := .cons (.cons .nil (Yuta.Typing.Derivation.univ (l := l))) v
  have u : Types d G (var 1) (univ l) := by
    simpa [lift,mapVars,G] using weaken D.tidy v C
  have y : Types d G (var 0) (var 1) := by
    simpa [C,lift,mapVars] using (Yuta.Typing.Derivation.var (d := d) (g := G) (i := 0) (b := C) rfl)
  have p : Types d G (lift 2 t) (poly k k' m l) := by
    have h := weaken D.tidy (weaken D.tidy j B) C
    rw [lift_add,lift_add] at h
    simpa [G,lift,mapVars,poly] using h
  unfold poly at p
  have f := ap p u
  have f' : Types d G (app (lift 2 t) (var 1)) (pi k' m (var 1) (var 2)) := by
    simpa [subst,mapVars,lift] using f
  have r : Types d G (app (app (lift 2 t) (var 1)) (var 0)) (var 1) := by
    simpa [subst,mapVars,lift] using ap f' y
  obtain ⟨path,n⟩ := Yuta.Decision.Total.reaches (strong D w r)
  have apartV : ∀ {u h}, Join (var 1) u → Canonical.head u = some h → False := by
    rintro u h ⟨_,p,q⟩ hu
    have z := Canonical.Star.head q hu
    rw [starVar p] at z
    contradiction
  have vars : ∀ i z, G[i]? = some z → ∀ a, Join (lift (i+1) z.ty) a → Shape d G a (var i) := by
    intro i z h a q
    match i with
    | 0 =>
      simp [G] at h
      subst z
      have vq : Join (var 1) a := by simpa [C,lift,mapVars] using q
      exact .arg (fun r => apartV (vq.trans r))
    | 1 =>
      simp [G] at h
      subst z
      exact .value (i := l) (by simpa [B,Binder.index,lift,mapVars] using q)
    | i+2 => simp [G] at h
  have only : ∀ z, Shape d G (var 1) z → z = var 0 := by
    intro z h
    cases h with
    | arg => rfl
    | value h | pred h | fn h | pair h | data _ _ _ h => exact (apartV h.symm rfl).elim
  rw [only _ (normal closed (multiType D.tidy r path) n vars _ (.refl _))] at path
  exact instantiateArg path A x

theorem chargeMove {D : Fams} {S : Scope} {l i : Nat} {x a b : Expr} {u : Uses}
    (bound : i < S.names.length)
    (p : Types D.sig S.ctx (S.at_ (var i)) (eqAt l a b))
    (j : Admit D S true x u) :
    Admit D S true (move l (var i) x) (plus (delta i) u) := by
  have idOk : Admit D S false (ident l) (tail (delta 0)) := by
    exact .useLam (by intro h; contradiction) .useUniv (.useVar (by simp [Scope.bind])) (by simp [Accounting.closure,Demand.closure])
  have first := Yuta.Typing.Derivation.useApp (live := true) (f := var i) (k := .once) (b := .index)
    (a := predTy l) (e := pi .once lin (testAt a) (lift 1 (testAt b)))
    rfl p (.useVar bound) idOk (by intro h; contradiction)
  have it : Types D.sig S.ctx (S.at_ (ident l)) (predTy l) := by
    unfold ident
    rw [atLam]
    change Types _ _ (lam .many .index (univ l) (var 0)) _
    apply Yuta.Typing.Derivation.lam (l := l+1) .univ
    simpa [lift,mapVars,Binder.index] using (Yuta.Typing.Derivation.var (d := D.sig)
      (g := Binder.index (univ l)::S.ctx) (i := 0) (b := Binder.index (univ l)) rfl)
  have f : Types D.sig S.ctx (S.at_ (app (var i) (ident l)))
      (subst [S.at_ (ident l)] (pi .once lin (testAt a) (lift 1 (testAt b)))) := by
    rw [atApp (by rfl)]
    exact .app p (.refl _) (.cons (by rw [runEmpty]; exact it) .nil)
  rw [← runPlug,runPi] at f
  have r := Yuta.Typing.Derivation.useApp (b := lin) (f := app (var i) (ident l)) rfl f first j (by intro h; contradiction)
  have h : plus (plus (delta i) (times (0 : YutaUsage.D) (tail (delta 0)))) (times 1 u) =
      plus (delta i) u := by
    funext k
    simp only [plus,times,YutaUsage.Rig.zm,YutaUsage.Rig.om]
    rw [YutaUsage.Rig.ac (delta i k),YutaUsage.Rig.za]
  rw [← h]
  exact r

theorem noRepeat {D : Fams} {S : Scope} {i l : Nat} {a b x : Expr} {u : Uses}
    (ok : Ready D.sig) (n : Yuta.Admission.Known D S)
    (bound : i < S.names.length)
    (p : Types D.sig S.ctx (S.at_ (var i)) (eqAt l a b))
    (j : Admit D S true x u) {ty : Expr}
    (linear : S.frame[i]? = some ⟨lin,ty⟩) (A : Expr) :
    ¬ ∃ w, TermOK D S (move l (var i) (move l (var i) x)) A w := by
  intro ⟨w,h⟩
  have two := chargeMove bound p (chargeMove bound p j)
  have e := (sharedWalk ok n _).usage_unique ⟨_,h.typed⟩ h.admit two
  have one : (w i).get 1 = .once := by rw [(h.budget i _ linear).exact rfl]; rfl
  have rest := (lastOfOnce one).residual e
  exact YutaUsage.Q.nonzero (YutaUsage.Q.le_add ((delta i i).get 1) ((u i).get 1))
    (by simp [delta]) rest

theorem many {d : Sig} {g t a} (j : Types d g t a)
    (s r : Sub) (h : ∀ i, i < g.length → Star (s i) (r i)) :
    Star (run s t) (run r t) := by
  let stage := fun n i => if i < n then r i else s i
  have step : ∀ n, n ≤ g.length → Star (run s t) (run (stage n) t) := by
    intro n
    induction n with
    | zero => intro; simp [stage]; exact .refl
    | succ n ih =>
      intro hn
      let put := fun (x : Expr) i => if i = n then x else stage n i
      have q := (h n hn).map (fun x => run (put x) t) (by
        intro u v p
        apply (Par.same t).sub
        intro i
        unfold put
        split
        · exact p
        · exact Par.same _)
      have l : put (s n) = stage n := by funext i; by_cases e : i = n <;> simp [put,e,stage]
      have b : put (r n) = stage (n+1) := by
        funext i
        by_cases e : i = n
        · simp [put,e,stage]
        · have eq : i < n+1 ↔ i < n := by omega
          simp [put,e,stage,eq]
      rw [l,b] at q
      exact (ih (by omega)).trans q
  have endEq : run (stage g.length) t = run r t :=
    Yuta.Typing.Types.agreeOn j fun i _ lt => by simp [stage,lt]
  rw [← endEq]
  exact step _ (Nat.le_refl _)

theorem whole {d : Sig} {g h t a} (ok : Tidy d)
    (j : Types d g t a) (k : TypeOf d g a) {s r : Sub}
    (ms : Maps d s g h) (steps : ∀ i, i < g.length → Star (s i) (r i)) :
    Star (run s t) (run r t) ∧ Star (run s a) (run r a) ∧
    Types d h (run r t) (run r a) := by
  have x := many j s r steps
  have y := many k.choose_spec s r steps
  exact ⟨x,y,(multiType ok (substitution ok j ms) x).conv y.join⟩

theorem manySafe {D : Fams} {xs : List Yuta.Admission.Item} {x A u} (T : Yuta.Admission.Table D)
    (built : Built D xs) (term : TermOK D (Yuta.Admission.scope xs) x A u)
    {d : Sig} {g t a} (j : Types d g t a) {s r : Sub}
    (link : (Yuta.Admission.scope xs).at_ x = run s t)
    (steps : ∀ i, i < g.length → Star (s i) (r i)) :
    Types D.sig (Yuta.Admission.scope xs).ctx (run r t) ((Yuta.Admission.scope xs).at_ A) ∧
    Shown D (Yuta.Admission.scope xs).ctx (run r t) ∧
    ∃ w, Spends (flat D.sig) (Yuta.Admission.scope xs).ctx (run r t) w ∧
      Budget (Yuta.Typing.frame D.sig (Yuta.Admission.scope xs).ctx) w :=
  Built.safe T built term (by rw [link]; exact many j s r steps)

end Yuta.Admission.Free
