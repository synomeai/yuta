import Yuta.Surface.Optimize

/-! Source-level calculation. The kernel already has one head operation for
beta, pair and recursive iota. Its contextual closure suffices for finite
unfolding. To remove an unbounded intermediate, prove a law for one row
and use induction on the children requested by the *resulting* fold. -/
namespace AutoRegion.SourceRule
open Yuta.Term Yuta.Metatheory

-- Includes compositions of eliminators and application at either side.
def Context (K : Expr → Expr) := ∀ {x y}, Par x y → Par (K x) (K y)

theorem Context.comp {K L} (k : Context K) (l : Context L) : Context (K ∘ L) :=
  fun h => k (l h)
theorem Context.fn (x) : Context (.app · x) := fun h => .app h (.same _)
theorem Context.arg (f) : Context (.app f ·) := fun h => .app (.same _) h
theorem Context.split (m b) : Context (.split · m b) := fun h => .split h (.same _) (.same _)
theorem Context.elim (key p m bs) : Context (.elim key p m bs ·) :=
  fun h => .elim (.same _) (.same _) h
theorem Context.inst (xs) : Context (Yuta.Term.subst xs) := by
  rw [← runPlug]
  exact fun h => h.sub (fun _ => .same _)

theorem calculate {K t u} (ctx : Context K) (eq : step t = some u) : Par (K t) (K u) :=
  ctx (headPar eq)

-- Type the entire surrounding expression, not just the redex. In particular,
-- its dependent result type need not be constant in the scrutinee.
theorem contract {d g t u T K} (sig : Yuta.Typing.Tidy d)
    (typed : Yuta.Typing.Types d g (K t) T) (ctx : Context K) (eq : step t = some u) :
    Par (K t) (K u) ∧ Yuta.Typing.Types d g (K u) T :=
  ⟨calculate ctx eq,Yuta.Typing.parallelType sig typed (calculate ctx eq)⟩

-- Beta and pair use exactly the same theorem (both steps are definitional).
example {d g k b a t x T K} (sig : Yuta.Typing.Tidy d)
    (typed : Yuta.Typing.Types d g (K (.app (.lam k b a t) x)) T) (ctx : Context K) :
    Yuta.Typing.Types d g (K (Yuta.Term.subst [x] t)) T := (contract sig typed ctx rfl).2

example {d g s x y m b T K} (sig : Yuta.Typing.Tidy d)
    (typed : Yuta.Typing.Types d g (K (.split (.pack s x y) m b)) T) (ctx : Context K) :
    Yuta.Typing.Types d g (K (Yuta.Term.subst [y,x] b)) T := (contract sig typed ctx rfl).2

-- The same expansion as Yuta.Metatheory.inputs, with a postcomposition on child results.
-- When the child operation is just the original eliminator this is definitionally inputs.
def arguments (child : Expr → Expr) (fields : List (Expr × Bool)) :=
  fields.flatMap fun (x,r) => if r then [x,child x] else [x]

theorem row {d g key p m bs j xs a bits T K} (sig : Yuta.Typing.Tidy d)
    (typed : Yuta.Typing.Types d g (K (.elim key p m bs (.intro key j xs))) T)
    (ctx : Context K) (arm : bs[j]? = some a) (route : p[j]? = some bits)
    (width : bits.length = xs.length) :
    Yuta.Typing.Types d g (K (apps a (arguments (.elim key p m bs ·) (xs.zip bits)))) T :=
  (contract sig typed ctx (dispatch arm route width)).2

theorem applications {f g : Expr → Expr} {fields : List (Expr × Bool)}
    (same : ∀ x, (x,true) ∈ fields → Join (f x) (g x)) {a b} (head : Join a b) :
    Join (apps a (arguments f fields)) (apps b (arguments g fields)) := by
  induction fields generalizing a b with
  | nil => exact head
  | cons z zs ih =>
    obtain ⟨x,r⟩ := z
    have tail := fun y (h : (y,true) ∈ zs) => same y (List.mem_cons_of_mem _ h)
    cases r with
    | false => exact ih tail (head.app (.refl x))
    | true => exact ih tail ((head.app (.refl x)).app (same x (by simp)))

-- Only the indicated recursive positions must be constructor trees. All
-- other fields may be arbitrary open terms, including dependent indices.
inductive Tree (key : String) (q : Routes) : Expr → Prop where
  | node {j xs bits} : q[j]? = some bits → bits.length = xs.length →
      (∀ x, (x,true) ∈ xs.zip bits → Tree key q x) → Tree key q (.intro key j xs)

-- A local obligation on the two selected arms. It does not assume equality
-- of the old and new recursions, even for a single child.
def Commutes (K : Expr → Expr) (key : String)
    (p : Routes) (m : Expr) (bs : List Expr) (q : Routes) (cs : List Expr) :=
  ∀ (j : Nat) (xs : List Expr) (bits : List Bool), q[j]? = some bits → bits.length = xs.length →
    ∃ row a b, p[j]? = some row ∧ row.length = xs.length ∧ bs[j]? = some a ∧ cs[j]? = some b ∧
      Join (K (apps a (inputs key p m bs xs row)))
        (apps b (arguments (fun x => K (.elim key p m bs x)) (xs.zip bits)))

theorem fusion {K key p m bs q n cs t} (ctx : Context K)
    (law : Commutes K key p m bs q cs) (tree : Tree key q t) :
    Join (K (.elim key p m bs t)) (.elim key q n cs t) := by
  induction tree with
  | @node j xs bits route width _ ih =>
    obtain ⟨_,_,b,r,w,arm,other,layer⟩ := law j xs bits route width
    have left := calculate ctx (dispatch (id := key) (m := m) arm r w)
    have right := headPar (dispatch (id := key) (m := n) other route width)
    exact left.join.trans (layer.trans ((applications (g := fun x => .elim key q n cs x)
      ih (.refl b)).trans right.join.symm))

theorem answers {s t a b i j} (same : Join s t)
    (h : computeAt i s = .ok a) (k : computeAt j t = .ok b) : a = b :=
  Compute.unique ((Compute.star h).join.symm.trans (same.trans (Compute.star k).join))
    (Compute.correct h).2 (Compute.correct k).2

#print axioms contract
#print axioms row
#print axioms fusion
#print axioms answers

-- A two-child example with real beta/iota reductions. The producer mirrors
-- a tree, as does the consumer. Fusion produces one order-preserving fold.
namespace Binary
def routes : Routes := [[],[true,true]]
def fork (k : String) (x y : Expr) := Expr.intro k 1 [x,y]
def bind (k : String) (b : Expr) := Expr.lam .once (.pass .reuse) (.fam k []) b
def arm (k : String) (flip : Bool) :=
  bind k (bind k (bind k (bind k
    (if flip then fork k (.var 0) (.var 2) else fork k (.var 2) (.var 0)))))
def branches (k : String) (flip : Bool) := [Expr.intro k 0 [],arm k flip]
def fold (k : String) (flip : Bool) :=
  Expr.elim k routes (.lam .many .index (.fam k []) (.fam k [])) (branches k flip)

theorem applyOne (s : Yuta.Metatheory.Sub) (k : String) (t x : Expr) (xs : List Expr) :
    Par (apps (run s (bind k t)) (x::xs)) (apps (run (Yuta.Metatheory.Sub.put s x) t) xs) := by
  rw [bind,runLam,← Compute.beta]
  exact Red.beta.par.spine (.same xs)

theorem applyArm (k : String) (flip : Bool) (x a y b : Expr) :
    Star (apps (arm k flip) [x,a,y,b]) (if flip then fork k b a else fork k a b) := by
  have eq : run (plug []) (arm k flip) = arm k flip := by rw [runPlug,runEmpty]; rfl
  rw [← eq,arm]
  refine .cons (applyOne ..) (.cons (applyOne ..) (.cons (applyOne ..) (.cons (applyOne ..) ?_)))
  cases flip <;> simp [fork,Yuta.Metatheory.Sub.put] <;> exact .refl

theorem mirror (k : String) : Commutes (fold k true) k routes
    (.lam .many .index (.fam k []) (.fam k [])) (branches k true) routes (branches k false) := by
  intro j xs bits h len
  match j with
  | 0 =>
    simp [routes] at h; subst bits
    have := List.eq_nil_of_length_eq_zero len.symm; subst xs
    refine ⟨[],.intro k 0 [],.intro k 0 [],rfl,rfl,rfl,rfl,?_⟩
    exact (Red.iota (j := 0) (bits := []) (xs := []) (key := k)
      (b := .intro k 0 []) (p := routes) (bs := branches k true) rfl rfl rfl).par.join
  | 1 =>
    simp [routes] at h; subst bits
    match xs with
    | [x,y] =>
      refine ⟨[true,true],arm k true,arm k false,rfl,rfl,rfl,rfl,?_⟩
      let F := fold k true
      have pass := applyArm k true x (F x) y (F y)
      have next := pass.join.map F (Context.elim _ _ _ _)
      have split : Join (F (fork k (F y) (F x)))
          (apps (arm k true) [F y,F (F y),F x,F (F x)]) :=
        (Red.iota (j := 1) (bits := [true,true]) (xs := [F y,F x]) (key := k)
          (b := arm k true) (p := routes) (bs := branches k true) rfl rfl rfl).par.join
      exact next.trans (split.trans ((applyArm k true (F y) (F (F y)) (F x) (F (F x))).join.trans
        (applyArm k false x (F (F x)) y (F (F y))).join.symm))
    | [] | [_] | _::_::_::_ => simp at len
  | _+2 => simp [routes] at h

theorem twice {k t} (h : Tree k routes t) :
    Join (fold k true (fold k true t)) (fold k false t) :=
  fusion (Context.elim _ _ _ _) (mirror k) h

theorem cancel {k t} (h : Tree k routes t) : Join (fold k true (fold k true t)) t := by
  refine (twice h).trans ?_
  induction h with
  | @node j xs bits route len _ ih =>
    match j with
    | 0 =>
      simp [routes] at route; subst bits
      have := List.eq_nil_of_length_eq_zero len.symm; subst xs
      exact (Red.iota (j := 0) (bits := []) (xs := []) (key := k)
        (b := .intro k 0 []) (p := routes) (bs := branches k false) rfl rfl rfl).par.join
    | 1 =>
      simp [routes] at route; subst bits
      match xs with
      | [x,y] =>
        let F := fold k false
        have step : Join (F (fork k x y)) (apps (arm k false) [x,F x,y,F y]) :=
          (Red.iota (j := 1) (bits := [true,true]) (xs := [x,y]) (key := k)
            (b := arm k false) (p := routes) (bs := branches k false) rfl rfl rfl).par.join
        refine step.trans ((applyArm k false x (F x) y (F y)).join.trans ?_)
        exact ((ih x (by simp)).map (fun u => fork k u (F y))
          (fun p => .intro (.cons p (.same _)))).trans
          ((ih y (by simp)).map (fork k x) (fun p => .intro (.cons (.same _) (.cons p .nil))))
      | [] | [_] | _::_::_::_ => simp at len
    | _+2 => simp [routes] at route

-- Structural induction is essential. With a neutral input both terms
-- are already normal, and no sequence of the kernel's reductions joins them.
theorem openCounterexample (k : String) :
    ¬ Join (fold k true (fold k true (.var 0))) (.var 0) := by
  intro h
  have bad := Compute.unique h
    (by simp [Compute.settled,fold,branches,arm,bind,fork,step])
    (by simp [Compute.settled])
  contradiction

#print axioms openCounterexample
#print axioms cancel
end Binary
end AutoRegion.SourceRule
