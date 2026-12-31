import Yuta.Surface.Direct

/-! Ordered recursive premises of successful checks. Indices include the
scope. Split types are supplied by a certified selection. -/
namespace AutoRegion.PremiseFold
open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Typing
variable {D : Fams} {S : Scope}

def children : Expr → List Expr
  | .pi _ _ a e | .sigma _ _ a e | .lam _ _ a e => [a,e]
  | .app (.lam _ _ a e) x => [a,x,e]
  | .app f x => [f,x]
  | .pack a x y => [x,y,a]
  | .split x m t => [x,t,m]
  | .fam _ xs | .intro _ _ xs => xs
  | .elim _ _ m bs x => bs ++ [x,m]
  | _ => []

theorem smaller (t x : Expr) (h : x ∈ children t) : sizeOf x < sizeOf t := by
  cases t
  case' app f y => cases f
  all_goals simp [children] at h
  all_goals repeat' (refine Or.elim h ?_ ?_ <;> clear h <;> intro h)
  all_goals first | (subst x; simp_wf; omega) | (have := List.sizeOf_lt_of_mem h; simp_wf; omega)

def Valid (D : Fams) (t : Expr) : Prop :=
  ∃ S, Nonempty (Known D S) ∧ Yuta.Admission.Fine D S t

abbrev Node := Scope × Expr
structure PairInfo where
  left : Binder
  right : Binder

def PairInfo.ty (p : PairInfo) : Expr :=
  .sigma p.left.mode p.right.mode p.left.ty p.right.ty

def FitsSplit (D : Fams) (S : Scope) (x : Expr) (p : PairInfo) :=
  Types D.sig S.ctx (S.at_ x) p.ty ∧ TypeOf D.sig S.ctx p.ty

structure Selection (D : Fams) where
  pick : Scope → Expr → PairInfo
  good : ∀ S x m t, Yuta.Admission.Fine D S (.split x m t) → FitsSplit D S x (pick S x)

theorem selection_exists (D : Fams) : Nonempty (Selection D) := by
  classical
  have ex : ∀ S x, ∃ p, ∀ m t, Yuta.Admission.Fine D S (.split x m t) → FitsSplit D S x p := by
    intro S x
    by_cases h : ∃ m t, Yuta.Admission.Fine D S (.split x m t)
    · obtain ⟨_,_,_,_,_,a⟩ := h
      cases a with
      | useSplit j ty _ _ _ _ =>
        let mk := fun {b c A B} (_ : Types D.sig S.ctx (S.at_ x) (.sigma b c A B)) =>
          PairInfo.mk ⟨b,A⟩ ⟨c,B⟩
        exact ⟨mk j,fun _ _ _ => ⟨j,_,ty⟩⟩
    · exact ⟨⟨.index (.univ 0),.index (.univ 0)⟩,fun m t v => (h ⟨m,t,v⟩).elim⟩
  exact ⟨⟨fun S x => (ex S x).choose, fun S x => (ex S x).choose_spec⟩⟩

variable (s : Selection D)
def nextAt (pick : Scope → Expr → PairInfo) (S : Scope) : Expr → List Node
  | .pi _ b a e | .sigma b _ a e | .lam _ b a e => [(S,a),(S.bind ⟨b,S.at_ a⟩,e)]
  | .app (.lam _ b a e) x => [(S,a),(S,x),(S.put b (S.at_ x),e)]
  | .app f x => [(S,f),(S,x)]
  | .pack a x y => [(S,x),(S,y),(S,a)]
  | .split x m t =>
    let p := pick S x
    [(S,x),((S.bind p.left).bind p.right,t),(S.bind (.index p.ty),m)]
  | .fam _ xs | .intro _ _ xs => xs.map (Prod.mk S)
  | .elim _ _ m bs x => bs.map (Prod.mk S) ++ [(S,x),(S,m)]
  | _ => []

abbrev schedule (pick : Scope → Expr → PairInfo) (i : Node) := nextAt pick i.1 i.2
abbrev nextOf := schedule s.pick

theorem erase (pick : Scope → Expr → PairInfo) (i : Node) : (schedule pick i).map Prod.snd = children i.2 := by
  obtain ⟨S,t⟩ := i
  cases t
  case' app f x => cases f
  all_goals simp [schedule,nextAt,children,List.map_map,Function.comp_def]

theorem decrease (pick : Scope → Expr → PairInfo) (i j : Node) (h : j ∈ schedule pick i) : sizeOf j.2 < sizeOf i.2 :=
  smaller _ _ (erase pick i ▸ List.mem_map_of_mem (f := Prod.snd) h : j.2 ∈ children i.2)

def Judgment (D : Fams) (i : Node) := Nonempty (Known D i.1) ∧ Yuta.Admission.Fine D i.1 i.2

theorem liftChild (ok : Ready D.sig) (n : Known D S) (t : Expr)
    (h : Yuta.Admission.Fine D S t) : ∀ x ∈ nextAt s.pick S t, Judgment D x := by
  cases t with
  | pi =>
    obtain ⟨⟨ty,a⟩,_,e⟩ := finePi h
    exact List.forall_mem_cons.mpr ⟨⟨⟨n⟩,a⟩,by
      simp only [List.forall_mem_singleton]; exact ⟨⟨n.bind ok _ ty⟩,e⟩⟩
  | sigma =>
    obtain ⟨⟨ty,a⟩,_,e⟩ := fineSigma h
    simp only [nextAt,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨⟨⟨n⟩,a⟩,⟨⟨n.bind ok _ ty⟩,e⟩⟩
  | lam =>
    obtain ⟨⟨ty,a⟩,e⟩ := fineLam h
    simp only [nextAt,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨⟨⟨n⟩,a⟩,⟨⟨n.bind ok _ ty⟩,e⟩⟩
  | app f x =>
    cases f
    case lam =>
      obtain ⟨⟨ty,a⟩,⟨j,u⟩,e⟩ := fineRedex h
      simp only [nextAt,List.forall_mem_singleton,List.forall_mem_cons]
      exact ⟨⟨⟨n⟩,a⟩,⟨⟨n⟩,u⟩,⟨⟨n.put j ty⟩,e⟩⟩
    all_goals
      obtain ⟨a,b⟩ := fineApp rfl h
      simp only [nextAt,List.forall_mem_singleton,List.forall_mem_cons]
      exact ⟨⟨⟨n⟩,a⟩,⟨⟨n⟩,b⟩⟩
  | pack =>
    obtain ⟨⟨_,a⟩,x,y⟩ := finePack h
    simp only [nextAt,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨⟨⟨n⟩,x⟩,⟨⟨n⟩,y⟩,⟨⟨n⟩,a⟩⟩
  | split x m t =>
    obtain ⟨u,_,parts⟩ := fineSplit ok n.formed h
    obtain ⟨j,ty⟩ := s.good S x m t h
    unfold PairInfo.ty at j ty
    obtain ⟨⟨_,w⟩,e⟩ := parts j ty
    simp only [nextAt,List.forall_mem_singleton,List.forall_mem_cons]
    refine ⟨⟨⟨n⟩,u⟩,⟨?_,e⟩,⟨?_,w⟩⟩
    · exact ⟨n.bindPair ok ty⟩
    · exact ⟨n.bind ok (.index _) ty⟩
  | fam =>
    simp only [nextAt,List.forall_mem_map]
    exact fun x hx => ⟨⟨n⟩,fineFam h x hx⟩
  | intro =>
    simp only [nextAt,List.forall_mem_map]
    exact fun x hx => ⟨⟨n⟩,fineIntro h x hx⟩
  | elim =>
    obtain ⟨m,bs,x⟩ := fineElim h
    simp only [nextAt,List.forall_mem_map,List.forall_mem_append,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨fun b hb => ⟨⟨n⟩,bs b hb⟩,⟨⟨n⟩,x⟩,⟨⟨n⟩,m⟩⟩
  | _ => simp [nextAt]

theorem closed (ok : Ready D.sig) {t : Node} (v : Judgment D t) :
    ∀ x ∈ nextOf s t, Judgment D x := by
  obtain ⟨⟨n⟩,h⟩ := v
  exact liftChild s ok n t.2 h

/- One value per *position*. A rule receives no recursive callback. -/
variable {A B : Node → Type}
theorem map_build (f : ∀ x, A x → B x) (xs : List Node) (g : ∀ x ∈ xs, A x) :
    (Each.build xs g).map f = Each.build xs (fun x h => f x (g x h)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Each.build,Each.map,ih]

structure Algebra (s : Selection D) (A : Node → Type) where
  step : ∀ t, Judgment D t → Each A (nextOf s t) → A t

def fold (ok : Ready D.sig) (a : Algebra s A) (t : Node) (v : Judgment D t) : A t :=
  a.step t v (Each.build (nextOf s t) fun x h => fold ok a x (closed s ok v x h))
termination_by sizeOf t.2
decreasing_by exact decrease s.pick t x h

abbrev Source (D : Fams) := fun t => PLift (Judgment D t)
def source : Algebra s (Source D) := ⟨fun _ v _ => ⟨v⟩⟩

def Morph {s : Selection D} (a : Algebra s A) (b : Algebra s B) (f : ∀ x, A x → B x) :=
  ∀ t v xs, f t (a.step t v xs) = b.step t v (xs.map f)

theorem canonical (ok : Ready D.sig) (t : Node) (v : Judgment D t)
    (xs : Each (Source D) (nextOf s t)) :
    xs = Each.build (P := Source D) (nextOf s t) (fun x h => ⟨closed s ok v x h⟩) := by
  suffices ∀ {ys} (u w : Each (Source D) ys), u = w from this xs _
  intro ys u
  induction u with
  | nil => intro w; cases w; rfl
  | cons x xs ih =>
    intro w
    cases w with
    | cons y ys =>
      have eq : x = y := Subsingleton.elim _ _
      rw [eq,ih ys]

def interpret (ok : Ready D.sig) (a : Algebra s A) : ∀ x, Source D x → A x :=
  fun x v => fold s ok a x v.down

theorem morphism (ok : Ready D.sig) (a : Algebra s A) :
    Morph (source s) a (interpret s ok a) := by
  intro t v xs
  rw [canonical s ok t v xs,map_build]
  change fold s ok a t v = _
  rw [fold]
  rfl

theorem initial (ok : Ready D.sig) (a : Algebra s A) :
    ∃ f, Morph (source s) a f ∧ ∀ g, Morph (source s) a g → g = f := by
  refine ⟨interpret s ok a,morphism s ok a,?_⟩
  intro f law
  funext t
  induction t using WellFounded.induction (measure (fun x : Node => sizeOf x.2)).wf with
  | h t ih =>
    funext v
    let xs := Each.build (P := Source D) (nextOf s t) (fun x h => ⟨closed s ok v.down x h⟩)
    refine (law t v.down xs).trans (Eq.trans ?_ ((morphism s ok a) t v.down xs).symm)
    unfold xs
    rw [map_build,map_build]
    congr 2
    funext x h
    exact congrFun (ih x (decrease s.pick t x h)) _

/-- Fusion follows from initiality without another induction on terms. -/
theorem fusion (ok : Ready D.sig) (a : Algebra s A) (b : Algebra s B)
    (f : ∀ i, A i → B i) (law : Morph a b f) (i : Node) (v : Judgment D i) :
    f i (fold s ok a i v) = fold s ok b i v := by
  have comp : Morph (source s) b (fun t x => f t (interpret s ok a t x)) := by
    intro t h xs
    dsimp only
    rw [morphism s ok a t h xs,law]
    rw [canonical s ok t h xs,map_build,map_build,map_build]
  obtain ⟨_,_,uniq⟩ := initial s ok b
  exact congrFun (congrFun ((uniq _ comp).trans (uniq _ (morphism s ok b)).symm) i) ⟨v⟩

private theorem base (D : Fams) (S : Scope) : Yuta.Admission.Fine D S (.univ 0) := by
  refine ⟨⟨.univ 1,?_⟩,true,_,.useUniv⟩
  unfold Scope.at_
  rw [place]
  exact .univ

/-- Forgetting scope loses observations even on a successful leaf. -/
theorem scopeLost (ok : Ready D.sig) :
    ¬ ∃ f : ∀ t, PLift (Valid D t) → Nat, ∀ S (n : Known D S) t (v : Yuta.Admission.Fine D S t),
      f t ⟨⟨S,⟨n⟩,v⟩⟩ = S.names.length := by
  rintro ⟨f,h⟩
  let n := Known.empty (D := D)
  let b : Binder := .index (.univ 0)
  let m := n.bind ok b ⟨1,.univ⟩
  have bad : (0 : Nat) = 1 := (h _ n _ (base _ _)).symm.trans (h _ m _ (base _ _))
  contradiction

/-- Computational projection for consumers that do not inspect proof terms. -/
def run (pick : Scope → Expr → PairInfo)
    (step : ∀ i, Each A (schedule pick i) → A i) (i : Node) : A i :=
  step i (Each.build _ fun j _h => run pick step j)
termination_by sizeOf i.2
decreasing_by exact decrease pick i j _h

theorem run_eq (ok : Ready D.sig) (step : ∀ i, Each A (nextOf s i) → A i)
    (i : Node) (v : Judgment D i) :
    run s.pick step i = fold s ok ⟨fun t _ => step t⟩ i v := by
  induction i using WellFounded.induction (measure (fun x : Node => sizeOf x.2)).wf with
  | h i ih =>
    rw [run,fold]
    apply congrArg (step i)
    apply congrArg (Each.build _)
    funext j h
    exact ih j (decrease s.pick i j h) _

private def total : {xs : List Node} → Each (fun _ => Nat) xs → Nat
  | _,.nil => 0
  | _,.cons n ns => n + total ns

-- Only used on examples without splits.
private def count (t : Expr) : Nat :=
  run (A := fun _ => Nat) (fun _ _ => ⟨.index (.univ 0),.index (.univ 0)⟩)
    (fun _ ns => 1 + total ns) ({},t)

#guard count (.app (.lam .once (.pass .linear) (.univ 1) (.var 0)) (.univ 0)) == 4
#guard count (.intro "row" 0 [.univ 0,.univ 0]) == 3

open Yuta.Admission.WalkWith in
theorem eager_failure (ok : Ready D.sig) :
    let t := Expr.app (.global "missing") (.univ 0)
    let out := rule true ok .empty t
      (fun x _ xs => (project true ok .empty x,x::xs))
      (fun m x _ => project true ok m x) ([] : List Expr)
    ¬ Yuta.Admission.Fine D {} t ∧ out.2 = [.univ 0,.global "missing"] := by
  refine ⟨fun h => ?_,rfl⟩
  obtain ⟨_,_,_,bad⟩ := (fineApp rfl h).1
  nomatch bad

/-- Obtain the split choice from the already checked subject, using the
same operation as WalkWith.rule. The subject is not checked again. -/
def fromSubject (ok : Ready D.sig) (n : Known D S) {x m t}
    (v : Yuta.Admission.Fine D S (.split x m t)) (u : Good D S x) :
    {p : PairInfo // FitsSplit D S x p} :=
  match opens ok n.formed u.ans with
  | .no bad => False.elim (bad (u.eq ▸ (fineSplit ok n.formed v).2.1))
  | .yes b c a e j ty _ => ⟨⟨⟨b,a⟩,⟨c,e⟩⟩,u.eq ▸ j,ty⟩

/-- An algebra with an extra unreachable tag need not be initial, even
when every step projects back to exactly the original judgment. -/
def tagged : Algebra s (fun i => Source D i × Bool) :=
  ⟨fun _ v _ => (⟨v⟩,false)⟩

theorem notInitial :
    Morph (tagged s) (source s) (fun _ p => p.1) ∧
    ∃ f g, Morph (tagged s) (tagged s) f ∧ Morph (tagged s) (tagged s) g ∧ f ≠ g := by
  refine ⟨fun _ _ _ => rfl,fun _ x => x,fun _ x => (x.1,false),
    fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
  intro h
  let u : Source D ({},.univ 0) := ⟨⟨⟨Known.empty⟩,base _ _⟩⟩
  have bad : true = false := congrArg Prod.snd (congrFun (congrFun h _) (u,true))
  contradiction

abbrev Path := List Nat
abbrev Traced (A : Node → Type) (i : Node) := A i × List Path

def paths : {xs : List Node} → Each (Traced A) xs → Nat → List Path
  | _,.nil,_ => []
  | _,.cons v vs,k => v.2.map (k :: ·) ++ paths vs (k+1)

variable (pick : Scope → Expr → PairInfo)
variable (step : ∀ i, Each A (schedule pick i) → A i)

/-- Each invocation emits the empty relative path once. Child logs are
prefixed with their positions, even when two judgments coincide. -/
def traced (i : Node) : Traced A i :=
  run (A := Traced A) pick (fun j xs =>
    (step j (xs.map fun _ v => v.1), [] :: paths xs 0)) i

theorem unchanged (i : Node) : (traced pick step i).1 = run pick step i := by
  induction i using WellFounded.induction (measure (fun x : Node => sizeOf x.2)).wf with
  | h i ih =>
    unfold traced
    conv => rhs; rw [run]
    rw [run]
    simp only [map_build]
    apply congrArg (step i)
    apply congrArg (Each.build _)
    funext j h
    exact ih j (decrease pick i j h)

theorem prefixCount (ps : List Path) (i k : Nat) (p : Path) :
    (ps.map (k :: ·)).count (i::p) = if i = k then ps.count p else 0 := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    by_cases e : i = k
    · subst i; simp [List.count_cons,ih]
    · simp [ih,e,Ne.symm e]

theorem before {xs} (vs : Each (Traced A) xs) (i k : Nat) (p : Path) (lt : i < k) :
    (paths vs k).count (i::p) = 0 := by
  induction vs generalizing k with
  | nil => simp [paths]
  | cons v vs ih => simp [paths,prefixCount,Nat.ne_of_lt lt,ih (k+1) (by omega)]

private theorem atIndex (f : ∀ i, Traced A i) (xs : List Node) (k i : Nat) (p : Path) :
    (paths (Each.build xs fun j _ => f j) k).count ((k+i)::p) =
      match xs[i]? with
      | none => 0
      | some j => (f j).2.count p := by
  induction xs generalizing k i with
  | nil => simp [paths,Each.build]
  | cons x xs ih =>
    cases i with
    | zero => simp [Each.build,paths,prefixCount,before _ k (k+1) p (by omega)]
    | succ i =>
      simp only [Each.build,paths,List.count_append,prefixCount,List.getElem?_cons_succ]
      rw [ite_eq_right (by omega),Nat.zero_add,show k+i.succ = k+1+i by omega]
      exact ih _ _

theorem noEmpty {xs} (vs : Each (Traced A) xs) (k : Nat) :
    (paths vs k).count [] = 0 := by
  induction vs generalizing k with
  | nil => rfl
  | cons v vs ih =>
    rw [paths,List.count_append,ih,Nat.add_zero,List.count_eq_zero]
    simp

def reaches (i : Node) : Path → Bool
  | [] => true
  | k::p => match (schedule pick i)[k]? with
    | none => false
    | some j => reaches j p

theorem exactlyOnce (i : Node) (p : Path) :
    (traced pick step i).2.count p = if reaches pick i p then 1 else 0 := by
  induction p generalizing i with
  | nil =>
    unfold traced
    rw [run]
    simp only [List.count_cons,noEmpty,reaches]
    rfl
  | cons k p ih =>
    have eq := atIndex (traced pick step) (schedule pick i) 0 k p
    rw [Nat.zero_add] at eq
    conv => lhs; unfold traced; rw [run]
    simp only [List.count_cons,reaches]
    rw [show (([] : Path) == k::p) = false from rfl]
    simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero]
    refine eq.trans ?_
    have ex : ∃ z, (schedule pick i)[k]? = z := ⟨_,rfl⟩
    obtain ⟨z,h⟩ := ex
    cases z <;> simp [h,ih]

theorem certifiedTrace (ok : Ready D.sig) (f : ∀ i, Each A (nextOf s i) → A i)
    (i : Node) (v : Judgment D i) :
    (traced s.pick f i).1 = fold s ok ⟨fun t _ => f t⟩ i v ∧
    ∀ p, (traced s.pick f i).2.count p = if reaches s.pick i p then 1 else 0 :=
  ⟨(unchanged _ _ _).trans (run_eq s ok f i v),exactlyOnce _ _ _⟩

-- A closed variant of ResourceOrigin/Witness.useTwice. Two occurrences
-- have the same scope and term. Deduplicating their positions loses a field.
private def twice : Expr :=
  .pack (.sigma .index .index (.univ 1) (.univ 1)) (.univ 0) (.univ 0)

private def accepts (t : Expr) : Bool :=
  let d : Surface.Kernel := default
  (Surface.Machine.Direct.issue d.log.tabled.table.2.ready .empty t).toOption.isSome

#guard accepts twice
#guard count twice == 6
#guard accepts (.split twice (.univ 1) (.univ 0))

theorem repeated (S : Scope) :
    (schedule pick (S,twice))[0]? = some (S,.univ 0) ∧
    (schedule pick (S,twice))[1]? = some (S,.univ 0) := ⟨rfl,rfl⟩

section Kernel
open Yuta.Admission.WalkWith
variable (e : Bool) (ok : Ready D.sig) (n : Known D S)

private theorem batchLog (xs st : List Expr) :
    (batch xs (fun x _ acc => (project e ok n x,acc ++ [x])) st).2 = st ++ xs := by
  induction xs generalizing st with
  | nil => simp [batch]
  | cons x xs ih => simp [batch,ih]

/-- The kernel passes state only through same-scope requests. The remaining
suffix uses the separate callback for a binder or a substitution. -/
def underCount : Expr → Nat
  | .pi .. | .sigma .. | .lam .. | .app (.lam ..) _ => 1
  | .split .. => 2
  | _ => 0

theorem kernelLog (t : Expr) :
    rule e ok n t (fun x _ acc => (project e ok n x,acc ++ [x]))
      (fun m x _ => project e ok m x) ([] : List Expr) =
    (project e ok n t, (children t).take ((children t).length - underCount t)) := by
  apply Prod.ext
  · exact (rule_result e ok n t _ _ (fun _ _ _ => rfl) _).trans (project_step e ok n t).symm
  cases t
  case' app f x => cases f
  all_goals first | rfl | (simp only [rule,siblings3,siblings,batchLog,children,underCount,
    List.nil_append,List.append_assoc,Nat.sub_zero,List.take_length] <;> rfl)

/-- Even for an actual application the required premises do not determine
a unique trace. The conclusion is the entire checked result. -/
theorem applicationOrders {f x : Expr} (no : IsLambda f = false) (ne : f ≠ x) :
    let visit := fun y (s : List Expr) => (project e ok n y,s ++ [y])
    let forward := rule e ok n (.app f x) (fun y _ => visit y)
      (fun m y _ => project e ok m y) []
    let backward := siblings (visit x) (visit f) (flip (applyW ok n no)) []
    forward.1 = project e ok n (.app f x) ∧ forward.1 = backward.1 ∧ forward.2 ≠ backward.2 := by
  intro visit forward backward
  refine ⟨congrArg Prod.fst (kernelLog e ok n (.app f x)), ?_⟩
  have h : forward = regular ok n (x := x) no (fun y _ => visit y) [] := by
    unfold forward
    cases f <;> first | rfl | contradiction
  rw [h]
  exact ⟨siblings_exchange (visit f) (visit x) (applyW ok n no)
    (fun _ _ => rfl) (fun _ _ => rfl) [], fun h => ne (List.cons.inj h).1⟩

end Kernel

#print axioms initial
#print axioms fusion
#print axioms selection_exists
#print axioms certifiedTrace
#print axioms notInitial
#print axioms scopeLost
#print axioms eager_failure
#print axioms kernelLog
#print axioms applicationOrders
end AutoRegion.PremiseFold
