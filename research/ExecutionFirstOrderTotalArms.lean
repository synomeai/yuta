import research.ExecutionFirstOrderTermination
import research.CheckerRuleNormalization

namespace UK3.Termination
open UK2

-- Renaming cannot create a redex. This is needed for evaluating a supplied
-- argument underneath the remaining binders of a partially applied method.
private def Renaming (s : Sub) := ∀ i, ∃ j, s i = .var j

private theorem raised {s} (r : Renaming s) : Renaming (up s) := by
  intro i
  cases i with
  | zero => exact ⟨_,rfl⟩
  | succ i => obtain ⟨_,e⟩ := r i; simp [up,e,lift,mapVars]

private theorem stepRename {s} (r : Renaming s) (t : Expr) :
    step (run s t) = (step t).map (run s) := by
  cases t <;> try (simp only [runUniv,runPi,runLam,runPack,runSigma,runFam,runIntro,runGlobal]; rfl)
  case var i => obtain ⟨_,e⟩ := r i; rw [runVar,e]; rfl
  case app f x =>
    cases f <;> try (simp; rfl)
    case var i => obtain ⟨_,e⟩ := r i; simp [e,step]
    case lam => simp [step,runSub,raises]
  case split x m t =>
    cases x <;> try (simp; rfl)
    case var i => obtain ⟨_,e⟩ := r i; simp [e,step]
    case pack => simp [step,runSub,raises]
  case elim key p m bs x =>
    cases x <;> try (simp; rfl)
    case var i => obtain ⟨_,e⟩ := r i; simp [e,step]
    case intro k j xs =>
      by_cases e : key = k
      · subst k
        cases a : bs[j]? with
        | none => simp [step,guard,a]
        | some b =>
          cases z : p[j]? with
          | none => simp [step,guard,a,z]
          | some bits =>
            by_cases l : bits.length = xs.length
            · exact iota a z l (atDepth s) 0
            · simp [step,guard,a,z,l]; rfl
      · simp [step,guard,e]; rfl

private theorem normalRename {s} (r : Renaming s) (t : Expr) : normal false (run s t) = normal false t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ {s}, Renaming s →
    ((xs.map (run s)).map (normal false)).all id = (xs.map (normal false)).all id) generalizing s with
  | var i => obtain ⟨_,e⟩ := r i; rw [runVar,e]; simp [normal]
  | app f x l k =>
    have h := stepRename r (.app f x)
    rw [runApp] at h
    simp [normal,h,l r,k r]
  | split x m e l k j =>
    have h := stepRename r (.split x m e)
    rw [runSplit] at h
    simp [normal,h,l r,k (raised r),j (raised (raised r))]
  | elim key p m bs x l k j =>
    have h := stepRename r (.elim key p m bs x)
    rw [runElim] at h
    simp only [runElim,normal,h,l r,k r,j r,Option.isNone_map]
  | pi _ _ _ _ l k | sigma _ _ _ _ l k | lam _ _ _ _ l k => simp [normal,l r,k (raised r)]
  | fam _ _ l | intro _ _ _ l => simp only [runFam,runIntro,normal,l r]
  | pack _ _ _ l k j => simp [normal,l r,k r,j r]
  | cons _ _ l k =>
    rename_i s r
    simp only [List.map_cons,List.all_cons,id_eq,l r,k r]
  | nil => rfl
  | global | univ => simp [normal]

-- The grammar is closed under binders and arbitrary-length field lists.
-- Variables can use the inputs and IHs in any order. Resource constraints
-- remain the responsibility of Request.check.
mutual
inductive Template : Expr → Prop where
  | var : Template (.var i)
  | univ : Template (.univ l)
  | pi : Template a → Template t → Template (.pi k m a t)
  | sigma : Template a → Template t → Template (.sigma b c a t)
  | lam : Template a → Template t → Template (.lam k m a t)
  | pack : Template a → Template x → Template y → Template (.pack a x y)
  | fam : Templates xs → Template (.fam key xs)
  | intro : Templates xs → Template (.intro key j xs)
inductive Templates : List Expr → Prop where
  | nil : Templates []
  | cons : Template x → Templates xs → Templates (x::xs)
end

inductive Method : Nat → Expr → Prop where
  | body : Template t → Method 0 t
  | bind : Template a → Method n t → Method (n+1) (.lam k m a t)

theorem Method.template {n t} (h : Method n t) : Template t := by
  induction h with
  | body h => exact h
  | bind a _ ih => exact .lam a ih

private structure ToNF (x y : Expr) : Prop where
  stable : normal false y = true
  reached : Star x y

private theorem ToNF.total {x y} (h : ToNF x y) : Total x := ⟨y,h.stable,h.reached⟩
private theorem ToNF.refl {x} (h : normal false x = true) : ToNF x x := ⟨h,.refl⟩

private theorem ToNF.liftOne {x y} (h : ToNF x y) : ToNF (lift 1 x) (lift 1 y) := by
  have p := h.reached.map (lift 1) (fun e => e.shifted 1)
  rw [← runShift] at p ⊢
  have r : Renaming (fun i => .var (i+1)) := fun i => ⟨_,rfl⟩
  exact ⟨(normalRename r y).trans h.stable,p⟩

private theorem upNF {s r : Sub} (h : ∀ i, ToNF (s i) (r i)) (i) : ToNF (up s i) (up r i) := by
  cases i with
  | zero => exact ToNF.refl (by simp [up,normal])
  | succ i => exact (h i).liftOne

private theorem onTemplate {t} (h : Template t) {s r : Sub} (e : ∀ i, ToNF (s i) (r i)) :
    ToNF (run s t) (run r t) := by
  induction h using Template.rec (motive_2 := fun xs _ => ∀ {s r : Sub}, (∀ i, ToNF (s i) (r i)) →
      ((xs.map (run r)).map (normal false)).all id = true ∧
      Compute.Stars (xs.map (run s)) (xs.map (run r))) generalizing s r with
  | var => rw [runVar,runVar]; exact e _
  | univ => rw [runUniv,runUniv]; exact .refl (by simp [normal])
  | pi _ _ a b =>
    obtain ⟨p,x⟩ := a e
    obtain ⟨q,y⟩ := b (upNF e)
    simp only [runPi]
    exact ⟨by simp [normal,p,q],(x.map (.pi _ _ · _) (fun h => .pi h (.same _))).trans
      (y.map (.pi _ _ _ ·) (fun h => .pi (.same _) h))⟩
  | lam _ _ a b =>
    obtain ⟨p,x⟩ := a e
    obtain ⟨q,y⟩ := b (upNF e)
    simp only [runLam]
    exact ⟨by simp [normal,p,q],(x.map (.lam _ _ · _) (fun h => .lam h (.same _))).trans
      (y.map (.lam _ _ _ ·) (fun h => .lam (.same _) h))⟩
  | sigma _ _ a b =>
    obtain ⟨p,x⟩ := a e
    obtain ⟨q,y⟩ := b (upNF e)
    simp only [runSigma]
    exact ⟨by simp [normal,p,q],(x.map (.sigma _ _ · _) (fun h => .sigma h (.same _))).trans
      (y.map (.sigma _ _ _ ·) (fun h => .sigma (.same _) h))⟩
  | pack _ _ _ a b c =>
    obtain ⟨p,x⟩ := a e
    obtain ⟨q,y⟩ := b e
    obtain ⟨r',z⟩ := c e
    rw [runPack,runPack]
    exact ⟨by simp [normal,p,q,r'],Compute.starPack x y z⟩
  | fam _ a =>
    obtain ⟨p,x⟩ := a e
    rw [runFam,runFam]
    exact ⟨by simpa only [normal] using p,x.under _ (fun h => .fam h)⟩
  | intro _ a =>
    obtain ⟨p,x⟩ := a e
    rw [runIntro,runIntro]
    exact ⟨by simpa only [normal] using p,x.under _ (fun h => .intro h)⟩
  | nil => exact ⟨rfl,.nil⟩
  | cons _ _ l k =>
    rename_i s r e
    obtain ⟨p,x⟩ := l e
    obtain ⟨q,y⟩ := k e
    exact ⟨by simp only [List.map_cons,List.all_cons,id_eq,p,q,Bool.and_self],.cons x y⟩

theorem Total.shift {t} (h : Total t) (k : Nat) : Total (lift k t) := by
  obtain ⟨v,hv,p⟩ := h
  have r : Renaming (fun i => .var (i+k)) := fun i => ⟨_,rfl⟩
  refine ⟨lift k v,?_,p.map _ (fun e => e.shifted k)⟩
  rw [← runShift]
  exact (normalRename r v).trans hv

theorem Template.total {t} (h : Template t) {s : Sub} (p : ∀ i, Total (s i)) : Total (run s t) := by
  have z : ∀ i, ∃ v, ToNF (s i) v := by
    intro i
    obtain ⟨v,hv,w⟩ := p i
    exact ⟨v,hv,w⟩
  exact (onTemplate h (r := fun i => (z i).choose) (fun i => (z i).choose_spec)).total

private def PartialArm (n : Nat) (f : Expr) :=
  ∃ (t : Expr) (s : Sub), Method n t ∧ (∀ i, normal false (s i) = true) ∧ ToNF f (run s t)

private def prepend (x : Expr) (s : Sub) : Sub
  | 0 => x
  | i+1 => s i

private theorem prependEq (x : Expr) (s : Sub) (t : Expr) :
    UK2.subst [x] (run (up s) t) = run (prepend x s) t := by
  rw [← runPlug,runRun]
  congr 1
  funext i
  cases i with
  | zero => simp [up,plug,prepend]
  | succ i => exact (skipLift [x] 0 (s i)).trans (lift_zero _)

private theorem prependNormal {x : Expr} {s : Sub}
    (h : normal false x = true) (p : ∀ i, normal false (s i) = true) (i : Nat) :
    normal false (prepend x s i) = true := by
  cases i with
  | zero => exact h
  | succ i => exact p _

private theorem Total.output {x} (h : Total x) : ∃ y, ToNF x y := by
  obtain ⟨y,p,e⟩ := h
  exact ⟨y,p,e⟩

-- The first argument is substituted before it has been evaluated.
private theorem firstArg {n t x} (h : Method (n+1) t) (p : Total x) : PartialArm n (.app t x) := by
  cases h with
  | @bind a n body k m _ b =>
    obtain ⟨y,z⟩ := p.output
    have ok : ∀ i, ToNF (plug [x] i) (plug [y] i) := by
      rintro (_|i)
      · exact z
      · simp [plug]; exact .refl (by simp [normal])
    have w := onTemplate b.template ok
    have e := w.reached
    rw [runPlug] at e
    exact ⟨body,plug [y],b,fun i => (ok i).stable,w.stable,.cons (.beta (.same _) (.same _)) e⟩

private theorem nextArg {n f x} (h : PartialArm (n+1) f)
    (p : Total x) : PartialArm n (.app f x) := by
  obtain ⟨t,s,h,hs,l⟩ := h
  cases h with
  | @bind a n body k m _ b =>
    obtain ⟨y,r⟩ := p.output
    have ok := prependNormal r.stable hs
    have v := onTemplate b.template (fun i => ToNF.refl (ok i))
    refine ⟨body,prepend y s,b,ok,v.stable,(Compute.starApp l.reached r.reached).trans ?_⟩
    rw [runLam,← prependEq]
    exact .cons (.beta (.same _) (.same _)) .refl

private theorem feed {f x xs} (h : PartialArm (List.length xs) (.app f x)) (p : AllTotal xs) :
    Total (apps (.app f x) xs) := by
  induction xs generalizing f x with
  | nil => obtain ⟨_,_,_,_,z⟩ := h; exact z.total
  | cons y ys ih =>
    exact ih (nextArg h (p _ (List.mem_cons_self ..))) (fun _ v => p _ (List.mem_cons_of_mem _ v))

theorem Method.accepts {n t} (h : Method n t) : Accepts t n := by
  intro xs e p
  subst n
  cases xs with
  | nil =>
    have k := h.template.total (s := Expr.var) (fun i => Total.var _)
    rw [idRun,id_eq] at k
    exact k
  | cons x xs =>
    exact feed (firstArg h (p _ (List.mem_cons_self ..))) (fun _ v => p _ (List.mem_cons_of_mem _ v))

def MethodsByShape (p : Routes) (bs : List Expr) :=
  ∀ j : Nat, ∀ bits arm, p[j]? = some bits → bs[j]? = some arm → Method (width bits) arm

theorem MethodsByShape.arms {p bs} (h : MethodsByShape p bs) : Arms p bs :=
  fun j bits arm path found => (h j bits arm path found).accepts

theorem totalFold {p bs key t} (m : Expr) (h : MethodsByShape p bs) (data : Tree key p bs t) :
    Total t ∧ Total (.elim key p m bs t) := recursiveTotal m h.arms data

theorem checkedFold {p bs key t m} {d : Env} {q : Request} (h : MethodsByShape p bs)
    (data : Tree key p bs t) (checked : q.check d (.elim key p m bs t) = .ok ()) :
    ∃ u b, normal false u = true ∧ Judges d q.ctx u q.expected ∧
      ∀ n ≥ b, computeAt n (.elim key p m bs t) = .ok u :=
  typedFold h.arms data checked

#print axioms Total.shift
#print axioms Method.accepts
#print axioms checkedFold
end UK3.Termination

namespace UK3.Termination.Example
open UK2 Expr

-- Two recursive fields produce four arguments: left child, left IH,
-- right child, right IH. The method builds a node from the two IHs.
def branches (key : String) : List Expr :=
  let a := fam key []
  [intro key 0 [],lam .once .index a (lam .once lin a
    (lam .once .index a (lam .once lin a (intro key 1 [.var 2,.var 0]))))]

def routes : Routes := [[],[true,true]]

theorem branchShapes (key : String) : MethodsByShape routes (branches key) := by
  rintro (_|_|j) bits arm path found
  · simp [routes,branches] at path found
    subst bits; subst arm
    exact .body (.intro .nil)
  · simp [routes,branches] at path found
    subst bits; subst arm
    exact .bind (.fam .nil) (.bind (.fam .nil) (.bind (.fam .nil) (.bind (.fam .nil)
      (.body (.intro (.cons .var (.cons .var .nil)))))))
  · simp [routes] at path

inductive Binary (key : String) : Expr → Prop where
  | leaf : Binary key (.intro key 0 [])
  | fork : Binary key l → Binary key r → Binary key (.intro key 1 [l,r])

theorem binaryFold {key t} (h : Binary key t) :
    Total (.elim key routes (.lam .many .index (.fam key []) (.fam key [])) (branches key) t) := by
  apply (totalFold _ (branchShapes key) _).2
  induction h with
  | leaf => exact .node (arm := .intro key 0 []) rfl rfl .nil
  | fork _ _ l r =>
    refine .node (bits := [true,true]) (arm := (branches key)[1]'(by simp [branches])) rfl rfl (.recur l (.recur r .nil))

#print axioms binaryFold
end UK3.Termination.Example
