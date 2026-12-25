import research.UK3.Termination
import research.UK3.Fuel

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

private theorem normalRename {s} (r : Renaming s) (t : Expr) : normal (run s t) = normal t := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ {s}, Renaming s →
    ((xs.map (run s)).map normal).all id = (xs.map normal).all id) generalizing s with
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

private theorem mapRename {n} (ih : ∀ {s t u}, Renaming s → norm n t = .ok u →
    norm n (run s t) = .ok (run s u)) {s} (r : Renaming s) {xs ys}
    (h : List.mapM (norm n) xs = .ok ys) :
    List.mapM (norm n) (xs.map (run s)) = .ok (ys.map (run s)) := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs rec =>
    simp only [List.mapM_cons,bindOK,pureOK] at h
    obtain ⟨y,a,z,b,rfl⟩ := h
    simp only [List.map_cons,List.mapM_cons,bindOK,pureOK]
    exact ⟨_,ih r a,_,rec b,rfl⟩

private theorem normRename {n s t u} (r : Renaming s) (h : norm n t = .ok u) :
    norm n (run s t) = .ok (run s u) := by
  induction n generalizing s t u with
  | zero => contradiction
  | succ n ih =>
    rw [norm.eq_def] at h ⊢
    simp only [stepRename r]
    cases e : step t with
    | some v =>
      simp only [e] at h
      simp only [Option.map_some]
      exact ih r h
    | none =>
      have finish : ∀ z, (match step z with | some v => norm n v | _ => pure z) = .ok u →
          (match step (run s z) with | some v => norm n v | _ => pure (run s z)) = .ok (run s u) := by
        intro z q
        rw [stepRename r]
        cases w : step z <;> simp only [w,Option.map_none,Option.map_some] at q ⊢
        · cases q; rfl
        · exact ih r q
      simp only [e] at h
      simp only [Option.map_none]
      cases t <;> simp only [runPi,runSigma,runLam,runApp,runPack,runSplit,runFam,runIntro,runElim,
        runUniv,runGlobal,bindOK,pureOK] at h ⊢
      case var i =>
        obtain ⟨z,eq,q⟩ := h
        have k := finish z q
        subst z
        obtain ⟨j,z⟩ := r i
        rw [runVar,z]
        simp only [bindOK,pureOK]
        exact ⟨_,rfl,by simp only [runVar,z] at k; exact k⟩
      case global | univ =>
        obtain ⟨z,eq,q⟩ := h
        have k := finish z q
        subst z
        exact ⟨_,rfl,by simp only [runGlobal,runUniv] at k; exact k⟩
      case pi | lam | sigma =>
        obtain ⟨_,a,_,b,z,eq,q⟩ := h
        have k := finish z q
        subst z
        exact ⟨_,ih r a,_,ih (raised r) b,_,rfl,by simp only [runPi,runLam,runSigma] at k; exact k⟩
      case app =>
        obtain ⟨_,a,_,b,z,eq,q⟩ := h
        have k := finish z q
        subst z
        exact ⟨_,ih r a,_,ih r b,_,rfl,by simp only [runApp] at k; exact k⟩
      case pack =>
        obtain ⟨_,a,_,b,_,c,z,eq,q⟩ := h
        have k := finish z q
        subst z
        exact ⟨_,ih r a,_,ih r b,_,ih r c,_,rfl,by simp only [runPack] at k; exact k⟩
      case split =>
        obtain ⟨_,a,_,b,_,c,z,eq,q⟩ := h
        have k := finish z q
        subst z
        exact ⟨_,ih r a,_,ih (raised r) b,_,ih (raised (raised r)) c,_,rfl,
          by simp only [runSplit] at k; exact k⟩
      case intro | fam =>
        obtain ⟨_,a,z,eq,q⟩ := h
        have k := finish z q
        subst z
        exact ⟨_,mapRename ih r a,_,rfl,by simp only [runIntro,runFam] at k; exact k⟩
      case elim =>
        obtain ⟨_,a,_,b,_,c,z,eq,q⟩ := h
        have k := finish z q
        subst z
        exact ⟨_,ih r a,_,mapRename ih r b,_,ih r c,_,rfl,by simp only [runElim] at k; exact k⟩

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
  stable : normal y = true
  someFuel : ∃ n, norm n x = .ok y

private theorem ToNF.total {x y} (h : ToNF x y) : Total x := by
  obtain ⟨n,z⟩ := h.someFuel
  exact ⟨y,n,h.stable,fun _ le => normMonotone z le⟩

private theorem ToNF.refl {x} (h : normal x = true) : ToNF x x := by
  obtain ⟨n,k⟩ := readback h
  exact ⟨h,n,k n (Nat.le_refl _)⟩

private theorem ToNF.liftOne {x y} (h : ToNF x y) : ToNF (lift 1 x) (lift 1 y) := by
  rw [← runShift]
  have r : Renaming (fun i => .var (i+1)) := fun i => ⟨_,rfl⟩
  obtain ⟨n,k⟩ := h.someFuel
  exact ⟨(normalRename r y).trans h.stable,n,normRename r k⟩

private theorem upNF {s r : Sub} (h : ∀ i, ToNF (s i) (r i)) (i) : ToNF (up s i) (up r i) := by
  cases i with
  | zero => exact ToNF.refl (by simp [up,normal])
  | succ i => exact (h i).liftOne

private theorem onTemplate {t} (h : Template t) {s r : Sub} (e : ∀ i, ToNF (s i) (r i)) :
    ToNF (run s t) (run r t) := by
  induction h using Template.rec (motive_2 := fun xs _ => ∀ {s r : Sub}, (∀ i, ToNF (s i) (r i)) →
      ((xs.map (run r)).map normal).all id = true ∧
      ∃ n, ∀ m ≥ n, (xs.map (run s)).mapM (norm m) = .ok (xs.map (run r))) generalizing s r with
  | var => rw [runVar,runVar]; exact e _
  | univ => rw [runUniv,runUniv]; exact .refl (by simp [normal])
  | pi _ _ a b | lam _ _ a b | sigma _ _ a b =>
    obtain ⟨p,i,x⟩ := a e
    obtain ⟨q,j,y⟩ := b (upNF e)
    have k := normMonotone x (Nat.le_max_left i j)
    have l := normMonotone y (Nat.le_max_right i j)
    simp only [runPi,runSigma,runLam]
    refine ⟨by simp [normal,p,q],max i j+1,?_⟩
    rw [norm.eq_def]
    simp only [step,bindOK,pureOK]
    exact ⟨_,k,_,l,_,rfl,rfl⟩
  | pack _ _ _ a b c =>
    obtain ⟨p,i,x⟩ := a e
    obtain ⟨q,j,y⟩ := b e
    obtain ⟨r',k,z⟩ := c e
    rw [runPack,runPack]
    refine ⟨by simp [normal,p,q,r'],i+j+k+1,?_⟩
    rw [norm.eq_def]
    simp only [step,bindOK,pureOK]
    exact ⟨_,normMonotone x (by omega),_,normMonotone y (by omega),_,normMonotone z (by omega),_,rfl,rfl⟩
  | intro _ ih | fam _ ih =>
    obtain ⟨p,i,x⟩ := ih e
    simp only [runIntro,runFam]
    refine ⟨by simp only [normal,p],i+1,?_⟩
    rw [norm.eq_def]
    simp only [step,bindOK,pureOK]
    exact ⟨_,x i (Nat.le_refl _),_,rfl,rfl⟩
  | nil => exact ⟨rfl,0,fun _ _ => rfl⟩
  | cons _ _ l k =>
    rename_i s r e
    obtain ⟨p,i,x⟩ := l e
    obtain ⟨q,j,y⟩ := k e
    refine ⟨by simp only [List.map_cons,List.all_cons,id_eq,p,q]; rfl,max i j,?_⟩
    intro m hm
    simp only [List.map_cons,List.mapM_cons,bindOK,pureOK]
    exact ⟨_,normMonotone x (by omega),_,y m (by omega),rfl⟩

theorem Total.shift {t} (h : Total t) (k : Nat) : Total (lift k t) := by
  obtain ⟨v,n,hv,p⟩ := h
  rw [← runShift]
  have r : Renaming (fun i => .var (i+k)) := fun i => ⟨_,rfl⟩
  exact ⟨run (fun i => .var (i+k)) v,n,(normalRename r v).trans hv,fun m hm => normRename r (p m hm)⟩

theorem Template.total {t} (h : Template t) {s : Sub} (p : ∀ i, Total (s i)) : Total (run s t) := by
  have z : ∀ i, ∃ v, ToNF (s i) v := by
    intro i
    obtain ⟨v,n,hv,w⟩ := p i
    exact ⟨v,hv,n,w n (Nat.le_refl _)⟩
  exact (onTemplate h (r := fun i => (z i).choose) (fun i => (z i).choose_spec)).total

private def PartialArm (n : Nat) (f : Expr) :=
  ∃ (t : Expr) (s : Sub), Method n t ∧ (∀ i, normal (s i) = true) ∧ ToNF f (run s t)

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
    (h : normal x = true) (p : ∀ i, normal (s i) = true) (i : Nat) :
    normal (prepend x s i) = true := by
  cases i with
  | zero => exact h
  | succ i => exact p _

private theorem Total.output {x} (h : Total x) : ∃ y, ToNF x y := by
  obtain ⟨y,n,p,e⟩ := h
  exact ⟨y,p,n,e n (Nat.le_refl _)⟩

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
    obtain ⟨fuel,e⟩ := w.someFuel
    refine ⟨body,plug [y],b,fun i => (ok i).stable,w.stable,fuel+1,?_⟩
    rw [norm.eq_def]
    simp only [step]
    rw [runPlug] at e
    exact e

-- Every later application first normalizes the entire left spine and
-- the current argument. The normalized prefix still has a lambda head.
private theorem nextArg {n f x} (h : PartialArm (n+1) f) (blocked : step (.app f x) = none)
    (p : Total x) : PartialArm n (.app f x) := by
  obtain ⟨t,s,h,hs,l⟩ := h
  cases h with
  | @bind a n body k m _ b =>
    obtain ⟨y,r⟩ := p.output
    have ok := prependNormal r.stable hs
    have v := onTemplate b.template (fun i => ToNF.refl (ok i))
    obtain ⟨i,q⟩ := l.someFuel
    obtain ⟨j,w⟩ := r.someFuel
    obtain ⟨c,z⟩ := v.someFuel
    refine ⟨body,prepend y s,b,ok,v.stable,i+j+c+1,?_⟩
    rw [norm.eq_def]
    simp only [blocked,bindOK,pureOK]
    refine ⟨_,normMonotone q (by omega),_,normMonotone w (by omega),_,rfl,?_⟩
    simp only [runLam,step,prependEq]
    exact normMonotone z (by omega)

private theorem feed {f x xs} (h : PartialArm (List.length xs) (.app f x)) (p : AllTotal xs) :
    Total (apps (.app f x) xs) := by
  induction xs generalizing f x with
  | nil => obtain ⟨_,_,_,_,z⟩ := h; exact z.total
  | cons y ys ih =>
    exact ih (nextArg h rfl (p _ (List.mem_cons_self ..))) (fun _ v => p _ (List.mem_cons_of_mem _ v))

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
    ∃ u b, normal u = true ∧ Judges d q.ctx u q.expected ∧
      ∀ n ≥ b, norm n (.elim key p m bs t) = .ok u :=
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
