import research.ProgramTermination
import research.EnvironmentNormalization

open Yuta.Typing.Ordered (asSig)

namespace Yuta.Metatheory.Termination
open Yuta.Term

-- Renaming cannot create a redex. This is needed for evaluating a supplied
-- argument underneath the remaining binders of a partially applied method.
open Yuta.Admission (Renaming shiftRenaming)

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
    simp [normal,h,l r,k r.up,j r.up.up]
  | elim key p m bs x l k j =>
    have h := stepRename r (.elim key p m bs x)
    rw [runElim] at h
    simp only [runElim,normal,h,l r,k r,j r,Option.isNone_map]
  | pi _ _ _ _ l k | sigma _ _ _ _ l k | lam _ _ _ _ l k => simp [normal,l r,k r.up]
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

-- The two witnesses in Total, with the target fixed.
private abbrev ToNF (x y : Expr) := normal y = true ∧ Star x y

private theorem ToNF.shift {x y} (h : ToNF x y) (k : Nat) : ToNF (lift k x) (lift k y) := by
  refine ⟨?_,h.2.map _ (fun e => e.shifted k)⟩
  rw [← runShift]
  exact (normalRename (shiftRenaming k) y).trans h.1

private theorem upNF {s r : Sub} (h : ∀ i, ToNF (s i) (r i)) (i) : ToNF (up s i) (up r i) := by
  cases i with
  | zero => exact ⟨by simp [up,normal],.refl⟩
  | succ i => exact (h i).shift 1

private theorem onTemplate {t} (h : Template t) {s r : Sub} (e : ∀ i, ToNF (s i) (r i)) :
    ToNF (run s t) (run r t) := by
  induction h using Template.rec (motive_2 := fun xs _ => ∀ {s r : Sub}, (∀ i, ToNF (s i) (r i)) →
      ((xs.map (run r)).map normal).all id = true ∧
      Compute.Stars (xs.map (run s)) (xs.map (run r))) generalizing s r with
  | var => rw [runVar,runVar]; exact e _
  | univ => rw [runUniv,runUniv]; exact ⟨by simp [normal],.refl⟩
  | pi _ _ a b | lam _ _ a b | sigma _ _ a b =>
    obtain ⟨p,x⟩ := a e
    obtain ⟨q,y⟩ := b (upNF e)
    simp only [runPi,runLam,runSigma]
    refine ⟨by simp [normal,p,q],?_⟩
    first
    | exact under₂ (.pi _ _) .pi x y
    | exact under₂ (.lam _ _) .lam x y
    | exact under₂ (.sigma _ _) .sigma x y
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
  obtain ⟨v,hv⟩ := h
  exact ⟨lift k v,ToNF.shift hv k⟩

theorem Template.total {t} (h : Template t) {s : Sub} (p : ∀ i, Total (s i)) : Total (run s t) :=
  ⟨_,onTemplate h (r := fun i => (p i).choose) (fun i => (p i).choose_spec)⟩

theorem Total.put {s : Sub} {x} (h : ∀ i, Total (s i)) (p : Total x) :
    ∀ i, Total (s.put x i)
  | 0 => p
  | i+1 => h i

-- Contract each binder before evaluating its argument. Parallel reduction
-- carries that contraction through the remaining application spine.
theorem Method.acceptsRun {n t} (h : Method n t) {s : Sub} (ok : ∀ i, Total (s i)) :
    Accepts (run s t) n := by
  induction h generalizing s with
  | body b =>
    rintro (_|xs) e _
    · exact b.total ok
    · contradiction
  | bind _ _ ih =>
    rintro (_|⟨x,xs⟩) e p
    · contradiction
    obtain ⟨y,ny,r⟩ := ih (Total.put ok (p x (List.mem_cons_self ..))) xs (Nat.succ.inj e)
      (fun _ k => p _ (List.mem_cons_of_mem _ k))
    rw [runLam]
    rw [← Compute.beta] at r
    exact ⟨y,ny,.cons ((Par.beta (.same _) (.same _)).spine (.same xs)) r⟩

theorem Method.accepts {n t} (h : Method n t) : Accepts t n := by
  simpa only [idRun,id_eq] using h.acceptsRun (s := Expr.var) Total.var

def MethodsByShape (p : Routes) (bs : List Expr) :=
  ∀ j : Nat, ∀ bits arm, p[j]? = some bits → bs[j]? = some arm → Method (width bits) arm

theorem MethodsByShape.arms {p bs} (h : MethodsByShape p bs) : Arms p bs :=
  fun j bits arm path found => (h j bits arm path found).accepts

theorem totalFold {p bs key t} (m : Expr) (h : MethodsByShape p bs) (data : Tree key p bs t) :
    Total t ∧ Total (.elim key p m bs t) := recursiveTotal m h.arms data

theorem checkedFold {p bs key t m} {d : Env} {q : Request} (h : MethodsByShape p bs)
    (data : Tree key p bs t) (checked : q.check d (.elim key p m bs t) = .ok ()) :
    ∃ u b, normal u = true ∧ Yuta.Typing.Types (asSig d) q.ctx u q.expected ∧
      ∀ n ≥ b, computeAt n (.elim key p m bs t) = .ok u :=
  typedFold h.arms data checked

#print axioms Total.shift
#print axioms Method.accepts
#print axioms checkedFold
end Yuta.Metatheory.Termination

namespace Yuta.Metatheory.Termination.Example
open Yuta.Term Expr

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
end Yuta.Metatheory.Termination.Example
