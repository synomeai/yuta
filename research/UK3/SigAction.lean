import research.UK3.SigMap
import research.UK3.Parallel
import research.UK3.Judgment
import research.UK2.Expansion

/-! The action of a signature morphism on raw terms commutes with
substitution, reduction, conversion and the branch layout. -/
namespace UK3
open UK2
namespace SigMap

variable {θ η : SigMap}

def Closed (θ : SigMap) := ∀ key s, run s (θ.glob key) = θ.glob key

theorem natural (cl : θ.Closed) (s r : Sub)
    (stable : ∀ n i, θ.act (lift n (s i)) = lift n (r i)) (t : Expr) :
    θ.act (run s t) = run r (θ.act t) := by
  suffices ∀ d, θ.act (mapVars (atDepth s) d t) = mapVars (atDepth r) d (θ.act t) from this 0
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ d, (xs.map (mapVars (atDepth s) d)).map θ.act =
      (xs.map θ.act).map (mapVars (atDepth r) d)) with
  | var => intro d; simp only [mapVars,act]; split <;> simp [act,atDepth,stable]
  | global key => intro d; simp only [mapVars,act]; rw [← runUnder]; exact (cl key _).symm
  | _ => intros; simp only [mapVars,act,List.map_nil,List.map_cons, *]

theorem actLift (cl : θ.Closed) (n t) : θ.act (lift n t) = lift n (θ.act t) := by
  rw [← runShift]
  apply natural cl
  intros; simp [lift,mapVars,act]

theorem actRun (cl : θ.Closed) (s t) : θ.act (run s t) = run (θ.act ∘ s) (θ.act t) :=
  natural cl _ _ (fun n i => actLift cl n (s i)) _

theorem actSub (cl : θ.Closed) (xs t) :
    θ.act (UK2.subst xs t) = UK2.subst (xs.map θ.act) (θ.act t) := by
  rw [← runPlug,← runPlug,actRun cl]
  congr 1
  funext i
  simp only [Function.comp_apply,plug,List.getElem?_map,List.length_map]
  cases xs[i]? <;> simp [act]

theorem actApps (t : Expr) (xs : List Expr) :
    θ.act (apps t xs) = apps (θ.act t) (xs.map θ.act) := by
  induction xs generalizing t <;> simp_all [apps,act]

theorem actInputs (key p m bs xs bits) :
    (inputs key p m bs xs bits).map θ.act =
      inputs (θ.fam key) p (θ.act m) (bs.map θ.act) (xs.map θ.act) bits := by
  induction xs generalizing bits with
  | nil => simp [inputs]
  | cons x xs ih =>
    cases bits with
    | nil => simp [inputs]
    | cons bit bits => unfold inputs at *; cases bit <;> simp [ih,act]

theorem actExpose (cl : θ.Closed) (a m) :
    θ.act (exposePair a m) = exposePair (θ.act a) (θ.act m) := by
  let openAt : Expr → Sub := fun b i => if i = 0 then .pack (lift 2 b) (.var 1) (.var 0)
    else .var (i+1)
  have rep : ∀ b, exposePair b = run (openAt b) := by
    intro b
    unfold exposePair run
    congr 1
    funext d i
    unfold atDepth openAt
    split
    · simp only [lift,mapVars]
      simp only [Nat.not_lt_zero,ite_false,Nat.sub_zero,Nat.zero_add]
      congr 1
      exact (lift_add 2 d b).symm
    · simp [lift,mapVars]
  rw [rep,rep,actRun cl]
  congr 1
  funext i
  cases i <;> simp [openAt,act,actLift cl]

/-- Reduction survives. A normal form need not: an image can free a redex. -/
theorem par (cl : θ.Closed) {t u} (p : Par t u) : Par (θ.act t) (θ.act u) := by
  induction p using Par.rec
      (motive_2 := fun xs ys _ => Pars (xs.map θ.act) (ys.map θ.act)) with
  | global => exact .same _
  | beta _ _ h k => rw [act,act,actSub cl]; exact .beta h k
  | pair _ _ _ h k l => rw [act,act,actSub cl]; exact .pair h k l
  | iota _ _ _ arm route len a b c =>
    rw [act,act,actApps,actInputs]
    exact .iota a b c (by simp [arm]) route (by simpa using len)
  | _ => simp only [act,List.map_cons,List.map_nil]; constructor <;> assumption

theorem star (cl : θ.Closed) {t u} (p : Star t u) : Star (θ.act t) (θ.act u) := p.map _ (par cl)
theorem join (cl : θ.Closed) {t u} (p : Join t u) : Join (θ.act t) (θ.act u) := p.map _ (par cl)

/-- Normalizing before or after the action gives convertible results. -/
theorem normalize (cl : θ.Closed) {n m t u v} (a : computeAt n t = .ok u)
    (b : computeAt m (θ.act t) = .ok v) : Join (θ.act u) v :=
  confluence (star cl (Compute.star a)) (Compute.star b)

/-! Declarations -/

theorem fieldBinding (f : Field) (key : String) :
    (θ.field f).binding (θ.fam key) = θ.binder (f.binding key) := by
  cases f <;> simp [field,Field.binding,binder,act]

def branch (θ : SigMap) (s : Branch) : Branch :=
  ⟨s.ctx.map θ.binder,s.originals.map θ.act,s.slots.map θ.act,s.recursive⟩

theorem onPush (cl : θ.Closed) (s : Branch) (bs ms) :
    θ.branch (s.push bs ms) = (θ.branch s).push (bs.map θ.binder) ms := by
  simp [branch,Branch.push,List.map_map,Function.comp_def,actLift cl,act]

theorem onArg (cl : θ.Closed) (s : Branch) (b : Binder) :
    θ.binder (s.arg b) = (θ.branch s).arg (θ.binder b) := by
  simp [binder,Branch.arg,branch,actSub cl]

theorem onIH (cl : θ.Closed) (s : Branch) (m ix) :
    θ.act (s.ih m ix) = (θ.branch s).ih (θ.act m) (ix.map θ.act) := by
  unfold Branch.ih
  rw [actApps,List.map_append,actLift cl]
  simp [List.map_map,Function.comp_def,actSub cl,actLift cl,branch,act]

theorem onGrow (cl : θ.Closed) {key m fs bits s t} (h : grow key m s fs bits = .ok t) :
    grow (θ.fam key) (θ.act m) (θ.branch s) (fs.map θ.field) bits = .ok (θ.branch t) := by
  induction fs generalizing s bits with
  | nil =>
    cases bits with
    | nil => rw [grow] at h; cases h; rfl
    | cons => simp [grow,throw] at h
  | cons f fs ih =>
    cases bits with
    | nil => simp [grow,throw] at h
    | cons bit bits =>
      cases bit with
      | false =>
        rw [grow] at h
        rw [List.map_cons,grow,fieldBinding,← onArg cl]
        have z := ih h
        rw [onPush cl] at z
        exact z
      | true =>
        cases f with
        | stored => rw [grow] at h; contradiction
        | child mode ix =>
          rw [grow] at h
          have z := ih h
          rw [onPush cl] at z
          rw [List.map_cons,field,grow]
          have e := onArg cl s ⟨mode,.fam key ix⟩
          simp only [binder,act] at e
          simp only [Binder.descend,List.map_cons,List.map_nil,Binder.index] at z ⊢
          simp only [binder,onIH cl] at z
          rw [← e]
          exact z

theorem layoutFixed (cl : θ.Closed) (bits : List Bool) :
    (layout bits).2.map θ.act = (layout bits).2 := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    have k := congrArg (List.map (lift (if b then 2 else 1))) ih
    simp only [List.map_map,Function.comp_def] at k
    simp only [layout,List.map_cons,act,List.map_map,Function.comp_def,actLift cl,k]

theorem onScope (cl : θ.Closed) {key row bits m s} (h : branchScope key row bits m = .ok s) :
    branchScope (θ.fam key) (θ.row row) bits (θ.act m) = .ok (θ.branch s) := by
  unfold branchScope buildScope at *
  rw [bindOK] at h ⊢
  obtain ⟨_,p,q⟩ := h
  refine ⟨_,onGrow cl p,?_⟩
  simp only at q ⊢
  split at q
  · rename_i k
    cases q
    simp only [Bool.and_eq_true,beq_iff_eq] at k
    simp [branch,SigMap.row,k.1.1,k.1.2,k.2,layoutFixed cl]; rfl
  · contradiction

theorem onExpected (cl : θ.Closed) (s : Branch) (key j row m) :
    θ.act (s.expected key j row m) = (θ.branch s).expected (θ.fam key) j (θ.row row) (θ.act m) := by
  have fold : ∀ (bs : Ctx) (t : Expr),
      θ.act (bs.foldl (fun t b => .pi .once b.mode b.ty t) t) =
      (bs.map θ.binder).foldl (fun t b => .pi .once b.mode b.ty t) (θ.act t) := by
    intro bs
    induction bs with
    | nil => intros; rfl
    | cons b bs ih => intro t; rw [List.foldl_cons,ih,act]; rfl
  unfold Branch.expected Branch.goal
  rw [fold,actApps,List.map_append,actLift cl]
  simp [branch,SigMap.row,act,List.map_reverse,List.map_map,Function.comp_def,actSub cl]

theorem onMotive {key l} {f f' : Family} (same : f'.indices = f.indices.map θ.act) :
    θ.act (motiveTy key f l) = motiveTy (θ.fam key) f' l := by
  have fold : ∀ (xs : List Expr) (t : Expr),
      θ.act (xs.foldr (Expr.pi .many .index) t) =
      (xs.map θ.act).foldr (Expr.pi .many .index) (θ.act t) := by
    intro xs
    induction xs <;> intros <;> simp [act, *]
  unfold motiveTy
  rw [fold,same]
  simp [act,List.map_map,Function.comp_def]

def cases (θ : SigMap) (cs : Cases) : Cases :=
  cs.map fun x => ((θ.row x.1.1,x.1.2),x.2.1,θ.act x.2.2)

theorem casesZip (rs : List Row) (p : Routes) (bs : List Expr) :
    θ.cases (rs.zipIdx.zip (p.zip bs)) = (rs.map θ.row).zipIdx.zip (p.zip (bs.map θ.act)) := by
  suffices ∀ n, θ.cases ((rs.zipIdx n).zip (p.zip bs)) =
      ((rs.map θ.row).zipIdx n).zip (p.zip (bs.map θ.act)) from this 0
  induction rs generalizing p bs with
  | nil => intro; rfl
  | cons x xs ih =>
    intro n
    cases p <;> cases bs <;> simp [cases] at ih ⊢
    exact ih _ _ _

end SigMap

namespace SigMap
variable {θ : SigMap}

theorem view (cl : θ.Closed) {a b} (v : View a b) : View (θ.act a) (θ.act b) := by
  induction v with
  | joined h => exact .joined (join cl h)
  | refl => exact .refl
  | mapped _ s ih => rw [actRun cl,actRun cl]; exact .mapped ih _

theorem converts (cl : θ.Closed) {a b} (v : Converts a b) : Converts (θ.act a) (θ.act b) := by
  induction v with
  | joined h => exact .joined (join cl h)
  | refl => exact .refl
  | mapped _ s ih => rw [actRun cl,actRun cl]; exact .mapped ih _
  | app _ _ l r => rw [act,act]; exact .app l r

/-! The identity. -/

theorem actId (t : Expr) : SigMap.act {} t = t := by
  induction t using Expr.rec (motive_2 := fun xs => xs.map (SigMap.act {}) = xs) <;>
    simp_all [SigMap.act]

theorem actUnit : SigMap.act {} = id := funext actId
theorem binderUnit : SigMap.binder {} = id := by funext b; simp [binder,actUnit]
theorem fieldUnit : SigMap.field {} = id := by
  funext x; cases x <;> simp [field,binderUnit,actUnit]
theorem rowUnit : SigMap.row {} = id := by funext r; simp [row,actUnit,fieldUnit]

end SigMap

abbrev Delta.Table := List (String × Expr)

/-- The table of definitions as an action. -/
def SigMap.table (ds : Delta.Table) : SigMap := ⟨id,fun k => (ds.lookup k).getD (.global k)⟩

theorem SigMap.actTable (ds : Delta.Table) (t : Expr) : (SigMap.table ds).act t = expand ds t := by
  induction t using Expr.rec
    (motive_2 := fun xs => xs.map (SigMap.table ds).act = xs.map (expand ds)) <;>
    simp_all [SigMap.act,expand,SigMap.table]

theorem SigMap.table_eq (ds : Delta.Table) : (SigMap.table ds).act = expand ds :=
  funext (SigMap.actTable ds)

theorem SigMap.tableCons (ds : Delta.Table) (key : String) (x : Expr) :
    SigMap.table ((key,x)::ds) = ⟨(SigMap.table ds).fam,fun k => if k = key then x else (SigMap.table ds).glob k⟩ := by
  unfold SigMap.table
  congr 1
  funext k
  by_cases h : k = key
  · simp [h]
  · have ne : (k == key) = false := beq_eq_false_iff_ne.mpr h
    simp [List.lookup_cons,h,ne]

theorem avoidsNone (t : Expr) : avoids (fun _ => false) t = true := by
  induction t using Expr.rec
    (motive_2 := fun xs => ∀ x ∈ xs, avoids (fun _ => false) x = true) <;>
    simp_all [avoids]
  rename_i mem
  rcases mem with rfl | mem
  · assumption
  · simp_all

end UK3
