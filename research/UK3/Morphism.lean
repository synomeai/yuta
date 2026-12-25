import research.UK3.SigMap
import research.UK3.ResourceSteps
import research.UK3.ClosedEvaluation

/-! The action of a signature morphism commutes with substitution and
reduction, and carries every typing derivation to the target signature. -/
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

/-- `θ : e ⊢ d`. A family listed in `abs` is a type hole: it has no
constructors in `d`, and any family with the same indices may fill it. -/
structure Morphism (d e : Env) (abs : String → Bool) (θ : SigMap) : Prop where
  closed : θ.Closed
  globals : ∀ a ∈ d.globals, Judges e [] (θ.glob a.name) (θ.act a.binding.ty)
  families : ∀ key f, family d key = .ok f → ∃ f', family e (θ.fam key) = .ok f' ∧
    f'.indices = f.indices.map θ.act ∧
    (if abs key then f.rows = [] else f'.rows = f.rows.map θ.row)

namespace Morphism
variable {d e : Env} {abs : String → Bool} {θ : SigMap}

theorem row (w : Morphism d e abs θ) {key} {f : Family} {j : Nat} {r : Row} (found : family d key = .ok f)
    (tag : f.rows[j]? = some r) : ∃ f', family e (θ.fam key) = .ok f' ∧
      f'.rows[j]? = some (θ.row r) := by
  obtain ⟨f',found',_,rows⟩ := w.families key f found
  refine ⟨f',found',?_⟩
  split at rows
  · simp [rows] at tag
  · simp [rows,tag]

theorem mem_zip_arm {rs : List (Row × Nat)} {p : Routes} {bs : List Expr} {z}
    (h : z ∈ rs.zip (p.zip bs)) : z.2.2 ∈ bs := (List.of_mem_zip (List.of_mem_zip h).2).2

theorem closedAny (sig : Signature e) {t a} (j : Judges e [] t a) (g : Ctx) : Judges e g t a := by
  have w : Maps e Expr.var [] g := by intro i b v; simp at v
  simpa only [idRun,id_eq] using substitution sig j w

/-- The action preserves typing: definitions, holes and linked parts at once. -/
theorem typed (w : Morphism d e abs θ) (sig : Signature e) {g t a} (j : Judges d g t a)
    (ok : avoids abs t = true) : Judges e (g.map θ.binder) (θ.act t) (θ.act a) := by
  have cl := w.closed
  induction j using Judges.rec
    (motive_2 := fun g seen bs xs _ => (∀ x ∈ xs, avoids abs x = true) →
      Inst e (g.map θ.binder) (seen.map θ.act) (bs.map θ.binder) (xs.map θ.act))
    (motive_3 := fun g key m cs _ => (∀ z ∈ cs, avoids abs z.2.2 = true) →
      Methods e (g.map θ.binder) (θ.fam key) (θ.act m) (θ.cases cs)) with
  | @var g i b h =>
    simp only [SigMap.act,SigMap.actLift cl]
    exact .var (b := θ.binder b) (by simp [h])
  | @global a i key g mem eq =>
    subst key
    rw [SigMap.act]
    exact closedAny sig (w.globals a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))) _
  | univ => simp only [SigMap.act]; exact .univ
  | pi _ _ l r =>
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [SigMap.act] at l r ⊢
    exact .pi (l ok.1) (r ok.2)
  | sigma _ _ l r =>
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [SigMap.act] at l r ⊢
    exact .sigma (l ok.1) (r ok.2)
  | lam _ _ l r =>
    simp only [avoids,Bool.and_eq_true] at ok
    simp only [SigMap.act] at l ⊢
    exact .lam (l ok.1) (r ok.2)
  | app _ v _ l r =>
    simp only [avoids,Bool.and_eq_true] at ok
    have k := SigMap.join cl v.meaning
    rw [SigMap.act] at k
    rw [SigMap.act,SigMap.actSub cl]
    exact .app (l ok.1) (.joined k) (r (by simp [ok.2]))
  | pack _ v _ l r =>
    simp only [avoids,Bool.and_eq_true] at ok
    have k := SigMap.join cl v.meaning
    simp only [SigMap.act] at k l ⊢
    exact .pack (l ok.1.1) (.joined k) (r (by simp [ok.1.2,ok.2]))
  | split _ v _ _ x m b =>
    simp only [avoids,Bool.and_eq_true] at ok
    have k := SigMap.join cl v.meaning
    simp only [SigMap.act] at k m
    rw [SigMap.actExpose cl] at b
    rw [SigMap.act,SigMap.actSub cl]
    exact .split (x ok.1.1) (.joined k) (m ok.1.2) (b ok.2)
  | @fam key f g xs found _ r =>
    obtain ⟨f',found',ix,_⟩ := w.families _ _ found
    have z := r (by simpa [avoids] using ok)
    simp only [SigMap.act]
    refine .fam found' ?_
    rw [ix]
    simpa [List.map_map,Function.comp_def,SigMap.binder,Binder.index] using z
  | @intro key f j row g xs found tag _ r =>
    obtain ⟨f',found',tag'⟩ := w.row found tag
    have z := r (by simpa [avoids] using ok)
    have h : (row.fields.map (Field.binding key)).map θ.binder =
        (θ.row row).fields.map (Field.binding (θ.fam key)) := by
      simp [SigMap.row,List.map_map,Function.comp_def,SigMap.fieldBinding]
    rw [h] at z
    have out := Judges.intro found' tag' z
    simpa [SigMap.act,SigMap.row,List.map_map,Function.comp_def,SigMap.actSub cl,List.map_reverse] using out
  | @elim key f routes bs g m lv x ty ix found routes' arms _ _ v _ hm hx hs =>
    simp only [avoids,Bool.and_eq_true,Bool.not_eq_true',List.all_map,List.all_eq_true,
      Function.comp_apply,id_eq] at ok
    obtain ⟨f',found',ix',rows⟩ := w.families _ _ found
    simp only [ok.1.1.1,Bool.false_eq_true,ite_false] at rows
    have k := SigMap.join cl v.meaning
    rw [SigMap.act] at k
    have m' := hm ok.1.1.2
    rw [SigMap.onMotive ix'] at m'
    have z := hs fun z mem => ok.1.2 _ (mem_zip_arm mem)
    rw [SigMap.casesZip,← rows] at z
    rw [SigMap.act,SigMap.actApps,List.map_append,List.map_cons,List.map_nil]
    exact .elim found' (by simpa [rows] using routes') (by simpa [rows] using arms) m' (hx ok.2) (.joined k) z
  | conv _ eq ih => exact (ih ok).cast (SigMap.join cl eq.meaning)
  | nil => exact .nil
  | cons _ _ head tail =>
    rename_i ok
    have a := head (ok _ (List.mem_cons_self ..))
    rw [SigMap.actSub cl] at a
    exact .cons a (tail fun x mem => ok x (List.mem_cons_of_mem _ mem))
  | empty => exact .empty
  | branch scope _ _ head tail =>
    rename_i ok
    have a := head (ok _ (List.mem_cons_self ..))
    rw [SigMap.onExpected cl] at a
    exact .branch (SigMap.onScope cl scope) a (tail fun x mem => ok x (List.mem_cons_of_mem _ mem))

#print axioms typed
end Morphism
end UK3
