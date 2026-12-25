import research.UK3.GlobalProof
import research.UK3.Expansion
import research.UK3.Unique

namespace UK3.Delta
open UK2

variable {ds : Table} {key : String}

def cleanRow (ds : Table) (key : String) (row : Row) :=
  (∀ field ∈ row.fields, expand ds (field.binding key).ty = (field.binding key).ty) ∧
  row.result.map (expand ds) = row.result

def cleanFamily (ds : Table) (key : String) (f : Family) :=
  f.indices.map (expand ds) = f.indices ∧ ∀ row ∈ f.rows, cleanRow ds key row

def onBinding (ds : Table) (b : Binder) : Binder := ⟨b.mode,expand ds b.ty⟩

def onBranch (ds : Table) (s : Branch) : Branch :=
  ⟨s.ctx.map (onBinding ds),s.originals.map (expand ds),s.slots.map (expand ds),s.recursive⟩

theorem expandExpose (cl : Closed ds) (a m) :
    expand ds (exposePair a m) = exposePair (expand ds a) (expand ds m) := by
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
  rw [rep,rep,expandRun cl]
  congr 1
  funext i
  cases i <;> simp [openAt,expand,expandLift cl]

theorem mappedSub (cl : Closed ds) (xs ys : List Expr) (h : ys.map (expand ds) = ys) :
    (ys.map (UK2.subst xs)).map (expand ds) =
      ys.map (UK2.subst (xs.map (expand ds))) := by
  have z := congrArg (List.map (UK2.subst (xs.map (expand ds)))) h
  rw [← z]
  simp only [List.map_map,Function.comp_def,expandSub cl]

theorem onPush (cl : Closed ds) (s : Branch) (bs ms) :
    onBranch ds (s.push bs ms) = (onBranch ds s).push (bs.map (onBinding ds)) ms := by
  simp [onBranch,Branch.push,List.map_map,Function.comp_def,expandLift cl,expand]

theorem onArg (cl : Closed ds) (s : Branch) (b : Binder) (h : expand ds b.ty = b.ty) :
    onBinding ds (s.arg b) = (onBranch ds s).arg b := by
  simp [onBinding,Branch.arg,onBranch,expandSub cl,h]

theorem onIH (cl : Closed ds) (s : Branch) (m ix) (h : List.map (expand ds) ix = ix) :
    expand ds (s.ih m ix) = (onBranch ds s).ih (expand ds m) ix := by
  unfold Branch.ih
  rw [expandApps,List.map_append,expandLift cl]
  have sub := mappedSub cl s.originals ix h
  have z := congrArg (List.map (lift 1)) sub
  simp only [List.map_map,Function.comp_def,expandSub cl] at z
  simp only [List.map_map,Function.comp_def,expandSub cl,expandLift cl,onBranch,
    List.length_map,List.map_cons,List.map_nil,expand,z]

theorem onGrow (cl : Closed ds) {fs bits s t m}
    (h : grow key m s fs bits = .ok t)
    (fix : ∀ field ∈ fs, expand ds (Field.binding key field).ty = (field.binding key).ty) :
    grow key (expand ds m) (onBranch ds s) fs bits = .ok (onBranch ds t) := by
  induction fs generalizing s bits with
  | nil =>
    cases bits with
    | nil => rw [grow] at h ⊢; cases h; rfl
    | cons => simp [grow,throw] at h
  | cons f fs ih =>
    have first := fix f (List.mem_cons_self ..)
    have rest := fun x hx => fix x (List.mem_cons_of_mem _ hx)
    cases bits with
    | nil => simp [grow,throw] at h
    | cons bit bits =>
      cases bit with
      | false =>
        rw [grow] at h ⊢
        have z := ih h rest
        rw [onPush cl,List.map_cons,onArg cl _ _ first,List.map_nil] at z
        exact z
      | true =>
        cases f with
        | stored => rw [grow] at h; contradiction
        | child mode ix =>
          rw [grow] at h ⊢
          have z := ih h rest
          simp only [Field.binding,expand,Expr.fam.injEq,true_and] at first
          rw [onPush cl] at z
          simp only [Binder.descend,List.map_cons,List.map_nil,onBinding,Branch.arg,
            Binder.index,expandSub cl,expand,first,onIH cl _ _ _ first] at z ⊢
          exact z

theorem layoutFixed (cl : Closed ds) (bits : List Bool) :
    (layout bits).2.map (expand ds) = (layout bits).2 := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    have k := congrArg (List.map (lift (if b then 2 else 1))) ih
    simp only [List.map_map,Function.comp_def] at k
    simp only [layout,List.map_cons,expand,List.map_map,Function.comp_def,expandLift cl,k]

theorem onScope (cl : Closed ds) {row bits m s} (fix : cleanRow ds key row)
    (h : branchScope key row bits m = .ok s) :
    branchScope key row bits (expand ds m) = .ok (onBranch ds s) := by
  unfold branchScope buildScope at *
  rw [bindOK] at h ⊢
  obtain ⟨_,p,q⟩ := h
  refine ⟨_,onGrow cl p fix.1,?_⟩
  simp only at q ⊢
  split at q
  · rename_i k
    cases q
    simp only [Bool.and_eq_true,beq_iff_eq] at k
    simp [onBranch,k.1.1,k.1.2,k.2,layoutFixed cl]; rfl
  · contradiction

theorem onExpected (cl : Closed ds) {row} (fix : cleanRow ds key row) (s : Branch) (j m) :
    expand ds (s.expected key j row m) = (onBranch ds s).expected key j row (expand ds m) := by
  have fold : ∀ (bs : Ctx) (t : Expr),
      expand ds (bs.foldl (fun t b => .pi .once b.mode b.ty t) t) =
      (bs.map (onBinding ds)).foldl (fun t b => .pi .once b.mode b.ty t) (expand ds t) := by
    intro bs
    induction bs with
    | nil => intros; rfl
    | cons b bs ih => intro t; rw [List.foldl_cons,ih,expand]; rfl
  unfold Branch.expected Branch.goal
  rw [fold,expandApps,List.map_append,mappedSub cl _ _ fix.2,expandLift cl]
  simp [onBranch,expand,List.map_reverse]

theorem onMotive {f l} (fix : cleanFamily ds key f) :
    expand ds (motiveTy key f l) = motiveTy key f l := by
  have fold : ∀ (xs : List Expr) (t : Expr),
      expand ds (xs.foldr (Expr.pi .many .index) t) =
      (xs.map (expand ds)).foldr (Expr.pi .many .index) (expand ds t) := by
    intro xs
    induction xs <;> intros <;> simp [expand, *]
  unfold motiveTy
  rw [fold,fix.1]
  simp [expand,List.map_map,Function.comp_def]

def onCases (ds : Table) (cs : Cases) : Cases :=
  cs.map fun x => (x.1,x.2.1,expand ds x.2.2)

theorem casesZip (ds : Table) (rs : List (Row × Nat)) (p : Routes) (bs : List Expr) :
    onCases ds (rs.zip (p.zip bs)) = rs.zip (p.zip (bs.map (expand ds))) := by
  induction rs generalizing p bs with
  | nil => rfl
  | cons x xs ih =>
    cases p <;> cases bs <;> simp [onCases] at ih ⊢
    exact ih _ _

theorem translate {d : Env} (cl : Closed ds) (im : Images d ds)
    (sig : Signature {d with globals := []})
    (data : ∀ key f, family d key = .ok f → cleanFamily ds key f)
    {g t a} (j : Judges d g t a) :
    Judges {d with globals := []} (g.map (onBinding ds)) (expand ds t) (expand ds a) := by
  induction j using Judges.rec
    (motive_2 := fun g seen bs xs _ =>
      Inst {d with globals := []} (g.map (onBinding ds)) (seen.map (expand ds))
        (bs.map (onBinding ds)) (xs.map (expand ds)))
    (motive_3 := fun g key m cs _ => (∀ z ∈ cs, cleanRow ds key z.1.1) →
      Methods {d with globals := []} (g.map (onBinding ds)) key (expand ds m) (onCases ds cs)) with
  | @var g i b e =>
    simp only [expand,expandLift cl]
    exact .var (b := onBinding ds b) (by simp [e])
  | @global e i key g mem eq =>
    subst key
    have h := im e (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem))
    have w : Maps {d with globals := []} Expr.var [] (g.map (onBinding ds)) := by
      intro i b v; simp at v
    simpa only [idRun,id_eq] using substitution sig h w
  | univ => simp only [expand]; exact .univ
  | pi _ _ l r =>
    simp only [expand] at l r ⊢
    exact .pi l r
  | sigma _ _ l r =>
    simp only [expand] at l r ⊢
    exact .sigma l r
  | lam _ _ l r =>
    simp only [expand] at l ⊢
    exact .lam l r
  | app _ v _ l r =>
    have k := expandJoin cl v.meaning
    rw [expand] at k
    rw [expand,expandSub cl]
    exact .app l (.joined k) r
  | pack _ v _ l r =>
    have k := expandJoin cl v.meaning
    simp only [expand] at k l ⊢
    exact .pack l (.joined k) r
  | split _ v _ _ x m e =>
    have k := expandJoin cl v.meaning
    simp only [expand] at k m
    rw [expandExpose cl] at e
    rw [expand,expandSub cl]
    exact .split x (.joined k) m e
  | @fam key f g xs found _ r =>
    have h : (f.indices.map Binder.index).map (onBinding ds) = f.indices.map Binder.index := by
      have z := congrArg (List.map Binder.index) (data _ _ found).1
      rw [List.map_map] at z ⊢; exact z
    rw [h] at r
    simp only [expand]
    exact .fam found r
  | @intro key f j row g xs found tag _ r =>
    have fix := (data _ _ found).2 _ (List.mem_of_getElem? tag)
    have h : (row.fields.map (Field.binding key)).map (onBinding ds) =
        row.fields.map (Field.binding key) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro field mem
      simp only [Function.comp_apply,onBinding,fix.1 _ mem]
    rw [h] at r
    rw [expand,expand,mappedSub cl _ _ fix.2,List.map_reverse]
    exact .intro found tag r
  | elim found routes arms _ _ v _ m x methods =>
    have fix := data _ _ found
    have k := expandJoin cl v.meaning
    rw [expand] at k
    rw [onMotive fix] at m
    have z := methods (fun _ mem => fix.2 _
      (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.of_mem_zip mem).1)))
    rw [casesZip] at z
    rw [expand,expandApps,List.map_append,List.map_cons,List.map_nil]
    exact .elim found routes (by simpa) m x (.joined k) z
  | conv _ eq ih => exact ih.cast (expandJoin cl eq.meaning)
  | nil => exact .nil
  | cons _ _ head tail => rw [expandSub cl] at head; exact .cons head tail
  | empty => exact .empty
  | @branch key row bits m b g arm j rest scope _ _ head tail =>
    rename_i loc
    have fix := loc _ (List.mem_cons_self ..)
    rw [onExpected cl fix] at head
    exact .branch (onScope cl fix scope) head (tail (fun x hx => loc x (List.mem_cons_of_mem _ hx)))
#print axioms translate
end UK3.Delta
