import research.UK3.Normalization

namespace M1.Total
open UK2 UK3

-- Bounds occur only inside Prop. Neither a bound nor the old evaluator runs.
def Result (t : Expr) := {w : Expr // ∃ n, norm n t = .ok w}
def Results (xs : List Expr) := {ys : List Expr // ∃ n, xs.mapM (norm n) = .ok ys}

def each : (xs : List Expr) → (∀ x ∈ xs, Result x) → Results xs
  | [],_ => ⟨[],0,rfl⟩
  | x::xs,f =>
    let y := f x (by simp)
    let ys := each xs (fun a e => f a (List.mem_cons_of_mem _ e))
    ⟨y.val :: ys.val,by
      obtain ⟨i,p⟩ := y.property
      obtain ⟨j,q⟩ := ys.property
      exact ⟨max i j,by simp [List.mapM_cons,normMonotone p (Nat.le_max_left i j),
        mapMMonotone q (Nat.le_max_right i j),Bind.bind,Except.bind,pure,Except.pure]⟩⟩

abbrev Rec (t : Expr) := ∀ u, Relation.TransGen Below u t → Result u

def child {t u : Expr} (recur : Rec t) (e : Child u t) :=
  recur u (.single (.inr e))

theorem smaller {t z v : Expr} (r : Reds t z) (e : step z = some v) :
    Relation.TransGen Below v t := by
  have aux : ∀ {a c}, Reds a c → Red c v → Relation.TransGen Below v a := by
    intro a c h
    induction h with
    | refl => exact fun l => .single (.inl l)
    | cons x _ ih => exact fun l => .tail (ih l) (.inl x)
  exact aux r (headRed e)

def finish {t : Expr} (recur : Rec t) (z : Expr) (r : Reds t z) :
    {w : Expr // ∃ b, ∀ n ≥ b, (match step z with
       | some v => norm n v | _ => pure z) = .ok w} :=
  match h : step z with
  | none => ⟨z,0,fun _ _ => rfl⟩
  | some v =>
    let w := recur v (smaller r h)
    ⟨w.val,by
      obtain ⟨i,p⟩ := w.property
      exact ⟨i,fun _ le => normMonotone p le⟩⟩

theorem reduced {t} (r : Result t) : Reds t r.val := by
  obtain ⟨_,h⟩ := r.property
  exact (normStar h).reds

theorem reducedList {xs} (r : Results xs) : RedsL xs r.val := by
  obtain ⟨_,h⟩ := r.property
  exact mapMReds h

def visit (t : Expr) (recur : Rec t) : Result t := by
  cases e : step t with
  | some u =>
    let w := recur u (.single (.inl (headRed e)))
    refine ⟨w.val,?_⟩
    obtain ⟨i,p⟩ := w.property
    exact ⟨i+1,by rw [norm.eq_def]; simp only [e]; exact p⟩
  | none =>
    cases t with

    | univ l => exact ⟨.univ l,1,by rw [norm.eq_def]; rfl⟩
    | var i => exact ⟨.var i,1,by rw [norm.eq_def]; rfl⟩
    | global k => exact ⟨.global k,1,by rw [norm.eq_def]; rfl⟩
    | pi k b a t =>
      let x := child recur .piL
      let y := child recur .piR
      let w := finish recur (.pi k b x.val y.val)
        (((reduced x).map (fun w => .pi _ _ w _) .piL).trans
          ((reduced y).map (fun w => .pi _ _ _ w) .piR))
      refine ⟨w.val,?_⟩
      obtain ⟨i,p⟩ := x.property
      obtain ⟨j,q⟩ := y.property
      obtain ⟨l,f⟩ := w.property
      refine ⟨max i (max j l)+1,?_⟩
      rw [norm.eq_def]; simp only [e,bindOK,pureOK]
      exact ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,rfl,f l (Nat.le_refl l)⟩
    | sigma k b a t =>
      let x := child recur .sigmaL
      let y := child recur .sigmaR
      let w := finish recur (.sigma k b x.val y.val)
        (((reduced x).map (fun w => .sigma _ _ w _) .sigmaL).trans
          ((reduced y).map (fun w => .sigma _ _ _ w) .sigmaR))
      refine ⟨w.val,?_⟩
      obtain ⟨i,p⟩ := x.property
      obtain ⟨j,q⟩ := y.property
      obtain ⟨l,f⟩ := w.property
      refine ⟨max i (max j l)+1,?_⟩
      rw [norm.eq_def]; simp only [e,bindOK,pureOK]
      exact ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,rfl,f l (Nat.le_refl l)⟩
    | lam k b a t =>
      let x := child recur .lamL
      let y := child recur .lamR
      let w := finish recur (.lam k b x.val y.val)
        (((reduced x).map (fun w => .lam _ _ w _) .lamL).trans
          ((reduced y).map (fun w => .lam _ _ _ w) .lamR))
      refine ⟨w.val,?_⟩
      obtain ⟨i,p⟩ := x.property
      obtain ⟨j,q⟩ := y.property
      obtain ⟨l,f⟩ := w.property
      refine ⟨max i (max j l)+1,?_⟩
      rw [norm.eq_def]; simp only [e,bindOK,pureOK]
      exact ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,rfl,f l (Nat.le_refl l)⟩
    | app a t =>
      let x := child recur .appL
      let y := child recur .appR
      let w := finish recur (.app x.val y.val)
        (((reduced x).map (fun w => .app w _) .appL).trans
          ((reduced y).map (fun w => .app _ w) .appR))
      refine ⟨w.val,?_⟩
      obtain ⟨i,p⟩ := x.property
      obtain ⟨j,q⟩ := y.property
      obtain ⟨l,f⟩ := w.property
      refine ⟨max i (max j l)+1,?_⟩
      rw [norm.eq_def]; simp only [e,bindOK,pureOK]
      refine ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,rfl,f _ ?_⟩
      omega
    | pack s a t =>
      let x := child recur .packS
      let y := child recur .packL
      let z := child recur .packR
      let w := finish recur (.pack x.val y.val z.val)
        ((((reduced x).map (fun w => .pack w _ _) .packS).trans
          ((reduced y).map (fun w => .pack _ w _) .packL)).trans
          ((reduced z).map (fun w => .pack _ _ w) .packR))
      refine ⟨w.val,?_⟩
      obtain ⟨i,p⟩ := x.property
      obtain ⟨j,q⟩ := y.property
      obtain ⟨k,r⟩ := z.property
      obtain ⟨l,f⟩ := w.property
      refine ⟨max i (max j (max k l))+1,?_⟩
      rw [norm.eq_def]; simp only [e,bindOK,pureOK]
      exact ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,normMonotone r (by omega),
        _,rfl,f l (Nat.le_refl l)⟩
    | split s a t =>
      let x := child recur .splitX
      let y := child recur .splitM
      let z := child recur .splitT
      let w := finish recur (.split x.val y.val z.val)
        ((((reduced x).map (fun w => .split w _ _) .splitX).trans
          ((reduced y).map (fun w => .split _ w _) .splitM)).trans
          ((reduced z).map (fun w => .split _ _ w) .splitT))
      refine ⟨w.val,?_⟩
      obtain ⟨i,p⟩ := x.property
      obtain ⟨j,q⟩ := y.property
      obtain ⟨k,r⟩ := z.property
      obtain ⟨l,f⟩ := w.property
      refine ⟨max i (max j (max k l))+1,?_⟩
      rw [norm.eq_def]; simp only [e,bindOK,pureOK]
      refine ⟨_,normMonotone p (by omega),_,normMonotone q (by omega),_,normMonotone r (by omega),
        _,rfl,f _ ?_⟩
      omega
    | fam key xs =>
      let ys := each xs (fun x m => child recur (.fam m))
      let w := finish recur (.fam key ys.val) (reducedList ys (.fam key) .fam)
      refine ⟨w.val,?_⟩
      obtain ⟨i,p⟩ := ys.property
      obtain ⟨l,f⟩ := w.property
      refine ⟨max i l+1,?_⟩
      rw [norm.eq_def]; simp only [e,bindOK,pureOK]
      exact ⟨_,mapMMonotone p (by omega),_,rfl,f l (Nat.le_refl l)⟩
    | intro key j xs =>
      let ys := each xs (fun x m => child recur (.intro m))
      let w := finish recur (.intro key j ys.val) (reducedList ys (.intro key j) .intro)
      refine ⟨w.val,?_⟩
      obtain ⟨i,p⟩ := ys.property
      obtain ⟨l,f⟩ := w.property
      refine ⟨max i l+1,?_⟩
      rw [norm.eq_def]; simp only [e,bindOK,pureOK]
      exact ⟨_,mapMMonotone p (by omega),_,rfl,f l (Nat.le_refl l)⟩
    | elim key ps m bs t =>
      let x := child recur .elimM
      let ys := each bs (fun x m => child recur (.elimB m))
      let z := child recur .elimX
      let w := finish recur (.elim key ps x.val ys.val z.val)
        ((((reduced x).map (fun w => .elim _ _ w _ _) .elimM).trans
          (reducedList ys (fun w => .elim _ _ _ w _) .elimB)).trans
          ((reduced z).map (fun w => .elim _ _ _ _ w) .elimX))
      refine ⟨w.val,?_⟩
      obtain ⟨i,p⟩ := x.property
      obtain ⟨j,q⟩ := ys.property
      obtain ⟨k,r⟩ := z.property
      obtain ⟨l,f⟩ := w.property
      refine ⟨max i (max j (max k l))+1,?_⟩
      rw [norm.eq_def]; simp only [e,bindOK,pureOK]
      refine ⟨_,normMonotone p (by omega),_,mapMMonotone q (by omega),_,normMonotone r (by omega),
        _,rfl,f _ ?_⟩
      omega

def compute (t : Expr) (sn : SN t) : Result t :=
  WellFounded.fixF (C := Result) visit t sn.below.transGen

def nf (t : Expr) (sn : SN t) : Expr := (compute t sn).val

theorem agrees {t u n} (sn : SN t) (e : norm n t = .ok u) : nf t sn = u := by
  obtain ⟨_,p⟩ := (compute t sn).property
  exact normUnique p e

#print axioms nf
#print axioms agrees
end M1.Total
