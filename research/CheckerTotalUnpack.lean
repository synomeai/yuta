import research.CheckerTotalDecision

namespace M1.Total
open UK2 UK3
variable {d : Env} {g : Ctx} {A B S T m t u : Expr} {b c : YutaUsage.Mode}

private def openPair (s : Expr) : Sub
  | 0 => .pack (lift 2 s) (.var 1) (.var 0)
  | i+1 => .var (i+2)

private theorem openEq (s : Expr) : exposePair s = run (openPair s) := by
  unfold exposePair run
  congr 1
  funext d i
  cases i with
  | zero =>
    simp [atDepth,openPair,mapVars,lift]
    exact (lift_add 2 d s).symm
  | succ i => simp [atDepth,openPair,mapVars,lift]

theorem exposeEq (h : Join S T) (m : Expr) :
    Join (exposePair S m) (exposePair T m) := by
  apply h.map (fun s => exposePair s m)
  intro a z e
  rw [openEq,openEq]
  apply (Par.same m).sub
  intro i
  cases i with
  | zero => exact .pack (e.shifted 2) (.same _) (.same _)
  | succ => exact .same _

theorem changeTwo (sig : Signature d) {C D} (p : Join A C) (q : Join B D)
    (h : Judges d (⟨c,B⟩::⟨b,A⟩::g) t u) :
    Judges d (⟨c,D⟩::⟨b,C⟩::g) t u := by
  have w : Maps d Expr.var (⟨c,B⟩::⟨b,A⟩::g) (⟨c,D⟩::⟨b,C⟩::g) := by
    intro i z e
    rw [idRun,id_eq]
    match i with
    | 0 =>
      simp at e; subst z
      exact .conv (.var (b := ⟨c,D⟩) rfl) (.joined (q.symm.map (lift 1) (fun h => h.shifted 1)))
    | 1 =>
      simp at e; subst z
      exact .conv (.var (b := ⟨b,C⟩) rfl) (.joined (p.symm.map (lift 2) (fun h => h.shifted 2)))
    | i+2 => exact .var e
  simpa only [idRun,id_eq] using substitution sig h w

private theorem second (B : Expr) :
    UK2.subst [.var 1] (run (up (fun i => .var (i+2))) B) = lift 1 B := by
  rw [← runPlug,runRun,← runShift]
  congr 1
  funext i
  cases i with
  | zero => simp [plug,up]
  | succ i => simp [up,lift,mapVars,plug,run,atDepth]

theorem exposedType (sig : Signature d)
    (ty : TypeOf d g (.sigma b c A B)) (mt : TypeOf d (.index (.sigma b c A B)::g) m) :
    TypeOf d (⟨c,B⟩::⟨b,A⟩::g) (exposePair (.sigma b c A B) m) := by
  let P := Expr.sigma b c A B
  obtain ⟨l,j⟩ := ty
  obtain ⟨r,z⟩ := mt
  have pk : Judges d (⟨c,B⟩::⟨b,A⟩::g) (.pack (lift 2 P) (.var 1) (.var 0)) (lift 2 P) := by
    have ty' := weaken sig (weaken sig j ⟨b,A⟩) ⟨c,B⟩
    rw [lift_add] at ty'
    have view : View (lift 2 P) (.sigma b c (lift 2 A) (run (up (fun i => .var (i+2))) B)) := by
      unfold P
      rw [← runShift,runSigma]
      exact .refl
    refine Judges.pack (l := l) (by simpa [P,lift,mapVars] using ty') view (.cons ?_ (.cons ?_ .nil))
    · rw [runEmpty,id_eq]; exact .var (b := ⟨b,A⟩) rfl
    · rw [second]; exact .var (b := ⟨c,B⟩) rfl
  have maps : Maps d (openPair P) (.index P::g) (⟨c,B⟩::⟨b,A⟩::g) := by
    intro i v e
    have shift (a : Expr) : run (openPair P) (lift 1 a) = lift 2 a := by
      rw [← runShift,runRun,← runShift]
      congr 1; funext i; simp [openPair]
    cases i with
    | zero =>
      simp at e; subst v
      rw [shift]; exact pk
    | succ i =>
      rw [← lift_add (i+1) 1,shift,lift_add]
      exact .var (i := i+2) e
  refine ⟨r,?_⟩
  rw [openEq]
  simpa only [runUniv] using substitution sig z maps
end M1.Total

namespace M1.Total
open UK2 UK3
variable {d : Env} {g : Ctx}

theorem pairScope {b c A B} (w : Formed d g) (ty : TypeOf d g (.sigma b c A B)) :
    Formed d (⟨c,B⟩::⟨b,A⟩::g) := by
  obtain ⟨_,p⟩ := ty
  obtain ⟨⟨_,l⟩,⟨_,z⟩⟩ := needs p
  exact .cons (.cons w l) z

/-- The type of a term that a `split` can open, computed once. -/
inductive PairAnswer (d : Env) (g : Ctx) (x : Expr) where
  | yes (b c : YutaUsage.Mode) (A B : Expr) (typed : Judges d g x (.sigma b c A B))
      (formed : TypeOf d g (.sigma b c A B)) (stable : StableForm (.sigma b c A B))
  | no (refute : ¬ ∃ b c A B, Judges d g x (.sigma b c A B))

def opens (ok : Basis d) (w : Formed d g) {x : Expr} (arg : Answer d g x) : PairAnswer d g x := by
  cases arg with
  | no bad => exact .no fun ⟨_,_,_,_,j⟩ => bad ⟨_,j⟩
  | yes X j u =>
    let sn := typeSN ok w u
    have r := reaches sn
    cases e : nf X sn with
    | sigma b c A B =>
      have red : Star X (.sigma b c A B) := e ▸ r.1
      exact .yes b c A B (j.conv (.joined red.join)) (stepType ok u red) (e ▸ stableOfSettled r.2)
    | _ =>
      refine .no fun ⟨b,c,A,B,k⟩ => ?_
      obtain ⟨_,l,z⟩ := r.1.join.symm.trans (uniqueByNames ok.names j k)
      obtain ⟨U,V,q,_,_⟩ := z.sigma
      have := (Compute.starSettled l r.2).trans q
      rw [e] at this; contradiction

variable {x m t A B : Expr} {b c : YutaUsage.Mode}

theorem splitPair (h : Has d g (.split x m t)) : ∃ b c A B, Judges d g x (.sigma b c A B) := by
  obtain ⟨_,j⟩ := h
  obtain ⟨_,b,c,A,B,k,p,_⟩ := needs j
  exact ⟨b,c,A,B,k.conv (.joined p)⟩

/-- What a `split` asks of its motive and body, at the computed pair type. -/
theorem splitNeeds (ok : Basis d) (j : Judges d g x (.sigma b c A B))
    (h : Has d g (.split x m t)) :
    TypeOf d (.index (.sigma b c A B)::g) m ∧
      Judges d (⟨c,B⟩::⟨b,A⟩::g) t (exposePair (.sigma b c A B) m) := by
  have sig := signature (ok.scopeOK)
  obtain ⟨_,q⟩ := h
  obtain ⟨_,_,_,_,_,k,p,⟨l,z⟩,v⟩ := needs q
  have a := uniqueByNames ok.names k j
  obtain ⟨rfl,rfl,left,right⟩ := (p.symm.trans a).sigma
  exact ⟨⟨l,changeDomain sig a z⟩,(changeTwo sig left right v).conv (.joined (exposeEq a m))⟩

def splitAnswer (ok : Basis d) (w : Formed d g) (j : Judges d g x (.sigma b c A B))
    (ty : TypeOf d g (.sigma b c A B)) (motive : SortAnswer d (.index (.sigma b c A B)::g) m)
    (body : Answer d (⟨c,B⟩::⟨b,A⟩::g) t) : Answer d g (.split x m t) := by
  have sig := signature (ok.scopeOK)
  cases motive with
  | no bad => exact .no fun p => bad (splitNeeds ok j p).1
  | yes l z =>
    cases body with
    | no bad => exact .no fun p => bad ⟨_,(splitNeeds ok j p).2⟩
    | yes T v h =>
      have wt : Formed d (⟨c,B⟩::⟨b,A⟩::g) := pairScope w ty
      have wf := exposedType sig ty (m := m) ⟨_,z⟩
      by_cases hit : same T _ (typeSN ok wt h) (typeSN ok wt wf) = true
      · have good := (exactTarget ok v _ _).mp hit
        refine .yes _ (.split j .refl z good) ⟨l,?_⟩
        simpa [UK2.subst,mapVars] using applyOne sig z j
      · exact .no fun p => hit ((exactTarget ok v _ _).mpr (splitNeeds ok j p).2)
end M1.Total
