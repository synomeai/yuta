import research.M1.Decision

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

def splitChecked (ok : d.audit true = .ok ()) (w : Formed d g)
    {x m t : Expr} (arg : Answer d g x)
    (motive : ∀ {g'}, Formed d g' → Answer d g' m)
    (body : ∀ {g'}, Formed d g' → Answer d g' t) :
    Answer d g (.split x m t) := by
  have inv : Has d g (.split x m t) → Needs d g (.split x m t) := fun ⟨_,j⟩ => needs j
  have sig := signature (Env.auditScoped ok)
  cases arg with
  | no bad =>
    exact .no fun h => by obtain ⟨_,_,_,_,_,j,_⟩ := inv h; exact bad ⟨_,j⟩
  | yes X j u =>
    let sn := typeSN ok w u
    have r := reaches sn
    have must : Has d g (.split x m t) → ∃ b c A B, nf X sn = .sigma b c A B := by
      intro h
      obtain ⟨_,b,c,_,_,k,p,_⟩ := inv h
      obtain ⟨_,l,z⟩ := r.1.join.symm.trans ((typeUnique ok j k).trans p)
      obtain ⟨U,V,e,_,_⟩ := z.sigma
      exact ⟨b,c,U,V,(Compute.starSettled l r.2).trans e⟩
    cases e : nf X sn with
    | sigma b c A B =>
      let P := Expr.sigma b c A B
      have red : Star X P := by unfold P; rw [← e]; exact r.1
      have ty := stepType ok u red
      have parts : TypeOf d g A ∧ TypeOf d (⟨b,A⟩::g) B := by
        obtain ⟨_,p⟩ := ty
        exact needs p
      have demands : Has d g (.split x m t) →
          TypeOf d (.index P::g) m ∧ Judges d (⟨c,B⟩::⟨b,A⟩::g) t (exposePair P m) := by
        intro h
        obtain ⟨_,_,_,_,_,k,p,⟨l,z⟩,v⟩ := inv h
        have a := (typeUnique ok k j).trans red.join
        obtain ⟨rfl,rfl,left,right⟩ := (p.symm.trans a).sigma
        exact ⟨⟨l,changeDomain sig a z⟩,(changeTwo sig left right v).conv (.joined (exposeEq a m))⟩
      have wm : Formed d (.index P::g) := by obtain ⟨_,h⟩ := ty; exact .cons w h
      have wt : Formed d (⟨c,B⟩::⟨b,A⟩::g) := by
        obtain ⟨⟨_,l⟩,⟨_,z⟩⟩ := parts
        exact .cons (.cons w l) z
      cases asSort ok wm (motive wm) with
      | no bad => exact .no fun p => bad (demands p).1
      | yes l z =>
        cases body wt with
        | no bad => exact .no fun p => bad ⟨_,(demands p).2⟩
        | yes T v h =>
          have wf := exposedType sig ty (m := m) ⟨_,z⟩
          by_cases hit : same T _ (typeSN ok wt h) (typeSN ok wt wf) = true
          · have pair := j.conv (.joined red.join)
            have good := (exactTarget ok v _ _).mp hit
            refine .yes _ (.split pair .refl z good) ⟨l,?_⟩
            simpa [UK2.subst,mapVars] using applyOne sig z pair
          · exact .no fun p => hit ((exactTarget ok v _ _).mpr (demands p).2)
    | _ => exact .no fun p => by obtain ⟨_,_,_,_,h⟩ := must p; rw [e] at h; contradiction
end M1.Total
