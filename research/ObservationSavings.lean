import research.DependentObservation

/-! When can checked tests combine savings? Fixed elimination premises
admit a least bill. Changing the term while preserving a syntactic
observation can invalidate that conclusion, even in a two-slot context. -/
namespace Yuta.DependentObservation
open Term Admission Typing Metatheory Minimality
open scoped Minimality.Facts

namespace Elimination
open YutaUsage (rank Q)
variable {ps : Bills} {u : Uses} {i : Nat} {c : Fin 2}

-- Adapt the channel argument from ExecutionCommon/BillMinimal to the current kernel.
abbrev plans (ps : Bills) := ps.map fun p => (p.1,(⟨.univ 0,p.2⟩ : Info))

private theorem zeroIff : cost (plans ps) i c = 0 ↔ ∀ p ∈ ps, (p.2 i).get c = 0 := by
  unfold cost
  have e : ((plans ps).all fun p => (p.2.use i).get c == 0) = true ↔
      ∀ p ∈ ps, (p.2 i).get c = 0 := by simp [plans]
  rw [← e]
  split
  · rename_i yes; exact ⟨fun _ => yes,fun _ => rfl⟩
  · rename_i no
    split <;> simp_all [show (0 : Q) = .none from rfl,show (1 : Q) = .once from rfl]

private theorem fairMin (b : Bill ps u) :
    Usage.Small (cost (plans ps) i c) ((u i).get c) := by
  have eq : rank ((u i).get c) ≤ 1 → cost (plans ps) i c = (u i).get c := by
    intro le
    cases k : (u i).get c with
    | none =>
      apply zeroIff.mpr
      intro p h
      have a := b.pays h i c le
      rw [k] at a
      simp [rank] at a
      revert a
      cases (p.2 i).get c <;> decide
    | once =>
      obtain ⟨⟨p,mem⟩,one⟩ := (b i c).2 k
      have nz : ¬ ((plans ps).all fun p => (p.2.use i).get c == 0) = true := by
        simp only [List.all_eq_true,plans,List.forall_mem_map]
        intro all
        have bad : (p.2 i).get c = 0 := eq_of_beq (all p mem)
        change (p.2 i).get c = 1 at one
        rw [one] at bad; cases bad
      unfold cost
      rw [ite_eq_right nz]
      apply ite_eq_left
      apply List.all_eq_true.mpr
      intro q h
      obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
      have h := b.pays mem i c le
      rw [k] at h
      simpa [rank] using h
    | many => rw [k] at le; contradiction
  refine ⟨?_,eq⟩
  by_cases h : rank ((u i).get c) ≤ 1
  · rw [eq h]; exact Nat.le_refl _
  exact Nat.le_trans (YutaUsage.rank_le _) (Nat.lt_of_not_ge h)

/-- The executable charge is below every legal total, even on recursive arms. -/
theorem least (b : Bill ps u) : Within (spent ps) u := by
  intro i c
  have l := fairMin (i := i) (c := 0) b
  have r := fairMin (i := i) (c := 1) b
  change Usage.Small ((Term.charge (plans ps) i).get c) ((u i).get c)
  simp only [Term.charge]
  split
  · match c with | 0 => exact l | 1 => exact r
  · rename_i fail
    have pos : rank (cost (plans ps) i 0) ≠ 0 := by
      intro z
      have e : cost (plans ps) i 0 = 0 := YutaUsage.rank_injective z
      have e' : cost (plans ps) i 1 = 0 := by
        apply zeroIff.mpr
        intro p h
        have ord := (p.2 i).ordered 0 1 (by decide)
        rw [zeroIff.mp e p h] at ord
        exact YutaUsage.rank_injective (Nat.le_antisymm ord (Nat.zero_le _))
      exact fail (by rw [e,e']; exact Nat.le_refl _)
    have hi : 1 < rank ((u i).get c) := by
      have a := r.1
      have d := (u i).ordered c 1 (by omega)
      omega
    exact ⟨Nat.le_trans (YutaUsage.rank_le _) hi,fun h => absurd h (Nat.not_le.mpr hi)⟩

/-- Savings shared by the scrutinee and all matching branches survive
aggregation. The new total respects each old budget independently. -/
theorem refine {qs : Bills} {x y v : Uses} (scrut : Within x y)
    (arms : Usage.Lighter qs ps) (old : Bill ps v) :
    Within (plus x (spent qs)) (plus y v) :=
  Usage.add scrut (least (arms.bill old))

/-- For fixed branches and scrutinee, the least charge is attainable, and
keeps every budget that admitted a legal total. -/
theorem elimLeast {d : Column} {g : Ctx} {key : String} {f : Decl} {x m : Expr}
    {p : List (List Bool)} {bs : List Expr} {v : Uses}
    (found : d.sig.find key = some f) (routes : p.length = f.shape.rows.length)
    (len : bs.length = f.shape.rows.length) (scrut : Spends d g x u)
    (arms : Alternatives d g f.params key (f.shape.rows.zipIdx.zip (p.zip bs)) ps)
    (bill : Bill ps v) (budget : Budget (resources d g) (plus u v)) :
    Spends d g (.elim key p m bs x) (plus u (spent ps)) ∧
    Least (fun w => Budget (resources d g) w ∧ ∃ k, Bill ps k ∧ w = plus u k)
      (charge (resources d g).length) (plus u (spent ps)) := by
  refine ⟨.elim found routes len scrut arms (spentBill _),
    ⟨budget.within (Usage.add (Usage.self _) (least bill)),_,spentBill _,rfl⟩,?_⟩
  rintro _ ⟨_,k,h,rfl⟩
  exact (charge_iff _).mpr fun i c => (Usage.add (Usage.self u) (least h) i.val c).1

#print axioms refine
#print axioms least
#print axioms elimLeast
end Elimination

namespace Trade
variable {D : Fams}
abbrev B : Binder := ⟨.reuse,.univ 1⟩
abbrev ctx : Ctx := [B,B]
abbrev sigTy := Expr.sigma .linear .index (.univ 1) (.univ 1)
abbrev scope : Yuta.Admission.Scope := ⟨[.reuse,.reuse],ctx,.var⟩

def read (_ t : Expr) (z : Expr) : Prop :=
  ∃ a b, t = .pack sigTy a b ∧ (z = a ∨ z = b)

def answer (x : Input D ctx) (z : Expr) := z = x.val 0 ∨ z = x.val 1

private theorem ty (i : Fin 2) : Types D.sig ctx (.var i.val) (.univ 1) := by
  have h : ctx[i.val]? = some B := by match i with | 0 | 1 => rfl
  simpa [lift,B,mapVars] using (Derivation.var (d := D.sig) (resolve := Selected) (conversion := true) h)

theorem stands : Stands D scope := by
  refine ⟨.cons (.cons .nil (.univ (l := 1))) (.univ (l := 1)),?_⟩
  exact fun i h => ⟨⟨_,ty (D := D) ⟨i,h⟩⟩,.var⟩

private theorem budget (i : Fin 2) (A : Expr) : Budget [⟨.reuse,A⟩,⟨.reuse,A⟩] (delta i.val) := by
  rintro (_|(_|k)) b h <;> simp at h <;> subst b
  all_goals match i with
  | 0 | 1 => first | exact (by decide : YutaUsage.Fits .reuse 0)
                   | exact (by decide : YutaUsage.Fits .reuse 1)

def test (closed : D.sig.holes = []) (i j : Fin 2) : Test D ctx (delta i.val) where
  names := scope.names
  sub := scope.sub
  body := .pack sigTy (.var i.val) (.var j.val)
  result := sigTy
  bill := delta i.val
  checked := by
    refine ⟨?_,?_,budget i (.univ 0)⟩
    · change Types D.sig ctx (.pack sigTy (.var i.val) (.var j.val)) sigTy
      exact .pack (.sigma .univ .univ) (.refl _)
        (.cons (by simpa [subst,mapVars] using ty (D := D) i)
          (.cons (by simpa [subst,mapVars] using ty (D := D) j) .nil))
    · have e : Demand.logical.pack .linear .index (delta i.val) (delta j.val) = delta i.val := by
        change plus (times 1 _) (times 0 _) = _
        rw [zeroScale,plusZero]
        exact funext fun _ => YutaUsage.Rig.om _
      rw [← e]
      exact .usePack (b := .linear) (c := .index) (l := .univ 1) (r := .univ 1) (.refl _)
        (.useSigma (by intro h; contradiction) (by intro h; contradiction) .useUniv .useUniv)
        (.useVar i.isLt) (.useVar j.isLt) (by intro h; contradiction) (by intro h; contradiction)
  spent := by
    change Spends _ ctx (.pack sigTy (.var i.val) (.var j.val)) _
    have e : plus (times 1 (delta i.val)) (plus (times 0 zero) zero) = delta i.val := by
      rw [zeroScale,plusZero,plusZero]; exact funext fun _ => YutaUsage.Rig.om _
    rw [← e]
    exact .pack (b := .linear) (c := .index) (l := .univ 1) (r := .univ 1)
      (by rw [flatView,SigMap.actUnit]; exact .refl _)
      (.cons (b := .linear) (u := delta i.val) (fun _ => .var (b := B) (by match i with | 0 | 1 => rfl))
        (.cons (b := .index) (u := zero) (fun h => by contradiction) .nil))
  budget := by simpa [frame,resources,flat,closed] using budget i (.univ 1)

private def both (a : Expr) (ty : Types D.sig [] a (.univ 1)) (sh : Shown D [] a) :
    Input D ctx := by
  refine ⟨fun _ => a,?_,.nil,?_,fun _ _ => sh⟩
  · rintro (_|(_|i)) b h <;> simp [ctx] at h <;> subst b <;> simpa [B,lift,mapVars,runUniv] using ty
  · rintro (_|(_|i)) h <;> simp [marks,ctx,B] at h <;> cases h

private theorem works (closed : D.sig.holes = []) (i j : Fin 2) :
    realizes read D ctx (fun x z => z = x.val i.val ∨ z = x.val j.val) (delta i.val) := by
  refine ⟨test closed i j,fun x => ?_⟩
  funext z
  apply propext
  simp [see,read,valueAt,test,place,runPack,sigTy,runSigma,runUniv,runVar]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact h
  · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩

abbrev other := Expr.pi .once .index (.univ 0) (.univ 0)

private theorem shape {t b c : Expr}
    (h : run (fun _ => .univ 0) t = .pack sigTy (.univ 0) b)
    (k : run (fun _ => other) t = .pack sigTy other c) :
    ∃ a i y, t = .pack a (.var i) y ∧ run (fun _ => .univ 0) a = sigTy := by
  cases t <;> simp [run,mapVars,atDepth,lift] at h
  rename_i a x y
  rw [runPack] at k
  have l := (Expr.pack.inj k).2.1
  obtain ⟨ha,hx,_⟩ := h
  cases x <;> simp [run,mapVars,atDepth,lift,other] at hx l
  exact ⟨_,_,_,rfl,ha⟩

private theorem charged {v : Uses} (q : Test D ctx v) {b c : Expr}
    (h : run (fun _ => .univ 0) (place q.sub q.body) = .pack sigTy (.univ 0) b)
    (k : run (fun _ => other) (place q.sub q.body) = .pack sigTy other c) :
    ∃ i : Fin 2, (∃ a y, place q.sub q.body = .pack a (.var i.val) y) ∧
      1 ≤ YutaUsage.rank ((v i.val).get 1) := by
  obtain ⟨a,i,y,eq,ha⟩ := shape h k
  have s := q.spent
  rw [eq] at s
  cases s with
  | pack join args =>
    rw [flatView,SigMap.actUnit] at join
    have j := join.runBoth (fun _ => .univ 0)
    rw [id_eq,ha,runSigma] at j
    obtain ⟨rfl,rfl,_⟩ := j.sigma
    cases args with
    | cons first rest =>
      cases first rfl with
      | var atI =>
        have hi : i < 2 := (List.getElem?_eq_some_iff.mp atI).choose
        refine ⟨⟨i,hi⟩,⟨a,y,eq⟩,?_⟩
        simp [plus,times,delta,YutaUsage.Grant.weight,YutaUsage.Grant.linear,YutaUsage.Rig.om]
        exact YutaUsage.Q.le_add 1 _

private theorem forces {v : Uses} (h : realizes read D ctx answer v) :
    ∃ i : Fin 2, 1 ≤ YutaUsage.rank ((v i.val).get 1) := by
  obtain ⟨q,hq⟩ := h
  have diag (z : Expr) (ty : Types D.sig [] z (.univ 1)) (sh : Shown D [] z) :
      run (fun _ => z) (place q.sub q.body) = .pack sigTy z z := by
    let x := both z ty sh
    have e : ∀ a, read (resultAt q x) (valueAt q x) a ↔ a = z :=
      fun a => (Iff.of_eq (congrFun (hq x) a)).trans (Iff.of_eq (or_self (a = z)))
    obtain ⟨a,b,p,_⟩ := (e z).mpr rfl
    have ha := (e a).mp ⟨a,b,p,.inl rfl⟩
    have hb := (e b).mp ⟨a,b,p,.inr rfl⟩
    rw [ha,hb] at p
    exact p
  obtain ⟨i,_,paid⟩ := charged q (diag _ .univ .univ)
    (diag other (.pi .univ .univ) (.pi (by intro h; contradiction) .univ .univ))
  exact ⟨i,paid⟩

/-- The only observable data here are the unordered components of a
syntactic pair, before erasing index fields. -/
theorem noLeast (closed : D.sig.holes = []) :
    let P := realizes read D ctx answer
    P (delta 0) ∧ P (delta 1) ∧ ¬ ∃ w, Least P (charge (frame D.sig ctx).length) w := by
  intro P
  have l : P (delta 0) := works closed 0 1
  have r : P (delta 1) := by
    obtain ⟨t,h⟩ := works closed 1 0
    refine ⟨t,fun x => ?_⟩
    exact (h x).trans (funext fun z => propext or_comm)
  refine ⟨l,r,?_⟩
  rintro ⟨w,hw⟩
  obtain ⟨i,forced⟩ := forces hw.1
  have fr : frame D.sig ctx = ctx := by simp [frame,resources,flat,closed]
  rw [fr] at hw
  match i with
  | 0 => exact Nat.not_succ_le_zero 0 (Nat.le_trans forced ((charge_iff _).mp (hw.2 _ r) 0 1))
  | 1 => exact Nat.not_succ_le_zero 0 (Nat.le_trans forced ((charge_iff _).mp (hw.2 _ l) 1 1))

#print axioms stands
#print axioms noLeast

def first (_ t : Expr) (z : Expr) := ∃ b, t = .pack sigTy z b

/-- When only the first field of this pair is inspected, the indicated
input is necessary and sufficient, over the full class of checked tests. -/
theorem firstLeast (closed : D.sig.holes = []) :
    Least (realizes first D ctx (fun x z => z = x.val 0))
      (charge (frame D.sig ctx).length) (delta 0) := by
  constructor
  · refine ⟨test closed 0 1,fun x => ?_⟩
    funext z
    exact propext (by simp [see,first,valueAt,test,place,runPack,sigTy,runSigma,runUniv,runVar,eq_comm])
  rintro v ⟨q,h⟩
  have obs (x : Input D ctx) : ∃ b, valueAt q x = .pack sigTy (x.val 0) b :=
    (Iff.of_eq (congrFun (h x) (x.val 0))).mpr rfl
  obtain ⟨_,lo⟩ := obs (both _ .univ .univ)
  obtain ⟨_,hi⟩ := obs (both other (.pi .univ .univ) (.pi (by intro h; contradiction) .univ .univ))
  obtain ⟨i,⟨a,y,e⟩,paid⟩ := charged q lo hi
  let mix : Input D ctx := by
    refine ⟨fun i => if i = 0 then other else .univ 0,?_,.nil,?_,?_⟩
    · rintro (_|(_|i)) b m <;> simp [ctx] at m <;> subst b <;> simp [lift,mapVars,runUniv]
      · exact .pi .univ .univ
      · exact .univ
    · rintro (_|(_|i)) m <;> simp [marks,ctx,B] at m <;> cases m
    · intro j _
      split
      · exact .pi (by intro h; contradiction) .univ .univ
      · exact .univ
  obtain ⟨_,p⟩ := obs mix
  unfold valueAt at p
  rw [e,runPack,runVar] at p
  have same := (Expr.pack.inj p).2.1
  have eq : i = 0 := by match i with | 0 => rfl | 1 => cases same
  subst i
  apply (charge_iff _).mpr
  intro j c
  by_cases z : j.val = 0
  · rw [z]
    exact Nat.le_trans paid ((v 0).ordered c 1 (by omega))
  · simp [delta,Ne.symm z,YutaUsage.rank]

#print axioms firstLeast

end Trade
end Yuta.DependentObservation
