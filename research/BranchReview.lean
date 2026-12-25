import research.B20

/- B2.0 follow-up. These are statements about static resource flows, not
   feasibility of runtime branches or the typing of a future case term. -/
namespace BranchReview
open B20 YutaCore YutaUsage
variable {n m : Nat}

-- A dot product capped at one has at most one contributing column.
private theorem smallAdd (a b : Q) (e : rank (a+b) ≤ 1) :
    rank a ≤ 1 ∧ rank b ≤ 1 ∧ (a = 0 ∨ b = 0) := by
  cases a <;> cases b <;> first | decide | contradiction

private theorem belowZero (a : Q) (e : rank a ≤ rank (0 : Q)) : a = 0 := by
  cases a <;> first | rfl | contradiction

private theorem splitPick (h : Bool) (a b c d u v : Q)
    (au : rank a ≤ rank u) (bu : rank b ≤ rank u)
    (cv : rank c ≤ rank v) (dv : rank d ≤ rank v)
    (e : rank (u+v) ≤ 1) :
    pick h a b + pick h c d = pick h (a+c) (b+d) := by
  rcases (smallAdd u v e).2.2 with rfl | rfl
  · rw [belowZero a au,belowZero b bu,show pick h 0 0 = 0 by cases h <;> rfl]
    simp only [Rig.za]
  · rw [belowZero c cv,belowZero d dv,show pick h 0 0 = 0 by cases h <;> rfl]
    simp only [show ∀ x : Q, x + 0 = x from fun x => (Rig.ac _ _).trans (Rig.za x)]

private theorem totalPick (h : Bool) (a b u : Vec Q n)
    (ha : ∀ i, rank (a i) ≤ rank (u i)) (hb : ∀ i, rank (b i) ≤ rank (u i))
    (e : rank (total u) ≤ 1) :
    total (fun i => pick h (a i) (b i)) = pick h (total a) (total b) := by
  induction n with
  | zero => cases h <;> rfl
  | succ n ih =>
    rw [total] at e
    simp only [total]
    rw [ih (fun i => a i.succ) (fun i => b i.succ) (fun i => u i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) (smallAdd _ _ e).2.1]
    exact splitPick h _ _ _ _ _ _ (ha 0) (hb 0) (sumMono _ _ (fun i => ha i.succ))
      (sumMono _ _ (fun i => hb i.succ)) e

def cost (h : Bool) (s : Images n m) (x : Flow n) (i : Fin m) (c : Fin 2) :=
  (act (cols h s) (bound h x) i).get c

private theorem congr2 (f : Q → Q → Q) {a b c d : Q} (l : a = b) (r : c = d) :
    f a c = f b d := by rw [l,r]

private theorem dotPick (h : Bool) (s : Images n m) (x y : Flow n) (i : Fin m) (c : Fin 2)
    (e : rank (cost true s (.alt x y) i c) ≤ 1) :
    cost h s (.alt x y) i c = pick h (cost h s x i c) (cost h s y i c) := by
  have le (z : Flow n) (b : Below (bound true z) (bound true (.alt x y))) (j : Fin n) :
      rank ((cols h s i j * bound h z j).get c) ≤
      rank ((cols true s i j * bound true (.alt x y) j).get c) := by
    have a : Below (bound h (s j)) (bound true (s j)) := by
      cases h; exact ordered _; exact fun _ _ => Nat.le_refl _
    have d : Below (bound h z) (bound true z) := by
      cases h; exact ordered _; exact fun _ _ => Nat.le_refl _
    exact mulMono _ _ _ _ (a i c) (d.trans b j c)
  have p := altLE.mp (show LE true (bound true (.alt x y)) (bound true (.alt x y)) from
    fun _ _ => Nat.le_refl _)
  unfold cost act at *
  simp only [total_get] at e ⊢
  refine Eq.trans ?_ (totalPick h _ _ _ (le x p.1) (le y p.2) e)
  apply congrArg total
  funext j
  have dist (a b d : Q) : a * pick h b d = pick h (a*b) (a*d) := by
    cases h <;> cases a <;> cases b <;> cases d <;> decide
  exact dist _ _ _

-- Either channel is exact wherever the conservative ceiling is at most one.
theorem exactSmall (h : Bool) (s : Images n m) (x : Flow n) (i : Fin m) (c : Fin 2)
    (cap : rank (cost true s x i c) ≤ 1) :
    (bound h (replace s x) i).get c = cost h s x i c := by
  induction x generalizing m with
  | nil =>
    unfold cost act
    change _ = (total (fun j => cols h s i j * 0)).get c
    simp [show ∀ a : D, a*0 = 0 from fun a => (Rig.mc _ _).trans (Rig.zm _),totalZero]
    rfl
  | use j => unfold cost; rw [show bound h (.use j) = basis j from rfl,act_basis]; rfl
  | seq x y l r =>
    have add (b : Bool) : cost b s (.seq x y) i c = cost b s x i c + cost b s y i c := by
      unfold cost
      rw [show bound b (.seq x y) = fun j => bound b x j + bound b y j from rfl,act_add]; rfl
    rw [add] at cap ⊢
    exact congr2 (· + ·) (l s i (smallAdd _ _ cap).1) (r s i (smallAdd _ _ cap).2.1)
  | scale q x ih =>
    have mul (b : Bool) : cost b s (.scale q x) i c = q.get c * cost b s x i c := by
      unfold cost
      rw [show bound b (.scale q x) = fun j => q * bound b x j from rfl,act_scale]; rfl
    rw [mul] at cap ⊢
    change q.get c * (bound h (replace s x) i).get c = _
    by_cases z : q.get c = 0
    · rw [z,Rig.zm,Rig.zm]
    · apply congrArg (q.get c * ·)
      apply ih
      generalize q.get c = a at *
      generalize cost true s x i c = b at *
      cases a <;> cases b <;> first | decide | contradiction
  | alt x y l r =>
    have p := altLE.mp (show LE true (bound true (.alt x y)) (bound true (.alt x y)) from
      fun _ _ => Nat.le_refl _)
    rw [dotPick h s x y i c cap]
    exact congr2 (pick h) (l s i (Nat.le_trans (monotone _ p.1 i c) cap))
      (r s i (Nat.le_trans (monotone _ p.2 i c) cap))
  | scope x ih =>
    have eq (b : Bool) : cost b (raise s) x i.succ c = cost b s (.scope x) i c := by
      unfold cost
      rw [raised,tailAct]; rfl
    rw [← eq] at cap ⊢
    exact ih (raise s) i.succ cap

variable {g : Ctx n} {k : Ctx m} {s : Images n m}

def predicted (k : Ctx m) (s : Images n m) (x : Flow n) :=
  Below (Mode.low ∘ modes k) (act (cols false s) (bound false x)) ∧
  Below (act (cols true s) (bound true x)) (Mode.weight ∘ modes k)

-- Even the weaker Upper (not full SafeImages) suffices for this equivalence.
theorem sameVerdict {x : Flow n} (a : FitsAll g x) (u : Upper g k (cols true s)) :
    predicted k s x ↔ FitsAll k (replace s x) := by
  have cap := (monotone _ a.2).trans u
  constructor
  · exact fun ⟨l,r⟩ => ⟨l.trans (rescan false s x),Below.trans (rescan true s x) r⟩
  · intro accepted
    refine ⟨?_,cap⟩
    intro i c
    have l := accepted.1 i c
    change rank ((modes k i).low.get c) ≤ rank (cost false s x i c)
    by_cases z : (modes k i).low.get c = 0
    · rw [z]; exact Nat.zero_le _
    have one : rank ((modes k i).weight.get c) ≤ 1 := by
      generalize modes k i = b at *
      cases b with
      | index => exact Nat.zero_le _
      | pass b =>
        rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> cases b <;> first | decide | contradiction
    rw [← exactSmall false s x i c (Nat.le_trans (cap i c) one)]
    exact l

-- Each occurrence of alt is free to choose independently. These are
-- static accounting paths; a scale is still a declared call contract.
inductive Run : {n : Nat} → Flow n → Demand n → Prop where
  | nil : Run .nil (fun _ => 0)
  | use : Run (.use i) (basis i)
  | seq : Run x u → Run y v → Run (.seq x y) (fun i => u i + v i)
  | scale : Run x u → Run (.scale q x) (fun i => q * u i)
  | left : Run x u → Run (.alt x y) u
  | right : Run y v → Run (.alt x y) v
  | scope : Run x u → Run (.scope x) (fun i => u i.succ)

theorem encloses {x : Flow n} {d : Demand n} (p : Run x d) (h : Bool) : LE h d (bound h x) := by
  induction p with
  | nil | use => cases h <;> exact fun _ _ => Nat.le_refl _
  | seq _ _ l r =>
    cases h <;> exact fun i c => addMono _ _ _ _ (l i c) (r i c)
  | @scale _ _ _ q _ ih =>
    cases h <;> exact fun i c => mulMono _ _ _ _ (Nat.le_refl (rank (q.get c))) (ih i c)
  | left _ ih | right _ ih =>
    cases h <;> intro i c <;> specialize ih i c <;>
      simp only [bound,joinD,pick,Bool.false_eq_true,↓reduceIte] at * <;> split <;> omega
  | scope _ ih => cases h <;> exact fun i => ih i.succ

-- Endpoints are attained per coordinate, not necessarily simultaneously.
theorem attained (x : Flow n) (i : Fin n) (c : Fin 2) (h : Bool) :
    ∃ d, Run x d ∧ (d i).get c = (bound h x i).get c := by
  induction x with
  | nil => exact ⟨_,.nil,rfl⟩
  | use => exact ⟨_,.use,rfl⟩
  | seq x y l r =>
    obtain ⟨_,a,e⟩ := l i
    obtain ⟨_,b,f⟩ := r i
    exact ⟨_,.seq a b,congr2 (· + ·) e f⟩
  | scale q x ih =>
    obtain ⟨_,p,e⟩ := ih i
    exact ⟨_,.scale p,congrArg (q.get c * ·) e⟩
  | alt x y l r =>
    obtain ⟨_,a,e⟩ := l i
    obtain ⟨_,b,f⟩ := r i
    simp only [bound,joinD,pick]
    split <;> split <;> first | exact ⟨_,.left a,e⟩ | exact ⟨_,.right b,f⟩
  | scope x ih =>
    obtain ⟨_,a,e⟩ := ih i.succ
    exact ⟨_,.scope a,e⟩

theorem allPaths (g : Ctx n) (x : Flow n) :
    FitsAll g x ↔ ∀ d, Run x d → Budget g d := by
  constructor
  · intro a d p i c
    exact ⟨Nat.le_trans (a.1 i c) (encloses p false i c),
      Nat.le_trans (encloses p true i c) (a.2 i c)⟩
  · intro ok
    constructor
    · intro i c
      obtain ⟨d,p,e⟩ := attained x i c false
      rw [← e]; exact (ok d p i c).1
    · intro i c
      obtain ⟨d,p,e⟩ := attained x i c true
      rw [← e]; exact (ok d p i c).2

-- Dropping Upper really changes the answer. Both original and specialized
-- bodies fit; granting two independent reuse slots from one ticket does not.
example : FitsAll two twice ∧ FitsAll (ctx lin) (replace aliasZ twice) ∧
    ¬ predicted (ctx lin) aliasZ twice ∧ ¬ Upper two (ctx lin) (cols true aliasZ) := by
  unfold predicted Upper FitsAll Below
  decide

-- Two sites that inspect one immutable tag. Their effects remain ordered.
def fused (f g : Bool → Flow n) : Flow n :=
  .alt (.seq (f true) (g true)) (.seq (f false) (g false))

def forget (f g : Bool → Flow n) : Flow n :=
  .seq (.alt (f true) (f false)) (.alt (g true) (g false))

theorem oneSnapshot (k : Ctx n) (f g : Bool → Flow n) :
    FitsAll k (fused f g) ↔ ∀ b, FitsAll k (.seq (f b) (g b)) := by
  rw [fused,altFits]
  exact ⟨fun a b => by cases b; exact a.2; exact a.1,fun a => ⟨a true,a false⟩⟩

def onTrue (x : Flow n) (b : Bool) : Flow n := if b then x else .nil
def onFalse (x : Flow n) (b : Bool) : Flow n := if b then .nil else x

-- No analysis using only the two unlabelled sets of path demands can
-- distinguish these programs, even if those sets are kept exactly.
theorem sameSet (x : Flow n) (d : Demand n) :
    (∃ b, Run (onTrue x b) d) ↔ (∃ b, Run (onFalse x b) d) := by
  constructor <;> rintro ⟨b,p⟩ <;> exact ⟨!b, by cases b <;> exact p⟩

theorem onceIffSame (a b : Bool) :
    FitsAll (ctx lin) (.seq (onTrue ticket a) (onFalse ticket b)) ↔ a = b := by
  cases a <;> cases b <;> unfold FitsAll Below <;> decide

example : FitsAll (ctx lin) (fused (onTrue ticket) (onFalse ticket)) ∧
    ¬ FitsAll (ctx lin) (forget (onTrue ticket) (onFalse ticket)) ∧
    ¬ FitsAll (ctx lin) (fused (onTrue ticket) (onTrue ticket)) ∧
    FitsAll (ctx ghost) (fused (onTrue evidence) (onFalse evidence)) ∧
    ¬ FitsAll (ctx ghost) (forget (onTrue evidence) (onFalse evidence)) := by
  unfold FitsAll Below
  decide
end BranchReview
