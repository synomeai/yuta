import YutaCore.Integration

/- Usage projection only. The two branches have already discharged their
   fields. 'scope' removes one local slot, as in lambda and split. -/
namespace B20
open YutaCore YutaUsage

def pick (hi : Bool) (x y : Q) : Q :=
  if hi then (if rank x ≤ rank y then y else x)
  else (if rank x ≤ rank y then x else y)

theorem pickMono (h : Bool) (a b c d : Q) (x : rank a ≤ rank c) (y : rank b ≤ rank d) :
    rank (pick h a b) ≤ rank (pick h c d) := by
  cases h <;> simp only [pick, Bool.false_eq_true, ↓reduceIte] <;> split <;> split <;> omega

def joinD (hi : Bool) (x y : D) : D :=
  ⟨fun i => pick hi (x.get i) (y.get i),
   fun i j e => pickMono hi _ _ _ _ (x.ordered i j e) (y.ordered i j e)⟩

inductive Flow : Nat → Type where
  | nil : Flow n
  | use (i : Fin n) : Flow n
  | seq (x y : Flow n) : Flow n
  | scale (q : D) (x : Flow n) : Flow n
  | alt (x y : Flow n) : Flow n
  | scope (body : Flow (n+1)) : Flow n

variable {n m : Nat}
def bound (h : Bool) : {n : Nat} → Flow n → Demand n
  | _, .nil, _ => 0
  | _, .use j, i => basis j i
  | _, .seq x y, i => bound h x i + bound h y i
  | _, .scale q x, i => q * bound h x i
  | _, .alt x y, i => joinD h (bound h x i) (bound h y i)
  | _, .scope x, i => bound h x i.succ

def project : {n : Nat} → Plan n → Flow n
  | _, .missing => .nil
  | _, .var i => .use i
  | _, .lam _ x => .scope (project x)
  | _, .app b x y => .seq (project x) (.scale b.weight (project y))
  | _, .pack b c x y => .seq (.scale b.weight (project x)) (.scale c.weight (project y))
  | _, .split _ _ x y => .seq (project x) (.scope (.scope (project y)))

theorem conservative (h : Bool) (p : Plan n) : bound h (project p) = p.demand := by
  induction p <;> funext i <;> simp [project,bound,Plan.demand,basis, *]

def rename {n m : Nat} (r : Ren n m) : Flow n → Flow m
  | .nil => .nil
  | .use i => .use (r i)
  | .seq x y => .seq (rename r x) (rename r y)
  | .alt x y => .alt (rename r x) (rename r y)
  | .scale q x => .scale q (rename r x)
  | .scope x => .scope (rename (up r) x)

theorem shift (h : Bool) (x : Flow n) (r : Ren n m) (i : Fin m)
    (v : Demand n → D) (u : (∀ j, i ≠ r j) ∧ v = (fun _ => 0) ∨
      ∃ j, (∀ k, i = r k ↔ j = k) ∧ v = (fun d => d j)) :
    bound h (rename r x) i = v (bound h x) := by
  induction x generalizing m with
  | nil => rcases u with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rfl
  | use j =>
    rcases u with ⟨e,rfl⟩|⟨k,e,rfl⟩ <;> simp [bound,rename,basis,e]
  | seq x y l t | alt x y l t =>
    simp only [bound,rename,l r i v u,t r i v u]
    rcases u with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> first | rfl | apply Grade.ext; intro c; cases h <;> rfl
  | scale q x ih =>
    simp only [bound,rename,ih r i v u]
    rcases u with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> first | rfl | rw [Rig.mc,Rig.zm]
  | scope x ih =>
    apply ih (up r) i.succ (fun d => v (fun j => d j.succ))
    rcases u with ⟨e,rfl⟩|⟨j,e,rfl⟩
    · exact .inl ⟨fun k => by cases k using Fin.cases <;> simp [up,e,Fin.succ_ne_zero],rfl⟩
    · exact .inr ⟨j.succ,fun k => by cases k using Fin.cases <;> simp [up,e,Fin.succ_ne_zero],rfl⟩

abbrev Images (n m : Nat) := Fin n → Flow m
def raise (s : Images n m) : Images (n+1) (m+1) :=
  Fin.cases (.use 0) (fun i => rename Fin.succ (s i))
def replace {n m : Nat} (s : Images n m) : Flow n → Flow m
  | .nil => .nil
  | .use i => s i
  | .seq x y => .seq (replace s x) (replace s y)
  | .alt x y => .alt (replace s x) (replace s y)
  | .scale q x => .scale q (replace s x)
  | .scope x => .scope (replace (raise s) x)
def cols (h : Bool) (s : Images n m) : Mat D m n := fun i j => bound h (s j) i

theorem raised (h : Bool) (s : Images n m) : cols h (raise s) = lift (cols h s) := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [cols,raise,bound,lift,basis,Fin.succ_ne_zero]
  · exact shift h _ Fin.succ 0 (fun _ => 0) (.inl ⟨fun j => Ne.symm (Fin.succ_ne_zero j),rfl⟩)
  · rename_i i j
    exact shift h (s j) Fin.succ i.succ (fun d => d i) (.inr ⟨i,by simp,rfl⟩)

def LE (h : Bool) (x y : Demand n) := if h then Below x y else Below y x
theorem altLE {h : Bool} {x y z : Demand n} :
    LE h (fun i => joinD h (x i) (y i)) z ↔ LE h x z ∧ LE h y z := by
  cases h <;> simp only [LE,Bool.false_eq_true,↓reduceIte,Below,joinD,pick]
  all_goals
    constructor
    · intro e; constructor <;> intro i c <;> specialize e i c <;> split at e <;> omega
    · rintro ⟨a,b⟩ i c; specialize a i c; specialize b i c; split <;> omega

theorem leMap (h : Bool) (M : Mat D m n) {a b : Demand n} {v : Demand m}
    (f : LE h v (act M a)) (e : LE h a b) : LE h v (act M b) := by
  cases h
  · exact Below.trans (monotone M e) f
  · exact Below.trans f (monotone M e)

-- Both the substituted expression and every image may branch.
theorem rescan (h : Bool) (s : Images n m) (x : Flow n) :
    LE h (bound h (replace s x)) (act (cols h s) (bound h x)) := by
  induction x generalizing m with
  | nil =>
    have e : act (cols h s) (fun _ => 0) = fun _ => 0 := by
      funext i
      simp [act,show ∀ a : D, a*0 = 0 from fun a => (Rig.mc _ _).trans (Rig.zm _),totalZero]
    change LE h (fun _ => 0) (act (cols h s) (fun _ => 0))
    rw [e]
    cases h <;> exact fun _ _ => Nat.le_refl _
  | use j =>
    simp only [replace,show bound h (.use j) = basis j from rfl,act_basis]
    cases h <;> exact fun _ _ => Nat.le_refl _
  | seq x y l r =>
    rw [show bound h (.seq x y) = fun i => bound h x i + bound h y i from rfl,act_add]
    specialize l s; specialize r s
    cases h <;> exact fun i c => addMono _ _ _ _ (l i c) (r i c)
  | scale q x ih =>
    rw [show bound h (.scale q x) = fun i => q * bound h x i from rfl,act_scale]
    specialize ih s
    cases h <;> exact fun i c => mulMono _ _ _ _ (Nat.le_refl (rank (q.get c))) (ih i c)
  | alt x y l r =>
    have eq : LE h (bound h (.alt x y)) (bound h (.alt x y)) := by
      cases h <;> exact fun _ _ => Nat.le_refl _
    have e := altLE.mp eq
    exact altLE.mpr ⟨leMap h _ (l s) e.1,leMap h _ (r s) e.2⟩
  | scope x ih =>
    specialize ih (raise s)
    rw [raised] at ih
    cases h <;> intro i c <;> specialize ih i.succ c <;> rw [tailAct] at ih <;> exact ih

def FitsAll (g : Ctx n) (x : Flow n) :=
  Below (Mode.low ∘ modes g) (bound false x) ∧ Below (bound true x) (Mode.weight ∘ modes g)

theorem altFits (g : Ctx n) (x y : Flow n) :
    FitsAll g (.alt x y) ↔ FitsAll g x ∧ FitsAll g y := by
  change LE false (bound false (.alt x y)) (Mode.low ∘ modes g) ∧
    LE true (bound true (.alt x y)) (Mode.weight ∘ modes g) ↔ _
  exact ⟨fun ⟨l,u⟩ => ⟨⟨(altLE.mp l).1,(altLE.mp u).1⟩,⟨(altLE.mp l).2,(altLE.mp u).2⟩⟩,
    fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ⟨altLE.mpr ⟨a,c⟩,altLE.mpr ⟨b,d⟩⟩⟩

variable {g : Ctx n} {k : Ctx m} {s : Images n m}
def SafeImages (g : Ctx n) (k : Ctx m) (s : Images n m) :=
  Below (Mode.low ∘ modes k) (act (cols false s) (Mode.low ∘ modes g)) ∧
  Upper g k (cols true s)

theorem preserve {x : Flow n} (a : FitsAll g x) (b : SafeImages g k s) :
    FitsAll k (replace s x) :=
  ⟨(b.1.trans (monotone _ a.1)).trans (rescan false s x),
   Below.trans (rescan true s x) ((monotone _ a.2).trans b.2)⟩

theorem capture {x : Flow n} (a : CanCapture g (bound true x)) (b : Upper g k (cols true s)) :
    CanCapture k (bound true (replace s x)) := by
  have e := capture_iff.mp (capture_preserved b a)
  apply capture_iff.mpr
  intro i c
  exact Nat.le_trans (mulMono _ _ _ _ (Nat.le_refl _) (rescan true s x i c)) (e i c)

-- A branch cannot silently leak an erased slot after substitution.
theorem silent {x : Flow n} (a : FitsAll g x) (b : SafeImages g k s)
    (i : Fin m) (e : (modes k i).live = false) :
    (bound true (replace s x) i).get 1 = 0 := by
  have f := (preserve a b).2 i 1
  have z : (modes k i).weight.get 1 = 0 := by
    generalize modes k i = u at *
    cases u with
    | index => rfl
    | pass q => cases q <;> first | rfl | contradiction
  simp only [Function.comp_apply,z] at f
  generalize (bound true (replace s x) i).get 1 = q at *
  cases q <;> first | rfl | contradiction

theorem rowMono {M N : Mat D m n} (h : ∀ j, Below (fun i => M i j) (fun i => N i j))
    (v : Demand n) : Below (act M v) (act N v) := by
  intro i c
  unfold act
  rw [total_get,total_get]
  apply sumMono
  exact fun j => mulMono _ _ _ _ (h j i c) (Nat.le_refl _)

theorem chain {p : Nat} {w : Ctx p} {t : Images m p}
    (a : SafeImages g k s) (b : SafeImages k w t) :
    SafeImages g w (replace t ∘ s) := by
  constructor
  · have e := b.1.trans (monotone _ a.1)
    rw [compose] at e
    exact e.trans (rowMono (fun j => rescan false t (s j)) _)
  · have e := (monotone (cols true t) a.2).trans b.2
    rw [compose] at e
    exact Below.trans (rowMono (fun j => rescan true t (s j)) _) e

theorem oldSafe (r : Plan.Images n m) :
    SafeImages g k (project ∘ r) ↔ Safe g k (Plan.columns r) := by
  have e (h : Bool) : cols h (project ∘ r) = Plan.columns r := by
    funext i j; exact congrFun (conservative h (r j)) i
  rw [SafeImages,e,e,endpoints]

def twice : Flow 2 := .alt (.use 0) (.use 1)
def aliasZ : Images 2 1 := fun _ => .use 0
def ctx (b : Mode) : Ctx 1 := .bind .nil b (.univ 0)
def two : Ctx 2 := .bind (ctx (.pass .reuse)) (.pass .reuse) (.univ 0)

-- The old equality fails even at safe, reusable endpoints.
example : SafeImages two (ctx (.pass .reuse)) aliasZ := by
  unfold SafeImages Upper Below
  decide
example : (act (cols false aliasZ) (bound false twice) 0).get 0 = 0 ∧
          (act (cols true aliasZ) (bound true twice) 0).get 0 = .many ∧
          (bound false (replace aliasZ twice) 0).get 0 = 1 ∧
          (bound true (replace aliasZ twice) 0).get 0 = 1 := by decide

theorem oldBudget (p : Plan n) : FitsAll g (project p) ↔ Budget g p.demand := by
  rw [FitsAll,conservative,conservative]
  exact ⟨fun ⟨l,u⟩ i c => ⟨l i c,u i c⟩,fun a =>
    ⟨fun i c => (a i c).1,fun i c => (a i c).2⟩⟩

def lin := Mode.pass .linear
def ghost := Mode.pass .erased
def ticket : Flow 1 := .use 0
def evidence : Flow 1 := .scale ghost.weight ticket

example : FitsAll (ctx lin) (.alt ticket ticket) ∧
    ¬ FitsAll (ctx lin) (.alt ticket .nil) ∧
    ¬ FitsAll (ctx lin) (.seq ticket ticket) ∧
    FitsAll (ctx ghost) (.alt evidence evidence) ∧
    ¬ FitsAll (ctx ghost) (.alt evidence .nil) ∧
    ¬ FitsAll (ctx ghost) (.alt evidence ticket) := by
  unfold FitsAll Below
  decide

-- An identity fold aliases the consumed child and the returned value.
-- Each local binder passes in isolation. The assignment is not safe.
example : FitsAll (.bind (ctx lin) lin (.univ 0)) (.seq (.use 0) (.use 1)) ∧
    ¬ SafeImages (.bind (ctx lin) lin (.univ 0)) (ctx lin) aliasZ ∧
    ¬ FitsAll (ctx lin) (replace aliasZ (.seq (.use 0) (.use 1))) ∧
    FitsAll (.bind (ctx .index) lin (.univ 0)) (.use 0) ∧
    ¬ FitsAll (.bind (ctx .index) lin (.univ 0)) (.seq (.use 0) (.scale ghost.weight (.use 1))) := by
  unfold FitsAll SafeImages Upper Below
  decide

-- Live or erased, one-use captures cannot be put in a repeated algebra.
example : ¬ CanCapture (ctx lin) (bound true ticket) ∧
    ¬ CanCapture (ctx ghost) (bound true evidence) ∧
    CanCapture (ctx (.pass .ghostReuse)) (bound true evidence) := by
  unfold CanCapture
  decide


-- The local field can be discharged even when the outside is not yet
-- budget-correct. Each endpoint tightens in the appropriate direction.
def Local (b : Mode) (x : Flow (n+1)) :=
  ∀ c, rank (b.low.get c) ≤ rank ((bound false x 0).get c) ∧
    rank ((bound true x 0).get c) ≤ rank (b.weight.get c)

theorem localPreserved (b : Mode) (x : Flow (n+1)) (r : Images n m)
    (a : Local b x) : Local b (replace (raise r) x) := by
  intro c
  have l := rescan false (raise r) x 0 c
  have u := rescan true (raise r) x 0 c
  rw [raised,headAct] at l u
  exact ⟨Nat.le_trans (a c).1 l,Nat.le_trans u (a c).2⟩

-- First-order case with the same scrutinee paid once on each path.
theorem caseFits (g : Ctx n) (d x y : Flow n) :
    FitsAll g (.seq d (.alt x y)) ↔
      FitsAll g (.seq d x) ∧ FitsAll g (.seq d y) := by
  have eq (h : Bool) :
      bound h (.seq d (.alt x y)) = bound h (.alt (.seq d x) (.seq d y)) := by
    funext i
    apply Grade.ext
    intro j
    change (bound h d i).get j + pick h ((bound h x i).get j) ((bound h y i).get j) =
      pick h ((bound h d i).get j + (bound h x i).get j)
        ((bound h d i).get j + (bound h y i).get j)
    generalize (bound h d i).get j = a
    generalize (bound h x i).get j = b
    generalize (bound h y i).get j = c
    cases h <;> cases a <;> cases b <;> cases c <;> decide
  rw [← altFits,FitsAll,eq,eq]
  rfl

-- A same-shaped runtime result is not sufficient for erased case analysis.
def pickByte (b : Bool) (x y : UInt8) := if b then x else y

theorem erasedCase (x y : UInt8) :
    (∃ z, ∀ b, pickByte b x y = z) ↔ x = y := by
  constructor
  · rintro ⟨_,h⟩; exact (h true).trans (h false).symm
  · rintro rfl; exact ⟨x,fun b => by cases b <;> rfl⟩

example : ¬ ∃ z, ∀ b, pickByte b 0 1 = z := by rw [erasedCase]; decide


-- Independent of a particular declaration. Index 0 is the newest field.
def beneath (σ : Sub n m) : (k : Nat) → Sub (n+k) (m+k)
  | 0 => σ
  | k+1 => under (beneath σ k)

def fields : {k : Nat} → (Fin k → Term n) → Sub (n+k) n
  | 0, _ => Term.var
  | k+1, xs => Fin.cases (xs 0) (fields (k := k) (fun i => xs i.succ))

theorem fieldMap (σ : Sub n m) {k : Nat} (xs : Fin k → Term n) :
    sub σ ∘ fields xs = sub (fields (sub σ ∘ xs)) ∘ beneath σ k := by
  induction k with
  | zero =>
    funext j
    simp [Function.comp,fields,beneath,sub]
  | succ k ih =>
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Function.comp_apply,fields,beneath,under,Fin.cases_succ,wk,sub_ren]
      exact congrFun (ih (fun i => xs i.succ)) j

-- Structural commuting square needed by a future iota rule. This
-- statement uses today's Term, not a hypothetical constructor syntax.
theorem plugSub (σ : Sub n m) {k : Nat} (xs : Fin k → Term n) (body : Term (n+k)) :
    sub σ (sub (fields xs) body) =
      sub (fields (sub σ ∘ xs)) (sub (beneath σ k) body) := by
  rw [sub_sub,sub_sub,fieldMap]


theorem ordered (x : Flow n) : Below (bound false x) (bound true x) := by
  induction x with
  | nil | use => exact fun _ _ => Nat.le_refl _
  | seq _ _ l r => exact fun i c => addMono _ _ _ _ (l i c) (r i c)
  | scale q _ ih => exact fun i c => mulMono _ _ _ _ (Nat.le_refl (rank (q.get c))) (ih i c)
  | scope _ ih => exact fun i => ih i.succ
  | alt x y l r =>
    intro i c
    specialize l i c
    simp only [bound,joinD,pick,Bool.false_eq_true,↓reduceIte] at *
    split <;> split <;> omega

-- A possible read along either branch, independent of the selected tag.
def mayRead : {n : Nat} → Flow n → Fin n → Bool
  | _, .nil, _ => false
  | _, .use j, i => i == j
  | _, .seq x y, i | _, .alt x y, i => mayRead x i || mayRead y i
  | _, .scale q x, i => q.get 1 != 0 && mayRead x i
  | _, .scope x, i => mayRead x i.succ

theorem support (x : Flow n) (i : Fin n) :
    mayRead x i = ((bound true x i).get 1 != 0) := by
  induction x with
  | nil => rfl
  | use j =>
    by_cases h : i = j
    · simp [mayRead,bound,basis,h]
    · have e : (i == j) = false := by cases a : i == j; rfl; exact (h (beq_iff_eq.mp a)).elim
      simp [mayRead,bound,basis,h,e]; rfl
  | scope _ ih => exact ih _
  | seq x y l r | alt x y l r =>
    simp only [mayRead,l,r,bound,joinD]
    try change (_ || _) = (((bound true x i).get 1 + (bound true y i).get 1) != 0)
    cases (bound true x i).get 1 <;> cases (bound true y i).get 1 <;> decide
  | scale q x ih =>
    simp only [mayRead,ih]
    change _ = ((q.get 1 * (bound true x i).get 1) != 0)
    cases q.get 1 <;> cases (bound true x i).get 1 <;> decide

theorem noRead {x : Flow n} (a : FitsAll g x) (b : SafeImages g k s)
    (i : Fin m) (e : (modes k i).live = false) :
    mayRead (replace s x) i = false := by
  rw [support,silent a b i e]; rfl

end B20
