import YutaCore.Bounds
import YutaCheck.Check

/-! UG1–UG6: interpret a demand grade in a binder position.
No changes to the production checker or the syntax. -/
namespace GradeContracts
open YutaCore YutaUsage

def mix : D := pair .many 1 (by decide)
def ghost : D := pair .many 0 (by decide)
def erased : D := pair 1 0 (by decide)
def full : D := pair .many .many (by decide)

theorem casesD (q : D) :
    q = 0 ∨ q = erased ∨ q = 1 ∨ q = ghost ∨ q = mix ∨ q = full := by
  have h := six q
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  have ext (x : D) (a : q.get 0 = x.get 0 ∧ q.get 1 = x.get 1) : q = x := by
    apply Grade.ext; intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact a.1
    · exact a.2
  exact h.imp (ext _) (Or.imp (ext _) (Or.imp (ext _) (Or.imp (ext _) (Or.imp (ext _) (ext _)))))

def AllowsQ (budget actual : Q) := budget = .many ∨ actual = budget
def Accept (q d : D) := ∀ i, AllowsQ (q.get i) (d.get i)
instance (q d : D) : Decidable (Accept q d) := by unfold Accept AllowsQ; infer_instance

-- The lower endpoint is normalized to a legal demand. A mandatory
-- runtime occurrence also forces at least one logical occurrence.
def floorD (q : D) : D :=
  if q.get 1 = 1 then 1 else if q.get 0 = 1 then erased else 0

theorem interval (q d : D) : Accept q d ↔ ∀ c,
    rank ((floorD q).get c) ≤ rank (d.get c) ∧ rank (d.get c) ≤ rank (q.get c) := by
  rcases casesD q with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem low (b : Mode) : floorD b.weight = b.low := by
  cases b with
  | index => rfl
  | pass p => cases p <;> rfl

theorem fits (b : Mode) (d : D) : Accept b.weight d ↔ Fits b d := by
  rw [interval,low]; rfl

def decode (q : D) : Option Mode :=
  match q.get 0,q.get 1 with
  | .none,.none => some .index
  | .once,.none => some (.pass .erased)
  | .once,.once => some (.pass .linear)
  | .many,.none => some (.pass .ghostReuse)
  | .many,.many => some (.pass .reuse)
  | _,_ => none

theorem roundtrip (b : Mode) : decode b.weight = some b := by
  cases b with
  | index => rfl
  | pass p => cases p <;> rfl

theorem recode (q : D) : (decode q).map Mode.weight = if q.get 0 = .many ∧ q.get 1 = 1
    then none else some q := by
  rcases casesD q with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem image (q : D) : (∃ b : Mode, b.weight = q) ↔ q ≠ mix := by
  constructor
  · rintro ⟨b,rfl⟩ e
    have h := roundtrip b
    rw [e] at h
    contradiction
  · intro h
    rcases casesD q with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨.index,rfl⟩
    · exact ⟨.pass .erased,rfl⟩
    · exact ⟨.pass .linear,rfl⟩
    · exact ⟨.pass .ghostReuse,rfl⟩
    · contradiction
    · exact ⟨.pass .reuse,rfl⟩

def on (q : D) := decide (q.get 1 ≠ 0)
def consumes (q : D) := decide (q.get 0 ≠ 0)
def canDrop (q : D) := decide (Accept q 0)
def compatible (q : D) (a : Term n) := q.get 0 = .many → CanShare a

theorem flags (b : Mode) :
    on b.weight = b.live ∧ consumes b.weight = b.consumes ∧
    canDrop b.weight = unrestricted b := by
  cases b with
  | index => decide
  | pass p => cases p <;> decide

theorem sharing (b : Mode) (a : Term n) : compatible b.weight a ↔ Allows b a := by
  cases b with
  | index => exact iff_of_true (fun e => by contradiction) trivial
  | pass p => cases p <;> simp [compatible,Allows,Mode.weight,PassMode.many,pair]

def ceiling (g : Ctx n) := Mode.weight ∘ modes g
def budget (q v : Demand n) := ∀ i, Accept (q i) (v i)

theorem budget_iff (g : Ctx n) (v : Demand n) : budget (ceiling g) v ↔ Budget g v :=
  forall_congr' (fun _ => fits _ _)

def MapsBudget (a : Demand n) (b : Demand m) (M : Mat D m n) :=
  ∀ v, budget a v → budget b (act M v)

theorem safe (g : Ctx n) (h : Ctx m) (M : Mat D m n) :
    MapsBudget (ceiling g) (ceiling h) M ↔ Safe g h M := by
  simp only [MapsBudget,budget_iff,Safe]

theorem chain {a : Demand n} {b : Demand m} {c : Demand k}
    {M : Mat D m n} {N : Mat D k m} (x : MapsBudget a b M) (y : MapsBudget b c N) :
    MapsBudget a c (mul N M) := by
  intro v ok
  rw [← compose]
  exact y _ (x _ ok)

theorem extremes (a : Demand n) (b : Demand m) (M : Mat D m n) :
    MapsBudget a b M ↔
    Below (floorD ∘ b) (act M (floorD ∘ a)) ∧ Below (act M a) b := by
  have h (q : D) (i : Fin 2) : rank ((floorD q).get i) ≤ rank (q.get i) :=
    ((interval q q).mp (fun _ => Or.inr rfl) i).1
  constructor
  · intro f
    exact ⟨fun i j => ((interval _ _).mp (f _ (fun k =>
      (interval _ _).mpr (fun l => ⟨Nat.le_refl _,h (a k) l⟩)) i) j).1,
      fun i j => ((interval _ _).mp (f a (fun _ _ => .inr rfl) i) j).2⟩
  · rintro ⟨l,u⟩ v ok i
    apply (interval _ _).mpr
    have lo : Below (floorD ∘ a) v := fun k j => ((interval _ _).mp (ok k) j).1
    have hi : Below v a := fun k j => ((interval _ _).mp (ok k) j).2
    exact fun j => ⟨l.trans (monotone M lo) i j,(monotone M hi).trans u i j⟩

private theorem monoQ (op : Q → Q → Q)
    (stable : ∀ a b x y, AllowsQ a x → AllowsQ b y → AllowsQ (op a b) (op x y))
    {a b x y : D} (u : Accept a x) (v : Accept b y) (i : Fin 2) :
    AllowsQ (op (a.get i) (b.get i)) (op (x.get i) (y.get i)) :=
  stable _ _ _ _ (u i) (v i)

theorem plus {a b x y : D} (u : Accept a x) (v : Accept b y) : Accept (a+b) (x+y) := by
  apply monoQ (· + ·) _ u v
  intro a b x y
  unfold AllowsQ
  cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem times {a b x y : D} (u : Accept a x) (v : Accept b y) : Accept (a*b) (x*y) := by
  apply monoQ (· * ·) _ u v
  intro a b x y
  unfold AllowsQ
  cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem mixed (x : D) : Accept mix x ↔ x = 1 ∨ x = mix := by
  constructor
  · intro h
    rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact .inl rfl | exact .inr rfl | exact False.elim ((by decide : ¬ _) h)
  · rintro (rfl|rfl) <;> decide

-- The extra constraint has a precise decomposition as a set of demands.
theorem decompose (x : D) :
    Accept mix x ↔ ∃ y, Accept ghost y ∧ x = 1 + y := by
  constructor
  · intro h
    rcases (mixed x).mp h with rfl|rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨erased,by decide,by apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl⟩
  · rintro ⟨y,h,rfl⟩
    have e : mix = 1 + ghost := by
      apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
    rw [e]
    exact plus (a := 1) (x := 1) (by decide) h

-- Saturated multiplication gives a sound bound, not the exact image.
example : Accept (mix * erased) 0 := by decide
theorem imprecise {x y : D} (a : Accept mix x) (b : Accept erased y) : x*y ≠ 0 := by
  have h := (b 0).resolve_left (by decide)
  have k := (a 1).resolve_left (by decide)
  intro eq
  have c := congrArg (fun u : D => u.get 0) eq
  change x.get 0 * y.get 0 = 0 at c
  have le := x.ordered 0 1 (by decide)
  rw [k] at le
  rw [h] at c
  cases e : x.get 0 <;> rw [e] at c le <;> contradiction

def Within (q d : D) := ∀ c, rank (d.get c) ≤ rank (q.get c)
instance (q d : D) : Decidable (Within q d) := by unfold Within; infer_instance
def Repeatable (q d : D) := Within q (full * d)
def Old (q d : D) := q.get 0 = .many ∨ d.get 0 = 0

example : Accept mix 1 ∧ Old mix 1 ∧ ¬ Within mix (1 + 1) :=
  ⟨by decide,.inl rfl,by decide⟩
example : Repeatable mix erased := by unfold Repeatable; decide

theorem legacy (b : Mode) (d : D) (h : Within b.weight d) :
    Old b.weight d ↔ Repeatable b.weight d := by
  revert h
  unfold Old Repeatable
  cases b with
  | index => rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  | pass p => cases p <;> rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- Check all six budgets directly, including mixed logical/runtime grades.
theorem twice (q d : D) : Repeatable q d ↔ Within q (d+d) := by
  unfold Repeatable
  rcases casesD q with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem scale (q d : D) : Repeatable q d ↔ ∀ r : D, Within q (r*d) := by
  refine ⟨fun h r i => ?_,fun h => h full⟩
  have top : rank (r.get i) ≤ rank (full.get i) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · cases r.get 0 <;> decide
    · cases r.get 1 <;> decide
  exact Nat.le_trans (mulMono _ _ _ _ top (Nat.le_refl _)) (h i)

-- Recover the existing syntax as a restricted subset; arithmetic results
-- are demands and need not remain admissible as binder labels.
abbrev Label := {q : D // q ≠ mix}
def encode (b : Mode) : Label := ⟨b.weight,(image _).mp ⟨b,rfl⟩⟩
def unpackLabel (q : Label) := (decode q.val).getD .index

theorem inverse (b : Mode) : unpackLabel (encode b) = b := by
  simp [unpackLabel,encode,roundtrip]

theorem inverse' (q : Label) : encode (unpackLabel q) = q := by
  obtain ⟨b,h⟩ := (image _).mpr q.property
  have e : encode b = q := Subtype.ext h
  rw [← e,inverse]


theorem repeatTransport {a : Demand n} {b : Demand m} {M : Mat D m n}
    (ok : MapsBudget a b M) {v : Demand n} (r : ∀ i, Repeatable (a i) (v i)) :
    ∀ j, Repeatable (b j) (act M v j) := by
  have cap : Below (fun i => full * v i) a := r
  have res := (monotone M cap).trans ((extremes a b M).mp ok).2
  rw [act_scale] at res
  exact res

-- Exact upper/lower interpretation for the existing bounds and context.
theorem boundsAgree (g : Ctx n) (b : Bounds n) :
    b.fits g ↔ Below (floorD ∘ ceiling g) b.lo ∧ Below b.hi (ceiling g) := by
  have h : floorD ∘ ceiling g = Mode.low ∘ modes g := funext (fun i => low (modes g i))
  rw [h]; rfl

theorem acceptance {g : Ctx n} {t a : Term n} {p : Plan n} :
    Accepted g t a p ↔ HasType g t a ∧ ValidCtx g ∧ Valid t ∧ Valid a ∧
      Uses g true t p ∧ budget (ceiling g) p.demand := by
  rw [budget_iff]
  exact ⟨fun h => ⟨h.typed,h.context,h.source,h.expected,h.usage,h.budget⟩,
    fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩

theorem capture (g : Ctx n) (k : Calls) (p : Plan (n+1)) :
    Capture g k p ↔
    (k = .many → ∀ i, Old (ceiling g i) (p.demand i.succ)) := Iff.rfl

-- A live component of a pair cannot acquire drop permission through
-- the logical 'many' test once the mixed grade exists.
example : mix.get 0 = .many ∧ canDrop mix = false ∧ on mix = true := by decide

-- The usage of a concrete substitution can be transported without
-- interpreting the resulting usage as a binder contract.
theorem replace {a : Demand n} {b : Demand m} {p : Plan n} {s : Plan.Images n m}
    (u : budget a p.demand) (ok : MapsBudget a b (Plan.columns s)) :
    budget b (p.replace s).demand := by
  rw [Plan.replaceDemand]; exact ok _ u

-- A general interval may impose an upper bound of one without a lower
-- bound. No single canonical label accepts both zero and one but not many.
theorem affineMissing : ¬ ∃ q : D, Accept q 0 ∧ Accept q 1 ∧ ¬ Accept q full := by
  rintro ⟨q,z,o,h⟩
  apply h
  intro i
  left
  rcases z i with e|e
  · exact e
  rcases o i with f|f
  · exact f
  have eq : (0 : Q) = 1 := e.trans f.symm
  contradiction

end GradeContracts
