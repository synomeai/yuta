import research.BatchAdmission
import research.AdmissionPreservation

namespace Yuta.Decision.Requirements
variable {X Y : Type}

-- A context can have several outcomes, fail explicitly, or have no outcome.
abbrev Context (X Y : Type) := X → Option Y → Prop
def Good (p : Y → Prop) : Option Y → Prop
  | none => False
  | some y => p y

def Needs (c : Context X Y) (p : Y → Prop) (x : X) :=
  (∃ o, c x o) ∧ ∀ o, c x o → Good p o

def Sufficient (c : Context X Y) (p : Y → Prop) (q : X → Prop) :=
  ∀ x, q x → (∃ y, c x (some y)) ∧ ¬ c x none ∧ ∀ y, c x (some y) → p y

theorem weakest (c : Context X Y) (p : Y → Prop) (q : X → Prop) :
    Sufficient c p q ↔ ∀ x, q x → Needs c p x := by
  constructor
  · intro h x z
    obtain ⟨⟨y,r⟩,no,k⟩ := h x z
    exact ⟨⟨_,r⟩,fun | none,e => (no e).elim | some y,e => k y e⟩
  · intro h x z
    obtain ⟨⟨o,r⟩,k⟩ := h x z
    cases o with
    | none => exact False.elim (k _ r)
    | some y => exact ⟨⟨y,r⟩,k none,fun a => k (some a)⟩

def graph (f : X → Option Y) : Context X Y := fun x o => f x = o

theorem graph_iff (f : X → Option Y) (p : Y → Prop) (x : X) :
    Needs (graph f) p x ↔ Good p (f x) :=
  ⟨fun h => h.2 _ rfl,fun h => ⟨⟨_,rfl⟩,fun _ e => (show f x = _ from e) ▸ h⟩⟩

theorem vacuous :
    let c : Context Unit Unit := fun _ _ => False
    (∀ o, c () o → Good (fun _ => True) o) ∧ ¬ Needs c (fun _ => True) () :=
  ⟨fun _ h => h.elim,fun ⟨⟨_,h⟩,_⟩ => h⟩

theorem lucky :
    let c : Context Unit Bool := fun _ o => o ≠ none
    (∃ y, c () (some y) ∧ y = true) ∧ ¬ Needs c (fun y => y = true) () :=
  ⟨⟨true,by decide,rfl⟩,fun h => Bool.false_ne_true (h.2 (some false) (by decide))⟩

end Yuta.Decision.Requirements

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory YutaUsage

-- A residual is a budget on usage, never a replacement typing context.
def remaining (m : Mode) (x : D) : Option Mode :=
  -- What is copied counts as an index does.
  if x.get 0 == 0 then some (match m with | .copied => .index | _ => m)
  else if Fits m x then
    match m with
    | .pass .reuse | .pass .ghostReuse => some m
    | _ => some .index
  else none

def FitsRest (m : Option Mode) (x : D) :=
  match m with
  | none => False
  | some b => Fits b x

private theorem gradeOfPair {d e : D} (h : d.get 0 = e.get 0 ∧ d.get 1 = e.get 1) : d = e := by
  apply Grade.ext
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact h.1
  · exact h.2

theorem casesD (d : D) :
    d = 0 ∨ d = 1 ∨ d = pair 1 0 (by decide) ∨ d = pair .many 0 (by decide) ∨
    d = pair .many 1 (by decide) ∨ d = pair .many .many (by decide) := by
  have z := six d
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at z
  rcases z with h|h|h|h|h|h
  · left; exact gradeOfPair h
  all_goals
    first | right; left; exact gradeOfPair h
          | right; right; left; exact gradeOfPair h
          | right; right; right; left; exact gradeOfPair h
          | right; right; right; right; left; exact gradeOfPair h
          | right; right; right; right; right; exact gradeOfPair h

instance (m : Option Mode) (x : D) : Decidable (FitsRest m x) := by
  cases m <;> unfold FitsRest <;> infer_instance

theorem remaining_iff (m : Mode) (x y : D) :
    FitsRest (remaining m x) y ↔ Fits m (x + y) := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD y with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases m with
    | index | copied => decide
    | pass p => cases p <;> decide



abbrev Balance (frame : Ctx) := Fin frame.length → Option Mode

def balance (frame : Ctx) (x : Uses) : Balance frame :=
  fun i => remaining (frame.get i).mode (x i.val)

def Covers {frame : Ctx} (b : Balance frame) (y : Uses) :=
  ∀ i : Fin frame.length, FitsRest (b i) (y i.val)

theorem covers_iff (frame : Ctx) (x y : Uses) :
    Covers (balance frame x) y ↔ InBudget frame (plus x y) :=
  forall_congr' fun i => remaining_iff _ (x i.val) (y i.val)

variable {d : Env} {g : Ctx} {as ts bs rs : List Expr} {x : Uses}

-- A partially built prefix can leave linear obligations for the suffix.
structure Prepared (d : Env) (g : Ctx) (as ts : List Expr) where
  built : Built d
  used : Uses
  proof : Factors d g as ts used

def prepare (e : Checked) (g : Ctx) (as ts : List Expr) :
    Option (Prepared e.val g as ts) :=
  let r := factorsR e.property.foundation.ready g as ts
  match eq : r.run with
  | none => none
  | some u => some ⟨e.property,u,(r.iff_run u).mp (by rw [eq]; rfl)⟩

theorem prepare_iff (e : Checked) (g : Ctx) (as ts : List Expr) :
    (prepare e g as ts).isSome = true ↔ ∃ u, Factors e.val g as ts u := by
  unfold prepare
  dsimp only
  split
  · rename_i eq
    refine ⟨by simp,?_⟩
    rintro ⟨u,z⟩
    rw [← (factorsR e.property.foundation.ready g as ts).iff_run, eq] at z
    contradiction
  · rename_i eq
    exact ⟨fun _ => ⟨_,((factorsR e.property.foundation.ready g as ts).iff_run _).mp (by rw [eq]; rfl)⟩,fun _ => rfl⟩

def Remainder (p : Prepared d g as ts) (bs rs : List Expr) :=
  as ++ bs ≠ [] ∧ ∃ y, Factors d g bs rs y ∧ Covers (balance (resources d g) p.used) y

theorem remainder_iff (p : Prepared d g as ts) :
    Remainder p bs rs ↔ BatchOK d g (as ++ bs) (ts ++ rs) := by
  constructor
  · rintro ⟨ne,y,q,c⟩
    exact ⟨p.built,ne,_,p.proof.append q,(covers_iff ..).mp c⟩
  · rintro ⟨_,ne,_,f,k⟩
    obtain ⟨z,y,l,q,rfl⟩ := (factors_append p.proof.length).mp f
    have e := l.unique p.built p.proof
    subst z
    exact ⟨ne,y,q,(covers_iff ..).mpr k⟩

def decideRemainder (p : Prepared d g as ts) (bs rs : List Expr) : Decidable (Remainder p bs rs) :=
  (both (by cases as <;> cases bs <;> simp <;> infer_instance)
    fun _ => Real.satisfies (factorsR p.built.foundation.ready g bs rs)
      (fun y => by unfold Covers; infer_instance))

def finishBatch (p : Prepared d g as ts) (bs rs : List Expr) :=
  @decide _ (decideRemainder p bs rs)

theorem finish_eq (p : Prepared d g as ts) (bs rs : List Expr) :
    finishBatch p bs rs = checkBatch d g (as ++ bs) (ts ++ rs) := by
  apply Bool.eq_iff_iff.mpr
  unfold finishBatch
  rw [@decide_eq_true_iff _ (decideRemainder p bs rs),checkBatch_iff,remainder_iff]

open Yuta.Decision.Requirements
theorem exactPart (p : Prepared d g as ts) (bs : List Expr) (q : List Expr → Prop) :
    Sufficient (graph fun ys => some (ts ++ ys)) (BatchOK d g (as ++ bs)) q ↔
    ∀ ys, q ys → Remainder p bs ys := by
  simp only [weakest,graph_iff,Good,remainder_iff]

#print axioms remaining_iff
#print axioms prepare_iff
#print axioms finish_eq
#print axioms exactPart
end Yuta.Decision.Total
