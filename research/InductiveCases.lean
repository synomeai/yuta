import research.InductiveReview
import Tests.Direct

namespace InductiveReview.Cases
open Tests.Direct YutaRun YutaRun.Direct
set_option maxRecDepth 4096

-- One constant-size-in-nodes natural-number representation versus nested closures.
abbrev NoData := Payload (fun _ => False)
def count : Algebra natD NoData Nat := fun j _ k =>
  if e : j = s then k (e.symm ▸ (⟨⟨0,by decide⟩,rfl⟩ : Kid natD s)) + 1 else 0

theorem twoForms (t : Tree natD NoData) :
    fold (vm natD (fun _ => False)) t = number (fold count t) := by
  apply transfer _ _ (fun v n => v = number n)
  intro j a b c ih
  have tags : j = z ∨ j = s := by
    have h : j.val < 2 := j.isLt
    by_cases e : j.val = 0
    · exact .inl (Fin.ext e)
    · exact .inr (Fin.ext (show j.val = 1 by omega))
  rcases tags with rfl|rfl
  · rfl
  · change node natD s [b ⟨⟨0,by decide⟩,rfl⟩] =
      node natD s [number (c ⟨⟨0,by decide⟩,rfl⟩)]
    rw [ih]

def compact : Encoding natD NoData Nat where
  build := count
  separate := fun {x y} h =>
    faithful ((twoForms x).trans ((congrArg number h).trans (twoForms y).symm))

def depth : Value → Nat
  | .closure true _ [child,.absent] => depth child + 1
  | _ => 0

theorem readNumber (n : Nat) : depth (number n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem sameObservation (t : Tree natD NoData) :
    depth (fold (machine natD (fun _ => False)).build t) = id (fold compact.build t) := by
  apply exchange (spec := count)
  · intro u; exact (congrArg depth (twoForms u)).trans (readNumber _)
  · intro u; rfl

section Linear
open YutaCore YutaUsage
open YutaRun.Binary (lin)

-- A : U, F : A → U, child : A (index), result : F child (linear).
-- F itself is not a runtime input.
def family := Ctx.bind (Family.params 1) .index
  (.pi .many .index (.var 0) (.univ 0))
def branch := Ctx.bind (.bind family .index (.var 1)) lin (.app (.var 1) (.var 0))
def output : Term 4 := .app (.var 2) (.var 1)
theorem indexed : Accepted branch (.var 0) output (.var 0) :=
  YutaCheck.sound (fuel := 32) rfl

example : (Plan.var (0 : Fin 4)).demand 1 = 0 ∧
    (Plan.var (0 : Fin 4)).demand 0 = 1 ∧
    emit (.var (0 : Fin 4)) = some (.slot 0) := ⟨rfl,rfl,rfl⟩

-- The original child is still in scope. Type correctness alone permits
-- the pair; the usage check rules it out.
def bothTy : Term 4 := .sigma lin lin (.var 3) (wk output)
def both : Term 4 := .pack bothTy (.var 1) (.var 0)
#guard (YutaCheck.infer 32 branch both).isOk
example : YutaCheck.check 32 branch both bothTy = .error (.rejected .budget) := rfl

-- The two inputs below are aliases when the recursive algebra is identity.
-- Granting them separate linear binders would accept a duplicate.
def aliased := Ctx.bind (.bind (Family.params 1) lin (.var 0)) lin (.var 1)
def dupTy : Term 3 := .sigma lin lin (.var 2) (.var 3)
def dup : Term 3 := .pack dupTy (.var 1) (.var 0)
#guard (YutaCheck.check 32 aliased dup dupTy).isOk
example : eval 2 [x,x,.absent] (.pair (.slot 1) (.slot 0)) = .ok (.pair x x) := rfl

-- A many branch can be repeated without exceeding either channel's
-- ceilings. The single-use budget remains an explicit premise.
def copies (q : Q) : Nat → Q
  | 0 => 0
  | k+1 => q + copies q k

theorem bounded (q b : Q) (h : rank q ≤ rank b) (free : b = .many ∨ q = 0)
    (k : Nat) : rank (copies q k) ≤ rank b := by
  rcases free with rfl|rfl
  · cases copies q k <;> decide
  · induction k with
    | zero => exact h
    | succ k ih => rw [copies,Rig.za]; exact ih

theorem repeated {Γ : Ctx n} {p : Plan (n+1)} (h : Capture Γ .many p)
    (ok : ∀ i c, rank ((p.demand i.succ).get c) ≤ rank ((modes Γ i).weight.get c))
    (i : Fin n) (c : Fin 2) (k : Nat) :
    rank (copies ((p.demand i.succ).get c) k) ≤ rank ((modes Γ i).weight.get c) := by
  apply bounded _ _ (ok i c)
  have low : ∀ (d : D), d.get 0 = 0 → d.get c = 0 := by
    intro d e
    have l := d.ordered 0 c (by omega)
    rw [e] at l
    cases eq : d.get c <;> rw [eq] at l <;> first | rfl | exact False.elim ((by decide : ¬ _) l)
  rcases h rfl i with a|a
  · have u := ok i c
    generalize modes Γ i = m at *
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
    · exact .inl a
    cases m with
    | index => contradiction
    | pass b =>
      cases b with
      | linear | erased => contradiction
      | reuse => exact .inl rfl
      | ghostReuse =>
        right
        generalize (p.demand i.succ).get 1 = q at *
        cases q <;> first | rfl | exact False.elim ((by decide : ¬ _) u)
  · exact .inr (low _ a)

end Linear

-- Left-to-right state threading in declaration order, including interleaved
-- payload and recursive fields. The accumulated state is never forked.
variable {d : Decl} {A S : Type}
def action (visit : A → S → S) (j : Tag d) (a : Data d j → A) (k : Kid d j → S → S)
    (i : Pos d j) (v : S) : S :=
  match h : (row d j).get i with
  | .param => visit (a ⟨i,h⟩) v
  | .child => k ⟨i,h⟩ v

private theorem action_ok (visit : A → S → S) (inv : S → Prop)
    (ok : ∀ a v, inv v → inv (visit a v)) (j : Tag d) (a : Data d j → A)
    (k : Kid d j → S → S) (hk : ∀ i v, inv v → inv (k i v))
    (i : Pos d j) (v : S) (h : inv v) : inv (action visit j a k i v) := by
  unfold action
  split
  · exact ok _ _ h
  · exact hk _ _ h

def thread (visit : A → S → S) : Algebra d A (S → S) :=
  fun j a k state =>
    (List.finRange (row d j).length).foldl (fun v i => action visit j a k i v) state

theorem preserve (visit : A → S → S) (inv : S → Prop)
    (ok : ∀ a v, inv v → inv (visit a v)) (t : Tree d A) :
    ∀ v, inv v → inv (fold (thread visit) t v) := by
  induction t with
  | roll j a k ih =>
    rw [fold]
    unfold thread
    generalize List.finRange (row d j).length = is
    induction is with
    | nil => exact fun _ h => h
    | cons i is rest =>
      intro v h
      rw [List.foldl_cons]
      apply rest
      exact action_ok visit inv ok j a _ ih i v h

def tip (v : Nat) : Tree treeD Nat :=
  .roll leaf (fun _ => v) (fun i => by
    have h := i.val.isLt
    have e := i.property
    have z : i.val.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i.val.val < 1 from h))
    have f : i.val = ⟨0,by decide⟩ := Fin.ext z
    rw [f] at e
    contradiction)

def join (l r : Tree treeD Nat) : Tree treeD Nat :=
  .roll fork (fun i => by
    exfalso
    have h : i.val.val < 2 := i.val.isLt
    have e := i.property
    rcases (show i.val = ⟨0,by decide⟩ ∨ i.val = ⟨1,by decide⟩ by
      by_cases a : i.val.val = 0
      · exact .inl (Fin.ext a)
      · exact .inr (Fin.ext (show i.val.val = 1 by omega))) with a|a <;> rw [a] at e <;> contradiction)
    (fun i => if i.val.val == 0 then l else r)

def outputs (t : Tree treeD Nat) :=
  fold (thread (fun v (xs : List Nat) => xs ++ [v])) t []

example : outputs (join (tip 9) (tip 6)) = [9,6] := rfl
example : outputs (join (tip 6) (tip 9)) = [6,9] := rfl

end InductiveReview.Cases
