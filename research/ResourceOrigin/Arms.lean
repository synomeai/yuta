import research.ResourceOrigin.Projection

/-! Single-slot branch tests. Zero is preserved if no arm introduces a
path. A proposed singleton must survive every local expansion, including
the recursive holes. Failure of both tests is not a dynamic path count. -/
namespace Yuta.Origin
open Yuta.Term Yuta.Metatheory YutaUsage Shape

abbrev Plans := List (List Mode × Origin.Row)
def plans (ps : Bills) : Plans := ps.map fun p => (p.1,proj p.2)
def logical : Shape → Nat
  | empty => 0
  | hidden | visible => 1
  | hiddenMany | other => 2
def runtime : Shape → Nat
  | empty | hidden | hiddenMany => 0
  | visible => 1
  | other => 2

def keepWith (limit : Mode → Shape) (read : Shape → Nat) (bs : List Mode) (s : Shape) :=
  read s + (bs.map fun b => read (limit b)).sum == 1

def spendWith (limit : Mode → Shape) (ps : Plans) : Origin.Row := fun i =>
  if ps.all (fun p => logical (p.2 i) == 0) then empty
  else if ps.all (fun p => runtime (p.2 i) == 0) then
    if ps.all (fun p => keepWith limit logical p.1 (p.2 i)) then hidden else hiddenMany
  else if ps.all (fun p => keepWith limit logical p.1 (p.2 i) && keepWith limit runtime p.1 (p.2 i))
    then visible else other

abbrev keepOne := keepWith (fun b => ceiling (policy b))
def spend := spendWith (fun b => ceiling (policy b))

private theorem desc (bs : List Mode) :
    (bs.map fun b => logical (ceiling (policy b))).sum = descentCost bs 0 ∧
    (bs.map fun b => runtime (ceiling (policy b))).sum = descentCost bs 1 := by
  have l (b : Mode) : logical (ceiling (policy b)) = rank (b.weight.get 0) := by
    cases b with
    | index | copied => rfl
    | pass m => cases m <;> rfl
  have r (b : Mode) : runtime (ceiling (policy b)) = rank (b.weight.get 1) := by
    cases b with
    | index | copied => rfl
    | pass m => cases m <;> rfl
  simp only [descentCost,l,r,and_self]

private theorem count (x : D) : logical (forget x) = rank (x.get 0) ∧
    (runtime (forget x) == 0) = (x.get 1 == 0) ∧
    (logical (forget x) == 0) = (x.get 0 == 0) := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem joint (x : D) (bs : List Mode) :
    (keepOne logical bs (forget x) && keepOne runtime bs (forget x)) =
    ((rank (x.get 0) + descentCost bs 0 == 1) && (rank (x.get 1) + descentCost bs 1 == 1)) := by
  simp only [keepOne,keepWith,(desc bs).1,(desc bs).2]
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
  have k (n : Nat) : (2 + n == 1) = false := by simp; omega
  change ((2 + _ == 1) && _) = ((2 + _ == 1) && _)
  rw [k]; rfl

private def inputs (ps : Bills) : BranchPlans :=
  ps.map fun p => (p.1,⟨.univ 0,p.2⟩)
private def z (ps : Bills) (i : Nat) (c : Fin 2) :=
  (inputs ps).all fun (_,p) => (p.use i).get c == 0
private def o (ps : Bills) (i : Nat) (c : Fin 2) :=
  (inputs ps).all fun (bs,p) => rank ((p.use i).get c) + descentCost bs c == 1

private theorem tests (ps : Bills) (i : Nat) :
    ((plans ps).all (fun p => logical (p.2 i) == 0) = z ps i 0) ∧
    ((plans ps).all (fun p => runtime (p.2 i) == 0) = z ps i 1) ∧
    ((plans ps).all (fun p => keepOne logical p.1 (p.2 i)) = o ps i 0) ∧
    ((plans ps).all (fun p => keepOne logical p.1 (p.2 i) && keepOne runtime p.1 (p.2 i)) =
      (o ps i 0 && o ps i 1)) := by
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons h t ih =>
    obtain ⟨b,u⟩ := h
    simp only [plans,z,o,inputs,List.map_cons,List.all_cons,proj] at *
    rw [(count (u i)).2.2,(count (u i)).2.1,joint,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    have l : keepOne logical b (forget (u i)) = (rank ((u i).get 0) + descentCost b 0 == 1) := by
      rw [keepOne,keepWith,(count _).1,(desc b).1]
    simp only [l,Bool.and_assoc,Bool.and_left_comm,and_self]

private theorem ordered (ps : Bills) (i : Nat) : z ps i 0 = true → z ps i 1 = true := by
  unfold z
  rw [List.all_eq_true,List.all_eq_true]
  intro h p m
  obtain ⟨b,u⟩ := p
  have t : (u.use i).get 0 = 0 := eq_of_beq (h (b,u) m)
  change ((u.use i).get 1 == 0) = true
  generalize u.use i = d at *
  rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | cases t

private def grade (a b : Bool) : Q := if a then 0 else if b then 1 else .many
private def combine (l r : Q) : D :=
  if h : rank r ≤ rank l then pair l r h else top

private theorem finish (a b c d : Bool) (h : a = true → b = true) :
    forget (combine (grade a c) (grade b d)) =
    (if a then empty else if b then (if c then hidden else hiddenMany)
      else if c && d then visible else other) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact (Bool.false_ne_true (h rfl)).elim

theorem branch (ps : Bills) : proj (Yuta.Admission.spent ps) = spend (plans ps) := by
  funext i
  obtain ⟨a,b,c,d⟩ := tests ps i
  unfold spend spendWith
  rw [a,b,c,d]
  exact finish _ _ _ _ (ordered ps i)
end Yuta.Origin
