import research.CSZ.Z3
import research.GradeContracts
import research.CSZ.OriginGrades
namespace Z3.Grades
open YutaCore YutaUsage OriginGrades
open GradeContracts (Accept mix full)
inductive Edit where
  | add (x : D)
  | scale (x : D)

def applyEdit (d : D) : Edit → D
  | .add x => d+x
  | .scale x => d*x

def total (h : List Edit) := h.foldl applyEdit 0
def old (h : List Edit) : Mode → Prop := fun b => Accept b.weight (total h)
def extra (h : List Edit) : D → Prop := fun q => Accept q (total h)

theorem stable (x y : D) (e : brief x = brief y) (k : List Edit) :
    brief (k.foldl applyEdit x) = brief (k.foldl applyEdit y) := by
  induction k generalizing x y with
  | nil => exact e
  | cons a k ih =>
    apply ih
    cases a <;> simp only [applyEdit,OriginGrades.add,OriginGrades.mul,e]

theorem oldIff (x y : List Edit) :
    save old x = save old y ↔ brief (total x) = brief (total y) := by
  constructor
  · intro h
    have e : old x = old y := by simpa using (distinguish ..).mp h []
    apply (exactFits ..).mpr
    intro b
    rw [← GradeContracts.fits,← GradeContracts.fits b (total y)]
    exact Iff.of_eq (congrFun e b)
  · intro h
    apply (distinguish ..).mpr
    intro k; funext b; apply propext
    simp only [old,GradeContracts.fits,total,List.foldl_append]
    exact (exactFits ..).mp (stable _ _ h k) b

theorem extraIff (x y : List Edit) : save extra x = save extra y ↔ total x = total y := by
  constructor
  · intro h
    have e : extra x = extra y := by simpa using (distinguish ..).mp h []
    have a := (oldIff x y).mp (by
      apply (distinguish ..).mpr
      intro k; funext b
      exact congrFun ((distinguish ..).mp h k) b.weight)
    obtain ⟨i,hi⟩ := covers (total x)
    obtain ⟨j,hj⟩ := covers (total y)
    have b : Accept mix (total x) ↔ Accept mix (total y) := Iff.of_eq (congrFun e mix)
    rw [← hi,← hj] at a b ⊢
    have t : ∀ i j : Fin 6, brief (grade i) = brief (grade j) →
        (Accept mix (grade i) ↔ Accept mix (grade j)) → i = j := by decide +kernel
    exact congrArg grade (t _ _ a b)
  · intro h
    apply (distinguish ..).mpr
    intro k
    unfold total at h
    funext q
    simp only [extra,total,List.foldl_append,h]

theorem lost :
    ¬ ∃ d : State old → State extra, ∀ h, d (save old h) = save extra h := by
  rintro ⟨d,k⟩
  have e := (oldIff [.add mix] [.add full]).mpr rfl
  have impossible := congrArg d e
  rw [k,k] at impossible
  have ne := (extraIff ..).mp impossible
  have z := congrArg (fun u : D => u.get 1) ne
  contradiction

#print axioms oldIff
#print axioms extraIff
#print axioms lost
end Z3.Grades
