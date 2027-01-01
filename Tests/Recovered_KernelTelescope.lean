import Yuta.Kernel_Evidence
import Yuta.Kernel_RelationalConversion

/-! A reusable binder tests the image of a copied type variable. -/
namespace Research.Recovered.Telescope
open Yuta.Term Yuta.Admission Yuta.Typing Yuta.Metatheory

def asks := Expr.pi .once .reuse (.var 0) (.univ 0)
abbrev marked (l : Nat) : Binder := ⟨.copied, .univ l⟩

variable {D : Fams} {g : Ctx} {l : Nat} {x : Expr}

theorem probe (D : Fams) (g : Ctx) (l : Nat) :
    Types D.sig (marked l :: g) asks (.univ (max l 1)) ∧ Shown D (marked l :: g) asks := by
  refine ⟨.pi (l := l) (r := 1) ?_ .univ, .pi ?_ .var .univ⟩
  · simpa [lift,mapVars,marked] using
      (Derivation.var (conversion := true) (resolve := Selected) (d := D.sig)
        (g := marked l :: g) (i := 0) (b := marked l) rfl)
  · intro _
    exact ⟨_,.refl,by simp [Yuta.Admission.copies,marks,marked]⟩

/-- One well-typed test suffices to check the evidence and copying
obligation for every use of a marked type in a dependent body. -/
theorem oneTest (ok : Ready D.sig) (formed : Formed D.sig g)
    (typed : Types D.sig g x (.univ l)) :
    Shown D g (Yuta.Term.subst [x] asks) ↔
      ∀ t, Has D.sig (marked l :: g) t → Shown D (marked l :: g) t →
        Shown D g (Yuta.Term.subst [x] t) := by
  constructor
  · intro h t has body
    rw [← runPlug,asks,runPi,runVar,runUniv] at h
    cases h with
    | pi need shown _ => exact body.plug (b := marked l) ok formed has typed (fun _ => need rfl) shown
  · exact fun every => every asks ⟨_,(probe D g l).1⟩ (probe D g l).2

def once := Expr.pi .once .index (.univ 0) (.univ 0)

/-- Typed images that are themselves shown still do not suffice. -/
theorem missingImage (D : Fams) :
    Types D.sig [marked 1] asks (.univ 1) ∧ Shown D [marked 1] asks ∧
    Maps D.sig (plug [once]) [marked 1] [] ∧
    (∀ i, Shown D [] (plug [once] i)) ∧
    ¬ Shown D [] (Yuta.Term.subst [once] asks) := by
  have ty : Types D.sig [] once (.univ 1) := .pi (l := 1) (r := 1) .univ .univ
  refine ⟨(probe D [] 1).1,(probe D [] 1).2, Maps.single (b := marked 1) ty, ?_, ?_⟩
  · intro i
    cases i with
    | zero => exact .pi (by intro h; contradiction) .univ .univ
    | succ n => exact .var
  · rw [← runPlug,asks,runPi,runVar,runUniv]
    intro h
    cases h with
    | pi need _ _ =>
      obtain ⟨_,r,c⟩ := need rfl
      change Star once _ at r
      obtain ⟨_,_,rfl,_⟩ := r.pi
      simp [Yuta.Admission.copies] at c

#print axioms probe
#print axioms oneTest
#print axioms missingImage
end Research.Recovered.Telescope

namespace Research.Recovered.Arity
open Yuta.Term Yuta.Admission.Many Yuta.Metatheory
private def identity := Expr.lam .once .index (.univ 0) (.var 0)
private def arm := Expr.lam .once .index (.univ 0) identity
private def fold (t : Expr) := Expr.elim "K" [[]] (.univ 0) [arm] t

/-- An arity-zero route and arity-zero constructor can still meet a
one-argument arm in raw syntax. Dropping the arm binder for every
scrutinee would identify identity with every term. -/
theorem noOpenDrop [Conv] [Conv.Free] :
    ¬ Conv.eq (fold (.var 0)) identity := by
  intro h
  let short := Expr.intro "K" 0 []
  have closed : Conv.eq (fold short) identity := by
    have e := Conv.Free.run (fun _ => short) h
    simpa [fold,arm,identity,up] using e
  have fire : Par (fold short) arm :=
    .iota (bits := []) (.same _) (.same _) (.same _) rfl rfl rfl
  have eq := Conv.trans (Conv.symm (Conv.of fire.join)) closed
  have collapse (t : Expr) : Conv.eq identity t := by
    have a := Par.beta (k := .once) (b := .index) (a := .univ 0)
      (Par.same identity) (Par.same t)
    have b := Par.beta (k := .once) (b := .index) (a := .univ 0)
      (Par.same (.var 0)) (Par.same t)
    have lhs : Par (.app arm t) identity := by
      simpa [arm,identity,Yuta.Term.subst,mapVars] using a
    have rhs : Par (.app identity t) t := by
      simpa [identity,Yuta.Term.subst,mapVars,lift_zero] using b
    exact Conv.trans (Conv.symm (Conv.of lhs.join))
      (Conv.trans (Conv.app eq (Conv.refl t)) (Conv.of rhs.join))
  have impossible := Conv.ofUniv (Conv.trans (Conv.symm (collapse (.univ 0))) (collapse (.univ 1)))
  contradiction

#print axioms noOpenDrop
end Research.Recovered.Arity
