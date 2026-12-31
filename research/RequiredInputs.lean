import research.Information
import Yuta.Kernel.Minimality
import research.RequirementExchange
import research.ProgramDependencies
import research.DeclarationMorphismLaws

namespace Yuta.Decision.Dependence
variable {W I V O : Type}
-- W contains only admissible worlds. A key may be a type, law, cost or provider.
def Enough (read : W → I → V) (see : W → O) (keep : I → Prop) :=
  ∀ x y, (∀ i, keep i → read x i = read y i) → see x = see y

def Needed (read : W → I → V) (see : W → O) (i : I) :=
  ∃ x y, (∀ j, j ≠ i → read x j = read y j) ∧ see x ≠ see y

variable (read : W → I → V) (see : W → O) (keep : I → Prop)

theorem hits : Enough read see keep ↔
    ∀ x y, see x ≠ see y → ∃ i, keep i ∧ read x i ≠ read y i := by
  classical
  constructor
  · intro e x y ne
    apply Classical.byContradiction; intro bad
    exact ne (e x y (fun i k => Classical.byContradiction fun n => bad ⟨i,k,n⟩))
  · intro h x y same
    apply Classical.byContradiction
    intro n
    obtain ⟨i,k,ne⟩ := h x y n
    exact ne (same i k)

/-- Even on a restricted domain, a single-coordinate witness is exactly
membership in every sufficient support. Their intersection need not suffice. -/
theorem needed_iff (i : I) :
    Needed read see i ↔ Minimality.required (Enough read see) id i := by
  constructor
  · rintro ⟨x,y,agree,ne⟩ s h
    exact Classical.byContradiction fun absent =>
      ne (h x y fun j k => agree j fun e => absent (e ▸ k))
  · intro h
    apply Classical.byContradiction; intro no
    exact h (· ≠ i) (fun x y eq => Classical.byContradiction fun ne =>
      no ⟨x,y,eq,ne⟩) rfl

theorem lower (e : Enough read see keep) : ∀ i, Needed read see i → keep i :=
  fun i h => (needed_iff read see i).mp h keep e

-- The admissible worlds need only admit a finite path of one-coordinate edits
-- between worlds agreeing on keep, without editing keep itself.
inductive Path (read : W → I → V) (keep : I → Prop) : W → W → Prop where
  | stop (x) : Path read keep x x
  | step {x y z i} : ¬ keep i → (∀ j, j ≠ i → read x j = read y j) →
      Path read keep y z → Path read keep x z

theorem along (lo : ∀ i, Needed read see i → keep i) {x y} (p : Path read keep x y) :
    see x = see y := by
  induction p with
  | stop => rfl
  | @step x y z i nk e _ ih =>
    exact Eq.trans (Classical.byContradiction fun ne => nk (lo i ⟨x,y,e,ne⟩)) ih

theorem edit [DecidableEq I] (x y : I → V) (same : ∀ i, keep i → x i = y i)
    (todo : List I) (rest : ∀ i, i ∉ todo → x i = y i) : Path id keep x y := by
  induction todo generalizing x with
  | nil =>
    have h : x = y := funext fun i => rest i (by simp)
    rw [h]; exact .stop _
  | cons i is ih =>
    by_cases e : x i = y i
    · apply ih x same
      intro j out
      by_cases h : j = i
      · exact h.symm ▸ e
      · exact rest j (by simp [h,out])
    · let z := fun j => if j = i then y j else x j
      refine .step (i := i) (y := z) (fun k => e (same i k)) ?_ (ih z ?_ ?_)
      · intro j ne; simp [z,ne]
      · intro j k; simp only [z,same j k,ite_self]
      · intro j out
        by_cases h : j = i
        · simp [z,h]
        · simpa [z,h] using rest j (by simp [h,out])

/-- Connectivity by admissible edits suffices. No enumeration of the
coordinates or independence of the entire input space is needed here. -/
theorem support_of_path
    (connect : ∀ x y, (∀ i, keep i → read x i = read y i) → Path read keep x y) :
    Enough read see keep ↔ ∀ i, Needed read see i → keep i :=
  ⟨lower _ _ _,fun lo x y h => along _ _ _ lo (connect x y h)⟩

theorem exactSupport (all : List I) (cover : ∀ i, i ∈ all)
    (f : (I → V) → O) :
    Enough id f keep ↔ ∀ i, Needed id f i → keep i := by
  classical
  refine support_of_path _ _ _ fun x y h => edit keep x y h all ?_
  exact fun i ne => False.elim (ne (cover i))

-- Two keys always change together. Either suffices, their intersection does not.
def mirror (x _ : Bool) := x
theorem coupled :
    (∀ i, Enough mirror id (· = i)) ∧ (∀ i, ¬ Needed mirror id i) ∧
    ¬ Enough mirror id (fun _ => False) := by
  refine ⟨fun i _ _ h => h i rfl,?_,fun h => Bool.noConfusion (h true false (by simp))⟩
  rintro i ⟨x,y,e,ne⟩
  exact ne (e (!i) (by cases i <;> decide))

open Yuta.Term Yuta.ProgramEvaluation Yuta.ProgramEvaluation.Increment
theorem footprint (n : Nat) (t : Expr) :
    Enough family (fun d => compile d n t) (fun i => i ∈ keys t) :=
  fun _ _ eq => compileEq n t eq

-- An index argument is absent from emitted code even on successful codegen.
def ignored (k : String) : Expr :=
  .lam .once lin (.fam "Input" []) (.app (.lam .once .index (.fam k []) (.var 1)) (.intro k 0 []))

theorem overestimate (k : String) :
    k ∈ keys (ignored k) ∧
    (∀ d, ∃ c, compile d 3 (ignored k) = .ok c) ∧
    Enough family (fun d => compile d 3 (ignored k)) (fun _ => False) := by
  refine ⟨by simp [keys,ignored],fun d => ⟨_,rfl⟩,fun _ _ _ => rfl⟩

#print axioms hits
#print axioms exactSupport
#print axioms coupled
#print axioms footprint
#print axioms overestimate
end Yuta.Decision.Dependence

namespace Yuta.Decision.Dependence
open Yuta.Term Yuta.Metatheory Wiring Exchange
variable {I V O : Type} {d : Env} {g h : Ctx}
-- A dependency for future exchange is a dependency of at least one complete
-- observation. The witness includes the consumer and the supplier.
def Profile (sig : Signature d) (obs : ∀ i j, Wire d i j → O) (a : Wire d g h) :=
  fun i j (p : Wire d i g) (q : Wire d h j) => obs i j (join sig (join sig p a) q)

theorem profile_eq (sig : Signature d) (obs : ∀ i j, Wire d i j → O) (a b : Wire d g h) :
    Profile sig obs a = Profile sig obs b ↔ Eqv sig obs a b := by
  simp only [Profile, funext_iff, Eqv]

theorem future (all : List I) (cover : ∀ i, i ∈ all)
    (sig : Signature d) (obs : ∀ i j, Wire d i j → O) (build : (I → V) → Wire d g h)
    (keep : I → Prop) :
    (∀ x y, (∀ i, keep i → x i = y i) → Eqv sig obs (build x) (build y)) ↔
    ∀ i, Needed id (fun x => Profile sig obs (build x)) i → keep i := by
  simp only [← exactSupport keep all cover, Enough, profile_eq, id_eq]

#eval show IO Unit from do
  let trial : E Unit := do
    let a ← declareData {} "Input" ⟨[],[⟨[],[]⟩]⟩
    let b ← declareData a "Ignored" ⟨[],[⟨[],[]⟩]⟩
    let c ← declareData a "Ignored" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
    let ty := Expr.pi .once lin (.fam "Input" []) (.fam "Input" [])
    let q := Request.mk [] ty
    let t := ignored "Ignored"
    q.check b t
    q.check c t
    unless !(q.check a t).isOk do throw "missing type accepted"
    discard <| Yuta.ProgramEvaluation.compile b 3 t
    discard <| Yuta.ProgramEvaluation.compile c 3 t
  IO.ofExcept trial
  IO.println "M1-K6: two checked variants, absent family rejected before execution"
#print axioms future
end Yuta.Decision.Dependence

namespace Yuta.Information
variable {X M I Y : Type}
open Yuta.Decision.Dependence
theorem fields (read : X → I → M) (see : X → Y) (keep : I → Prop) :
    Enough read see keep ↔ Keeps (fun x (i : Subtype keep) => read x i.val) see :=
  ⟨fun h x y e => h x y fun i hi => congrFun e ⟨i,hi⟩,
   fun h x y e => h x y (funext fun i => e i.val i.property)⟩

open Yuta.Term Yuta.Metatheory Yuta.Decision.Wiring Yuta.Decision.Exchange
theorem clients {d : Env} {g h : Ctx} (sig : Signature d)
    (obs : ∀ i j, Wire d i j → Y) (send : Wire d g h → M) :
    Keeps send (Profile sig obs) ↔ ∀ a b, send a = send b → Eqv sig obs a b := by
  simp only [Keeps, profile_eq]

end Yuta.Information
