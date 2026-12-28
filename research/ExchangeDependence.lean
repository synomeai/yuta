import research.ExchangeWires
import research.ExecutionCompilerDependencies
import research.CheckerRuleMorphismLaws

namespace M1.Dependence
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

theorem lower (e : Enough read see keep) : ∀ i, Needed read see i → keep i := by
  classical
  rintro i ⟨x,y,eq,n⟩
  obtain ⟨j,k,ne⟩ := (hits read see keep).mp e x y n
  by_cases h : j = i
  · exact h ▸ k
  · exact False.elim (ne (eq j h))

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

theorem exactSupport [DecidableEq I] (all : List I) (cover : ∀ i, i ∈ all)
    (f : (I → V) → O) :
    Enough id f keep ↔ ∀ i, Needed id f i → keep i := by
  refine ⟨lower _ _ _,fun lo x y h => along _ _ _ lo (edit keep x y h all ?_)⟩
  exact fun i ne => False.elim (ne (cover i))

-- Two keys always change together. Either suffices, their intersection does not.
def mirror (x _ : Bool) := x
theorem coupled :
    (∀ i, Enough mirror id (· = i)) ∧ (∀ i, ¬ Needed mirror id i) ∧
    ¬ Enough mirror id (fun _ => False) := by
  refine ⟨fun i _ _ h => h i rfl,?_,fun h => Bool.noConfusion (h true false (by simp))⟩
  rintro i ⟨x,y,e,ne⟩
  exact ne (e (!i) (by cases i <;> decide))

open UK2 UK4 UK4.Increment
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
end M1.Dependence

namespace M1.Dependence
open UK2 UK3 Wiring Exchange
variable {I V O : Type} {d : Env} {g h : Ctx}
-- A dependency for future exchange is a dependency of at least one complete
-- observation. The witness includes the consumer and the supplier.
def Profile (sig : Signature d) (obs : ∀ i j, Wire d i j → O) (a : Wire d g h) :=
  fun i j (p : Wire d i g) (q : Wire d h j) => obs i j (join sig (join sig p a) q)

theorem future [DecidableEq I] (all : List I) (cover : ∀ i, i ∈ all)
    (sig : Signature d) (obs : ∀ i j, Wire d i j → O) (build : (I → V) → Wire d g h)
    (keep : I → Prop) :
    (∀ x y, (∀ i, keep i → x i = y i) → Eqv sig obs (build x) (build y)) ↔
    ∀ i, Needed id (fun x => Profile sig obs (build x)) i → keep i := by
  rw [← exactSupport keep all cover]
  constructor
  · intro ok x y e
    funext i j p q
    exact ok x y e i j p q
  · intro ok x y e i j p q
    exact congrArg (fun z => z i j p q) (ok x y e)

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
    discard <| UK4.compile b 3 t
    discard <| UK4.compile c 3 t
  IO.ofExcept trial
  IO.println "M1-K6: two checked variants, absent family rejected before execution"
#print axioms future
end M1.Dependence
