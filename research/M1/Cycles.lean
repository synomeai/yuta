import research.M1.Composition
import Yuta.Surface.Link
import research.kernel.Parameters.Canonical
import research.kernel.Parameters.Renaming
namespace M1.Cycles
open UK2 UK3

-- A dependency rank is sufficient even without an explicit finite graph.
variable {I V : Type}
def sweep (f : (I → V) → I → V) (seed : I → V) : Nat → I → V
  | 0 => seed
  | n+1 => f (sweep f seed n)

def Ranked (f : (I → V) → I → V) (height : I → Nat) :=
  ∀ i x y, (∀ j, height j < height i → x j = y j) → f x i = f y i

theorem stable {f : (I → V) → I → V} {height : I → Nat} (r : Ranked f height)
    (x y : I → V) (m n : Nat) (i : I) (a : height i < m) (b : height i < n) :
    sweep f x m i = sweep f y n i := by
  match m,n with
  | m+1,n+1 =>
    apply r
    intro j l
    exact stable r x y m n j (by omega) (by omega)
  | 0,_ | _,0 => omega
termination_by m

theorem solves {f : (I → V) → I → V} {height : I → Nat} (r : Ranked f height)
    (seed : I → V) (N : Nat) (bound : ∀ i, height i < N) :
    f (sweep f seed N) = sweep f seed N ∧
    ∀ y, f y = y → y = sweep f seed N := by
  constructor
  · funext i
    exact stable r seed seed (N+1) N i (by have := bound i; omega) (bound i)
  · intro y e
    have same (n) : sweep f y n = y := by
      induction n with
      | zero => rfl
      | succ n ih => rw [sweep,ih,e]
    exact (same N).symm.trans (funext fun i => stable r y seed N N i (bound i) (bound i))

-- Normalization is not involved in these syntactic equations.
theorem noFinite (x : Expr) : x ≠ Expr.app (.global "f") x := by
  intro e
  have h := congrArg sizeOf e
  simp at h

theorem manySolutions :
    ∃ x y : Expr, x ≠ y ∧ run (plug [x]) (.var 0) = x ∧ run (plug [y]) (.var 0) = y := by
  exact ⟨.univ 0,.univ 1,by simp,by simp [plug],by simp [plug]⟩

-- Unique fixed point, yet two initial values oscillate.
def flip : Option Bool → Option Bool := Option.map Bool.not
theorem uniqueButCycles :
    (∀ x, flip x = x ↔ x = none) ∧
    flip (some true) = some false ∧ flip (some false) = some true := by
  refine ⟨?_,rfl,rfl⟩
  intro x; cases x with
  | none => simp [flip]
  | some x => cases x <;> decide

def part (name : String) (uses : List String) : Surface.Part :=
  {spec := some name, world := {},
    modules := uses.map fun s => {pos := {},role := .spec,name := s,items := []}}

#eval show IO Unit from do
  let a := part "A" ["B"]
  let b := part "B" ["A"]
  let .error "Specs are filled in a circle" := Surface.order ["A","B"] 3 [a,b] []
    | throw (IO.userError "cycle accepted")
  let .ok ps := Surface.order ["A","B"] 3 [a,part "B" []] []
    | throw (IO.userError "DAG rejected")
  unless ps.map Surface.Part.spec == [some "B",some "A"] do throw (IO.userError "wrong order")
  IO.println "M1-K4d: cyclic and acyclic Surface.order controls passed"
#print axioms solves
#print axioms noFinite
#print axioms uniqueButCycles
end M1.Cycles
