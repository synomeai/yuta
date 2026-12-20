import research.Composition
import Tests.ContractSwap

namespace Yuta.K2.Tests.Composition
open Conv.ContractClient Conv.ContractSwap ContractSwap
open Conv.Composition

def env : Env Bool Wire Writer Reader Nat :=
  ⟨codecs,fun _ => (10,20),fun _ => (10,20),fun i => some (if i = 0 then 20 else 10)⟩

def pairOf {α : Type} (x y : α) : Fin 2 → α := fun i => if i = 0 then x else y
def choose (x y : Writer) (j : Reader) : Selection Writer Reader 2 :=
  ⟨pairOf x y,j⟩
def product := choose .original .tagged .shared
def inverse := choose .tagged .original .shared
def proofs : Fin 2 → Evidence codecs := pairOf first second
def swap := pairOf (1 : Fin 2) 0

#guard Conv.Composition.check env product proofs id
#guard covers env product proofs
-- Complete collection but the explicit mapping is wrong.
#guard !(Conv.Composition.check env product proofs swap)
#guard Conv.Composition.check env product (proofs ∘ swap) swap
#guard !(covers env product (pairOf first first))
#guard !(covers env product (pairOf first localOnly))
#guard !(covers env (choose .original .broken .shared) proofs)
#guard !(covers env (choose .original .tagged .taggedOnly) proofs)

-- One proof can fill two distinct uses with the same concrete target.
def repeated := choose .original .original .shared
def singleProof : Fin 1 → Evidence codecs := fun _ => first
#guard Conv.Composition.check env repeated singleProof (fun _ => 0)
#guard !(covers env product singleProof)
-- Same obligation can also be proved independently.
def otherProof : Evidence codecs :=
  ⟨.original,.shared,fun x => by cases x <;> rfl⟩
#guard Conv.Composition.check env repeated (pairOf first otherProof) id

-- Three sites; two providers and two proofs. All nine ordered migrations
-- use exactly the same client theorem, including same-provider pairs.
def group : Selection Writer Reader 3 :=
  ⟨fun i => if i = 1 then .tagged else .original,.shared⟩
def routes : Fin 3 → Fin 2 := fun i => if i = 1 then 1 else 0
theorem valid : Conv.Composition.check env group proofs routes = true := by decide
example (u v : Fin 3) (x : Bool) :
    observe ⟨codecs.write (group.write u),codecs.write (group.write v),codecs.read .shared⟩ x
      (Conv.compile 8 Conv.ContractClient.api migrate) = some (.inl x) :=
  allMigrations valid u v x

-- A matching Lean carrier and both laws cannot repair origin mismatches.
def foreignWriter := { env with writerTypes := fun i => if i = Writer.tagged then (10,30) else (10,20) }
def wrongTable := { env with owners := fun i => some (if i = 0 then 10 else 20) }
#guard !(covers foreignWriter product proofs)
#guard !(covers wrongTable product proofs)

-- Swapping BOTH providers and proofs specifies another valid product.
-- The same unordered pool of laws cannot determine the intended output.
#guard Conv.Composition.check env inverse proofs swap
example (x : Bool) :
    codecs.write (product.write 1) x ≠ codecs.write (inverse.write 1) x := by
  intro h
  have e := congrArg Prod.snd h
  contradiction

-- A consistent change of both origins is invisible to a purely internal check.
def relabeled : Env Bool Wire Writer Reader Nat :=
  ⟨codecs,fun _ => (10,30),fun _ => (10,30),fun i => some (if i = 0 then 30 else 10)⟩
#guard Conv.Composition.check relabeled product proofs id
#guard !(productCheck relabeled product product (10,20) proofs id)
#guard !(productCheck env product inverse (10,20) proofs swap)
#guard productCheck env product product (10,20) proofs id
#guard productCheck env inverse inverse (10,20) proofs swap

-- Exhaust the ordered 3 × 3 × 3 selections and 4 × 4 proof assignments.
def archive : Fin 4 → Evidence codecs
  | 0 => first
  | 1 => second
  | 2 => localOnly
  | _ => ⟨.original,.legacy,legacy.law⟩
def writersAvailable : List Writer := [.original,.tagged,.broken]
def readersAvailable : List Reader := [.shared,.taggedOnly,.legacy]
def selections := writersAvailable.flatMap fun x => writersAvailable.flatMap fun y =>
  readersAvailable.map (choose x y)
def assignments := (List.finRange 4).flatMap fun x => (List.finRange 4).map (pairOf x)
def results := selections.flatMap fun s => assignments.map fun route =>
  (covers env s archive, Conv.Composition.check env s archive route)
#guard results.length == 432
#guard (selections.filter fun s => covers env s archive).length == 6
#guard (results.filter fun row => row.2).length == 6
#guard (results.filter fun row => row.1 && !row.2).length == 90

end Yuta.K2.Tests.Composition
