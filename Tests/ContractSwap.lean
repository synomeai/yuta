import research.ContractSwap

namespace Yuta.K2.Tests.ContractSwap
open Conv.ContractClient Conv.ContractSwap

inductive Writer where | original | tagged | broken
  deriving DecidableEq
inductive Reader where | shared | taggedOnly | legacy
  deriving DecidableEq

abbrev Wire := Bool × Bool

def codecs : Registry Bool Wire Writer Reader where
  write
    | .original, x => (x,false)
    | .tagged, x => (!x,true)
    | .broken, x => (x,true)
  read
    | .shared, (x,tag) => if tag then !x else x
    | .taggedOnly, (x,_) => !x
    | .legacy, (x,_) => x

def first : Evidence codecs := ⟨.original,.shared,fun _ => rfl⟩
def second : Evidence codecs := ⟨.tagged,.shared,fun x => by cases x <;> rfl⟩
def localOnly : Evidence codecs := ⟨.tagged,.taggedOnly,fun x => by cases x <;> rfl⟩

-- Replace the writer and its proof. No changes to the consumer.
def old : Bound codecs .original .shared :=
  (bindEvidence .original .shared first).get (by decide)
def next : Bound codecs .tagged .shared :=
  (bindEvidence .tagged .shared second).get (by decide)

theorem differentWire (w : Wire) : old.run w ≠ next.run w := by
  unfold Bound.run
  rw [rewriteBehavior,rewriteBehavior]
  intro h
  have e := congrArg Prod.snd (Option.some.inj h)
  contradiction

example (w : Wire) :
    (old.run w).map (codecs.read .shared) = (next.run w).map (codecs.read .shared) :=
  interchangeable old next id w
example (x : Bool) : (next.run (codecs.write .original x)).map (codecs.read .shared) = some x :=
  upgrade old next x

#guard (bindEvidence .tagged .shared first).isNone
#guard (bindEvidence .tagged .shared localOnly).isNone
#guard (bindEvidence .broken .shared first).isNone
#guard (bindEvidence .broken .shared second).isNone
#guard (bindEvidence .tagged .taggedOnly localOnly).isSome

theorem brokenCannotBind : ¬ Nonempty (Bound codecs .broken .shared) := by
  rintro ⟨b⟩
  have e := b.law false
  contradiction

-- Both versions can be correct in isolation while an old value is
-- silently inverted on migration with the new version's private reader.
def privatePair : Bound codecs .tagged .taggedOnly :=
  (bindEvidence .tagged .taggedOnly localOnly).get (by decide)

theorem incompatible (x : Bool) :
    (privatePair.run (codecs.write .original x)).map (codecs.read .taggedOnly) = some (!x) := by
  rw [privatePair.preserves]
  rfl

-- A new environment can reuse the same names for different operations.
def edited : Registry Bool Wire Writer Reader :=
  { codecs with write := fun i => codecs.write (if i = .tagged then .broken else i) }

theorem sameNamesInsufficient : ¬ Nonempty (Bound edited .tagged .shared) := by
  rintro ⟨b⟩
  exact brokenCannotBind ⟨⟨b.law⟩⟩

-- Legacy and shared differ on tagged data but agree on original output.
def legacy : Bound codecs .original .legacy := ⟨fun _ => rfl⟩
example : codecs.read .legacy (false,true) ≠ codecs.read .shared (false,true) := by decide
example (x : Bool) : (next.run (codecs.write .original x)).map (codecs.read .shared) = some x :=
  upgradeReader legacy next (fun _ => rfl) x

-- Changing the tagged writer invalidates second but leaves first usable.
def stillGood : Bound edited .original .shared :=
  old.rebase (fun _ => rfl) (fun _ => rfl)

end Yuta.K2.Tests.ContractSwap
