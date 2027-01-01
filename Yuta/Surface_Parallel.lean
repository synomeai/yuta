import Yuta.Surface_Partition

namespace Surface

/-- The launch order is a permutation of positions. Names need not be unique. -/
structure Schedule where
  pick : {n : Nat} → Fin n → Fin n
  slot : {n : Nat} → Fin n → Fin n
  recover : ∀ {n} (i : Fin n), pick (slot i) = i
  unique : ∀ {n} (i : Fin n), slot (pick i) = i

def Schedule.forward : Schedule := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def Schedule.reverse : Schedule := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩

variable {α β : Type}

/-- Materialize the array of futures before waiting on the first one. -/
@[noinline] private def launch (s : Schedule) (f : α → β) (xs : Array α) :=
  Array.ofFn fun i : Fin xs.size => Task.spawn fun _ => f xs[(s.pick i).val]

def Schedule.parallelMap (s : Schedule) (f : α → β) (xs : List α) : List β :=
  let tasks := launch s f xs.toArray
  List.ofFn fun i : Fin xs.length =>
    tasks[(s.slot i).val]'(by simp [tasks,launch]) |>.get

theorem Schedule.parallelMap_eq (s : Schedule) (f : α → β) (xs : List α) :
    s.parallelMap f xs = xs.map f := by
  apply List.ext_getElem (by simp [parallelMap])
  intro i hi hj
  simp only [parallelMap,launch,List.getElem_ofFn,Array.getElem_ofFn,List.getElem_map]
  simp [Task.spawn,s.recover]

end Surface
