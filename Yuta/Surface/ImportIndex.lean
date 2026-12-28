import Yuta.Surface.Mates

/-! Keep the first module of each name, even before duplicate checking. -/
namespace Surface.ImportIndex
open Std Names

def build (cap : Nat) : List Module → HashMap String Module
  | [] => HashMap.emptyWithCapacity cap
  | m::ms => (build cap ms).insert m.name m

def lookup (ms : List Module) : String → Option Module :=
  let table := build ms.length ms
  fun x => table[x]?

theorem lookup_eq (ms : List Module) (x : String) :
    lookup ms x = ms.find? (·.name == x) := by
  simp only [lookup]
  generalize ms.length = cap
  induction ms with
  | nil => simp [build]
  | cons m ms ih =>
    simp only [build, HashMap.getElem?_insert, ih, List.find?_cons]
    cases m.name == x <;> rfl

def readImports (table : HashMap String Module) (x : String) :=
  match table[x]? with
    | none => []
    | some m => usesOf m ++ m.via.toList ++ m.of.toList

theorem next_eq (ms : List Module) : readImports (build ms.length ms) = importsOf ms := by
  funext x
  have e := lookup_eq ms x
  simp only [lookup] at e
  simp only [readImports,e,importsOf]
  cases ms.find? (·.name == x) <;> rfl

def full (ms : List Module) (m : Module) :=
  (search (readImports (build ms.length ms)) [m.name] (ms.map Module.name)).map Prod.fst

theorem full_eq : @visible = @full := by
  funext ms m
  simp only [full,next_eq,search_eq,keys_rows,visible]

/-- An isolated module needs no queue. Use the first matching declaration
even when the supplied module is a different one with the same name. -/
def sight (ms : List Module) (m : Module) :=
  if (importsOf ms m.name).isEmpty then
    if ms.any (·.name == m.name) then [m.name] else []
  else full ms m

@[csimp] theorem visible_eq : @visible = @sight := by
  funext ms m
  unfold sight
  split
  · rename_i h
    have e : ms.any (·.name == m.name) = true ↔ m.name ∈ ms.map Module.name := by
      simp [List.mem_map]
    unfold visible
    rw [walk]
    simp only [List.isEmpty_iff.mp h,List.nil_append,e]
    split <;> rw [walk]
  · rw [full_eq]

def cycle (ms : List Module) (m : Module) (xs : List String) :=
  let read := readImports (build ms.length ms)
  xs.find? fun x => (read x).contains m.name

@[csimp] theorem circle_eq : @circle = @cycle := by
  funext ms m xs
  simp only [cycle,next_eq,circle]

end Surface.ImportIndex
