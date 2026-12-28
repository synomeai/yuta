import Yuta.Surface.MatesCost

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

/-- Two passes for the index, one for the domain, two to count it.
Charge one queue removal per root or edge and an expansion per row. -/
def queueCount (ms : List Module) (m : Module) :=
  let rs := search (readImports (build ms.length ms)) [m.name] (ms.map Module.name)
  (rs.map Prod.fst,5*ms.length+1+edges rs+rs.length)

theorem walk_length (f roots xs) : (walk f roots xs).length ≤ xs.length := by
  induction roots, xs using walk.induct f with
  | case1 => simp [walk]
  | case2 rest x xs h ih =>
    rw [walk,dite_eq_left h,List.length_cons]
    have := (List.perm_cons_erase h).length_eq
    simp only [List.length_cons] at this
    omega
  | case3 rest x xs h ih => rwa [walk,dite_eq_right h]

theorem queue_ok (ms m) : (queueCount ms m).1 = full ms m ∧
    (queueCount ms m).2 ≤ 6*ms.length+1+volume (importsOf ms) (ms.map Module.name) := by
  refine ⟨rfl,?_⟩
  have h := search_le (readImports (build ms.length ms)) [m.name] (ms.map Module.name)
  simp only [queueCount,next_eq] at *
  rw [search_eq] at h ⊢
  rw [edges_rows] at h ⊢
  simp only [rows,List.length_map]
  have := walk_length (importsOf ms) [m.name] (ms.map Module.name)
  simp only [List.length_map] at this
  omega

def counted (ms : List Module) (m : Module) :=
  if (importsOf ms m.name).isEmpty then
    (if ms.any (·.name == m.name) then [m.name] else [],2*ms.length)
  else
    let r := queueCount ms m
    (r.1,r.2+ms.length)

theorem counted_ok (ms m) : (counted ms m).1 = sight ms m ∧
    (counted ms m).2 ≤ 7*ms.length+1+volume (importsOf ms) (ms.map Module.name) := by
  have ⟨a,b⟩ := queue_ok ms m
  simp only [counted,sight,a]
  split <;> exact ⟨rfl,by omega⟩

/-- Count module lookups. Scanning a module's items is separate. -/
def checked (ms : List Module) (m : Module) (xs : List String) :=
  let read := readImports (build ms.length ms)
  let rec go : List String → Option String × Nat
    | [] => (none,0)
    | x::ys =>
      if (read x).contains m.name then (some x,1) else
      let r := go ys
      (r.1,r.2+1)
  go xs

theorem checked_ok (ms m xs) :
    (checked ms m xs).1 = cycle ms m xs ∧ (checked ms m xs).2 ≤ xs.length := by
  unfold checked cycle
  induction xs with
  | nil => simp [checked.go]
  | cons x xs ih =>
    cases h : (readImports (build ms.length ms) x).contains m.name <;>
      simp only [checked.go, List.find?_cons, h, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      simp_all

end Surface.ImportIndex
