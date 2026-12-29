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

/- A module with just one earlier import shares its entire tail with it.
Stop indexing at the first unsupported edge. Missing keys use the general walk. -/
private abbrev Views := HashMap String (List String)

private def extend (t : Views) (m : Module) : Option (List String) :=
  match usesOf m ++ m.via.toList ++ m.of.toList with
  | [] => some []
  | [x] => t[x]?
  | _ => none

private def scan (stop : Module → Bool) (t : Views) : List Module → Views
  | [] => t
  | m::ms =>
    if m.name ∈ t then t else
    match extend t m with
    | none => t
    | some xs =>
      let more := t.insert m.name (m.name::xs)
      if stop m then more else scan stop more ms

private def Valid (next : String → List String) (t : Views) :=
  ∀ x xs, t[x]? = some xs →
    (∀ y ∈ xs, ∀ z ∈ next y, z ∈ t ∧ z ≠ x) ∧
    ∀ dom : List String, (∀ y ∈ t, y ∈ dom) →
    xs = walk next [x] dom

private theorem scan_eq (stop next t ms)
    (ok : Valid next t) (rest : ∀ y ∉ t, next y = importsOf ms y) :
    Valid next (scan stop t ms) ∧
      ∀ y ∈ scan stop t ms, y ∈ t ∨ y ∈ ms.map Module.name := by
  induction ms generalizing t with
  | nil => simp [scan,ok]
  | cons m ms ih =>
    rw [scan]
    split
    · exact ⟨ok,fun _ h => .inl h⟩
    rename_i fresh
    split
    · exact ⟨ok,fun _ h => .inl h⟩
    rename_i xs e
    have a : next m.name = usesOf m ++ m.via.toList ++ m.of.toList := by
      simp [rest _ fresh,importsOf]
    have b : Valid next (t.insert m.name (m.name::xs)) := by
      intro x ys h
      rw [HashMap.getElem?_insert] at h
      split at h
      · rename_i eq
        have := eq_of_beq eq
        subst x
        cases h
        constructor
        · have old : ∀ y ∈ m.name::xs, ∀ z ∈ next y, z ∈ t := by
            unfold extend at e
            split at e
            · rename_i he
              cases e
              simp [a,he]
            · rename_i z he
              intro y hy u hu
              rcases List.mem_cons.mp hy with rfl | hy
              · rw [a,he,List.mem_singleton] at hu
                subst u
                exact HashMap.mem_iff_isSome_getElem?.mpr (by simp [e])
              · exact ((ok _ _ e).1 _ hy _ hu).1
            · cases e
          intro y hy z hz
          have := old y hy z hz
          exact ⟨by simp [this],by rintro rfl; contradiction⟩
        intro dom cover
        have mem := cover m.name (by simp)
        rw [walk,dite_eq_left mem,a,List.nil_append]
        unfold extend at e
        split at e
        · rename_i he
          cases e
          rw [he,walk]
        · rename_i z he
          rw [he]
          exact congrArg (m.name :: ·) ((ok z _ e).2 _ fun y hy =>
            List.mem_erase_of_ne (by rintro rfl; contradiction) |>.mpr (cover y (by simp [hy])))
        · cases e
      · constructor
        · intro y hy z hz
          obtain ⟨mem,ne⟩ := (ok _ _ h).1 y hy z hz
          exact ⟨by simp [mem],ne⟩
        · exact fun dom cover => (ok _ _ h).2 _ fun y hy => cover y (by simp [hy])
    have c : ∀ y ∉ t.insert m.name (m.name::xs), next y = importsOf ms y := by
      intro y hy
      simp only [HashMap.mem_insert,not_or] at hy
      simp [rest _ hy.2,importsOf,hy.1]
    split
    · refine ⟨b,fun y hy => ?_⟩
      simp only [HashMap.mem_insert,List.map_cons,List.mem_cons] at *
      grind
    obtain ⟨d,f⟩ := ih _ b c
    refine ⟨d,fun y hy => ?_⟩
    have := f y hy
    simp only [HashMap.mem_insert,List.map_cons,List.mem_cons,beq_iff_eq] at *
    grind

structure Index where
  get : Module → List String

private def ordered (ms : List Module) (stop : Module → Bool) : Index :=
  let t := scan stop ∅ ms
  ⟨fun m => match t[m.name]? with
    | some xs => xs
    | none => full ms m⟩

private theorem ordered_eq (ms stop) : (ordered ms stop).get = visible ms := by
  unfold ordered
  funext m
  have ⟨a,b⟩ := scan_eq stop (importsOf ms) ∅ ms (by simp [Valid]) (by simp)
  dsimp
  split
  · exact (a _ _ (by assumption)).2 _ fun y h => (b y h).resolve_left (by simp)
  · rw [full_eq]

/-- An isolated module needs no queue. Use the first matching declaration
even when the supplied module is a different one with the same name. -/
def sight (ms : List Module) (m : Module) :=
  if (importsOf ms m.name).isEmpty then
    if ms.any (·.name == m.name) then [m.name] else []
  else (ordered ms (·.name == m.name)).get m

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
  · rw [ordered_eq]

def views (ms : List Module) : Index :=
  if ms.length < 32 then ⟨visible ms⟩ else ordered ms (fun _ => false)

def index (ms : List Module) : Index := ⟨visible ms⟩

@[csimp] theorem index_eq : @index = @views := by
  funext ms
  unfold index views
  split
  · rfl
  · rw [← ordered_eq ms (fun _ => false)]

def cycle (ms : List Module) (m : Module) (xs : List String) :=
  if xs.length ≤ 1 then circle ms m xs else
  let read := readImports (build ms.length ms)
  xs.find? fun x => (read x).contains m.name

@[csimp] theorem circle_eq : @circle = @cycle := by
  funext ms m xs
  unfold cycle
  split
  · rfl
  · simp only [next_eq,circle]

/-- An indexed path only points back to earlier modules. -/
structure Checked where
  get : Module → List String × Option String

def plain (ms : List Module) : Checked :=
  ⟨fun m => let xs := visible ms m; (xs,circle ms m xs)⟩

/-- General walks share both the import table and the initial multiplicities. -/
@[noinline] private def walks (ms : List Module) : Checked :=
  let next := readImports (build ms.length ms)
  let domain := ms.map Module.name
  let n := domain.length
  let initial := counts domain
  ⟨fun m =>
    let xs := (explore next n {dList := [m.name]} initial).map Prod.fst
    (xs,xs.find? fun y => (next y).contains m.name)⟩

private theorem walks_eq (ms) : walks ms = plain ms := by
  have e (next roots domain) :
      explore next (List.length domain) {dList := roots} (counts domain) =
      rows next (walk next roots domain) := search_eq next roots domain
  simp only [walks,plain,next_eq,e,keys_rows,visible,circle]

@[noinline] def checked (ms : List Module) : Checked :=
  if ms.length < 16 then plain ms else
  let t := scan (fun _ => false) ∅ ms
  let rest := Thunk.mk fun _ => walks ms
  ⟨fun m => match t[m.name]? with
    | some xs => (xs,none)
    | none => rest.get.get m⟩

theorem checked_eq (ms) : checked ms = plain ms := by
  unfold checked
  split
  · rfl
  simp only [Thunk.get,walks_eq,plain]
  congr 1
  funext m
  split
  · rename_i xs h
    obtain ⟨ok,keys⟩ := scan_eq (fun _ => false) (importsOf ms) ∅ ms (by simp [Valid]) (by simp)
    obtain ⟨clean,eq⟩ := ok _ _ h
    have e : xs = visible ms m := eq _ fun y hy => (keys y hy).resolve_left (by simp)
    simp only [← e,circle]
    symm
    congr 1
    apply List.find?_eq_none.mpr
    intro y hy mem
    exact (clean y hy _ (List.contains_iff_mem.mp mem)).2 rfl
  · rfl

end Surface.ImportIndex
