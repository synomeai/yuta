import Yuta.Surface.Syntax

/-! Candidates are grouped by priority. Only the first occupied group
counts, and ambiguity in it must not fall through to an outer scope. -/
namespace Surface
namespace Names
variable {α : Type}

/-- A declarative judgement. Every intervening scope must be empty for
this name, and the winning scope must offer exactly one binding. -/
inductive Resolves (a : α) : List (List α) → Prop where
  | here : Resolves a ([a] :: rest)
  | skip : Resolves a rest → Resolves a ([] :: rest)

def front : List (List α) → List α
  | [] => []
  | [] :: rest => front rest
  | xs :: _ => xs

def resolve (scopes : List (List α)) : Option α :=
  match front scopes with
  | [a] => some a
  | _ => none

theorem exactFront {a : α} {ss} : front ss = [a] ↔ Resolves a ss := by
  constructor
  · induction ss with
    | nil => simp [front]
    | cons xs ss ih =>
      cases xs with
      | nil => exact fun h => .skip (ih h)
      | cons x xs =>
        simp only [front, List.cons.injEq]
        rintro ⟨rfl,rfl⟩
        exact .here
  · intro h
    induction h with
    | here => rfl
    | skip _ ih => exact ih

theorem correct {a : α} {ss} : resolve ss = some a ↔ Resolves a ss := by
  rw [← exactFront]
  unfold resolve
  cases front ss with
  | nil => simp
  | cons x xs => cases xs <;> simp

theorem unique {a b : α} {ss} (p : Resolves a ss) (q : Resolves b ss) : a = b :=
  Option.some.inj (correct.mpr p |>.symm.trans (correct.mpr q))

theorem ambiguous (x y : α) (xs : List α) (rest : List (List α)) :
    resolve ((x :: y :: xs) :: rest) = none := rfl

/-- Reordering candidates of equal priority cannot change the answer. -/
theorem reorder {xs ys : List α} (p : xs.Perm ys) (rest : List (List α)) :
    resolve (xs :: rest) = resolve (ys :: rest) := by
  induction p with
  | nil => rfl
  | @cons x xs ys p _ =>
    have h := p.length_eq
    cases xs <;> cases ys <;> first | rfl | simp at h
  | swap => rfl
  | trans _ _ h k => exact h.trans k

/-- A stack of local binders contributes one priority level per binder. -/
def locals (x : String) (vars : List (String × α)) : List (List α) :=
  vars.map fun (y,v) => if x == y then [v] else []

theorem lookup (x : String) (vars : List (String × α)) (outer : List (List α)) :
    resolve (locals x vars ++ outer) = (vars.lookup x <|> resolve outer) := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨y,v⟩ := v
    by_cases h : x = y
    · subst y; simp [locals, List.lookup,resolve,front]
    · have ne : (x == y) = false := by simp [h]
      simp only [locals, List.map_cons, ne, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.lookup]
      exact ih

theorem unbound (x : String) (vars : List (String × α)) :
    vars.lookup x = none ↔ x ∉ vars.map Prod.fst := by
  induction vars with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨y,v⟩ := v
    by_cases h : x = y
    · subst y; simp [List.lookup]
    · have ne : (x == y) = false := by simp [h]
      simp only [List.lookup, ne]
      simpa [h] using ih

/-- The stack consulted when evaluating the function agrees with the
decision to keep a potential recursive call during the lexical walk. -/
theorem call_lookup (vars : List (String × α)) (f : String) (t : Syn) (xs bs) :
    (xs,bs) ∈ t.callsOf f (vars.map Prod.fst) ↔
      ∃ ts, local_ vars f ts = none ∧ ⟨f,false,ts,bs,some xs⟩ ∈ t.free false [] := by
  have e : ∀ ts : List Syn, (ts.isEmpty && (vars.map Prod.fst).contains f) = false ↔ local_ vars f ts = none := fun ts => by
    cases ts with
    | nil => rw [show local_ vars f [] = vars.lookup f from rfl,unbound]; simp only [List.isEmpty_nil,Bool.true_and,List.contains_iff_mem,Bool.eq_false_iff,ne_eq]
    | cons => exact ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [Syn.call_iff,e]

/-- Explore a finite domain. Each step consumes either a vertex or a pending
edge. No depth bound, including when dependencies form cycles. -/
def walk (next : String → List String) (todo remaining : List String) : List String :=
  match todo with
  | [] => []
  | x::xs =>
    if _h : x ∈ remaining then
      x :: walk next (xs ++ next x) (remaining.erase x)
    else walk next xs remaining
termination_by (remaining.length, todo.length)
decreasing_by
  · apply Prod.Lex.left
    simp [List.length_erase_of_mem _h]
    exact Nat.sub_lt (List.length_pos_of_mem _h) (by decide)
  · exact Prod.Lex.right _ (by simp)

variable (next : String → List String) (todo remaining : List String)
theorem closed :
    (∀ x ∈ todo, x ∈ remaining → x ∈ walk next todo remaining) ∧
    ∀ x ∈ walk next todo remaining, ∀ y ∈ next x, y ∈ remaining → y ∈ walk next todo remaining := by
  induction todo, remaining using walk.induct next with
  | case1 => simp [walk]
  | case2 rest x xs h ih =>
    rw [walk, dite_eq_left h]
    have add : ∀ y ∈ rest, y ∈ xs ++ next x ∨ y ∈ walk next (xs ++ next x) (rest.erase x) →
        y ∈ x :: walk next (xs ++ next x) (rest.erase x) := by
      intro y hy p
      by_cases e : y = x
      · simp [e]
      exact List.mem_cons_of_mem _ (p.elim (fun k => ih.1 y k (by simpa [List.mem_erase_of_ne e] using hy)) id)
    constructor
    · intro y k hy
      rcases List.mem_cons.mp k with rfl | k
      · simp
      exact add y hy (.inl (List.mem_append_left _ k))
    · intro z hz y k hy
      rcases List.mem_cons.mp hz with rfl | hz
      · exact add y hy (.inl (List.mem_append_right _ k))
      by_cases e : y = x
      · simp [e]
      exact .tail _ (ih.2 z hz y k (by simpa [List.mem_erase_of_ne e] using hy))
  | case3 rest x xs h ih =>
    rw [walk, dite_eq_right h]
    exact ⟨by simpa [h] using ih.1, ih.2⟩

/-- The least set containing the roots and closed under visible edges.
The domain is the set of available modules (or functions). -/
inductive Reach (next : String → List String) (roots domain : List String) : String → Prop
  | start : x ∈ roots → x ∈ domain → Reach next roots domain x
  | step : Reach next roots domain x → y ∈ next x → y ∈ domain → Reach next roots domain y

theorem least (P : String → Prop) (root : ∀ x ∈ todo, x ∈ remaining → P x)
    (step : ∀ x, P x → ∀ y ∈ next x, y ∈ remaining → P y) : ∀ x ∈ walk next todo remaining, P x := by
  induction todo, remaining using walk.induct next with
  | case1 => simp [walk]
  | case2 rest x xs h ih =>
    rw [walk, dite_eq_left h]
    have hx := root x (by simp) h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    refine ih ?_ ?_ z hz
    · intro y hy mem
      rcases List.mem_append.mp hy with k | k
      · exact root y (.tail _ k) (List.mem_of_mem_erase mem)
      · exact step x hx y k (List.mem_of_mem_erase mem)
    · exact fun a ha b hb mem => step a ha b hb (List.mem_of_mem_erase mem)
  | case3 rest x xs h ih =>
    rw [walk, dite_eq_right h]
    exact ih (fun y hy => root y (.tail _ hy)) step

theorem walk_iff {x} : x ∈ walk next todo remaining ↔ Reach next todo remaining x := by
  constructor
  · exact least next todo remaining _ (fun _ => .start) (fun _ hx _ => .step hx) x
  · intro h
    induction h with
    | start a b => exact (closed next todo remaining).1 _ a b
    | step _ a b ih => exact (closed next todo remaining).2 _ ih _ a b

end Names

def isHole : Item → Bool
  | .data d => d.ctors.isNone
  | .fn d => d.body.isNone
  | .use .. => false

def itemOf (m : Module) (x : String) : Option Item := m.items.find? fun i => !(i matches .use ..) && i.name == bare m.name x

private def findItem (m : Module) (x : String) : Option Item :=
  let name := bare m.name x
  m.items.find? fun
    | .fn d => d.name == name
    | .data d => d.name == name
    | .use .. => false

@[csimp] theorem itemOf_eq : @itemOf = @findItem := by
  funext m x
  unfold itemOf findItem
  congr 1
  funext i
  cases i <;> rfl

def usesOf (m : Module) : List String := m.items.filterMap fun
  | .use _ x => some x
  | _ => none

def importsOf (all : List Module) (x : String) : List String :=
  match all.find? (·.name == x) with
  | none => []
  | some m => usesOf m ++ m.via.toList ++ m.of.toList

/-- Distance affects enumeration only. An import has no priority over another. -/
def visible (all : List Module) (m : Module) : List String :=
  Names.walk (importsOf all) [m.name] (all.map Module.name)

theorem visible_iff (all : List Module) (m : Module) (x : String) :
    x ∈ visible all m ↔ Names.Reach (importsOf all) [m.name] (all.map Module.name) x :=
  Names.walk_iff ..

/-- A module in sight of `m` that relies on `m` again. `sight` is `visible all m`,
which `load` has anyway. -/
def circle (all : List Module) (m : Module) (sight : List String) : Option String :=
  sight.find? fun y => (importsOf all y).contains m.name

/-- `y` is given, and `x` names it: by `use`, as its Spec or as its Impl. -/
def Relies (all : List Module) (x y : String) : Prop := y ∈ importsOf all x ∧ y ∈ all.map Module.name

/-- **A module is refused exactly when it relies on itself**, over any number of others. -/
theorem circle_none (all : List Module) (m : Module) (here : m ∈ all) :
    circle all m (visible all m) = none ↔ ¬ Relation.TransGen (Relies all) m.name m.name := by
  have named : m.name ∈ all.map Module.name := List.mem_map_of_mem here
  have reach : ∀ y, y ∈ visible all m ↔ y = m.name ∨ Relation.TransGen (Relies all) m.name y := by
    intro y
    rw [visible_iff]
    constructor
    · intro h
      induction h with
      | start a _ => exact .inl (List.mem_singleton.mp a)
      | step _ a b ih =>
        rcases ih with rfl | ih
        · exact .inr (.single ⟨a,b⟩)
        · exact .inr (ih.tail ⟨a,b⟩)
    · have first : Names.Reach (importsOf all) [m.name] (all.map Module.name) m.name := .start (by simp) named
      rintro (rfl | h)
      · exact first
      · induction h with
        | single h => exact .step first h.1 h.2
        | tail _ h ih => exact .step ih h.1 h.2
  simp only [circle,List.find?_eq_none,List.contains_iff_mem]
  constructor
  · intro none_ loop
    cases loop with
    | single h => exact none_ _ ((reach _).mpr (.inl rfl)) h.1
    | tail g h => exact none_ _ ((reach _).mpr (.inr g)) h.1
  · intro free y seen back
    rcases (reach y).mp seen with rfl | g
    · exact free (.single ⟨back,named⟩)
    · exact free (g.tail ⟨back,named⟩)

/-! What that costs, in modules, declarations and names looked at. Comparing two
names is one step. -/

/-- `importsOf` looks for the module, then once at each of its declarations, and copies what it found. -/
def importsCost (all : List Module) (x : String) : Nat :=
  all.length + match all.find? (·.name == x) with
    | none => 0
    | some m => 2 * m.items.length + 2

/-- `circle` with its steps counted. -/
def circleSteps (all : List Module) (m : Module) : List String → Option String × Nat
  | [] => (none,1)
  | y::ys =>
    let near := importsOf all y
    let here := importsCost all y + near.length + 1
    if near.contains m.name then (some y,here) else
    let (r,rest) := circleSteps all m ys
    (r,here + rest)

theorem circleSteps_eq (all : List Module) (m : Module) (sight : List String) :
    (circleSteps all m sight).1 = circle all m sight := by
  induction sight with
  | nil => rfl
  | cons y ys ih =>
    unfold circle at ih ⊢
    rw [circleSteps,List.find?_cons]
    cases h : (importsOf all y).contains m.name
    · simp only [h,Bool.false_eq_true,↓reduceIte]; exact ih
    · simp only [h,↓reduceIte]

private def sizeAt (all : List Module) (x : String) : Nat := match all.find? (·.name == x) with
  | none => 0
  | some m => m.items.length

private theorem stepsAt (all : List Module) (y : String) :
    importsCost all y + (importsOf all y).length + 1 ≤ all.length + 3 * sizeAt all y + 5 := by
  unfold importsCost importsOf sizeAt
  cases all.find? (·.name == y) with
  | none => simp
  | some m =>
    have uses : (usesOf m).length ≤ m.items.length := List.length_filterMap_le ..
    have via : m.via.toList.length ≤ 1 := by cases m.via <;> simp
    have of : m.of.toList.length ≤ 1 := by cases m.of <;> simp
    simp only [List.length_append]
    omega

private theorem walkSum (f : String → Nat) (next : String → List String) (todo rest : List String) :
    ((Names.walk next todo rest).map f).sum ≤ (rest.map f).sum := by
  induction todo, rest using Names.walk.induct next with
  | case1 => simp [Names.walk]
  | case2 rest x xs h ih =>
    rw [Names.walk,dite_eq_left h]
    have := ((List.perm_cons_erase h).map f).sum_nat
    simp only [List.map_cons,List.sum_cons] at this ⊢
    omega
  | case3 rest x xs h ih => rw [Names.walk,dite_eq_right h]; exact ih

private theorem sizes (all : List Module) (distinct : (all.map Module.name).Nodup) :
    ((all.map Module.name).map (sizeAt all)).sum = (all.map (·.items.length)).sum := by
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun m mem => ?_
  have found : all.find? (·.name == m.name) = some m := by
    induction all with
    | nil => cases mem
    | cons a all ih =>
      simp only [List.map_cons,List.nodup_cons] at distinct
      rw [List.find?_cons]
      rcases List.mem_cons.mp mem with rfl | mem
      · simp
      · have ne : (a.name == m.name) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun e => distinct.1 (e ▸ List.mem_map_of_mem mem)
        rw [ne]; exact ih distinct.2 mem
  simp [sizeAt,found]

/-- **The steps for one module**: with `n` modules and `d` declarations in all of them,
at most `n² + 5n + 3d + 1`. So all modules together take at most `n` times that. -/
theorem circleSteps_le (all : List Module) (m : Module) (distinct : (all.map Module.name).Nodup) :
    (circleSteps all m (visible all m)).2 ≤
      all.length * all.length + 5 * all.length + 3 * (all.map (·.items.length)).sum + 1 := by
  have each : ∀ sight : List String, (circleSteps all m sight).2 ≤
      (sight.map fun y => all.length + 3 * sizeAt all y + 5).sum + 1 := by
    intro sight
    induction sight with
    | nil => simp [circleSteps]
    | cons y ys ih =>
      have := stepsAt all y
      rw [circleSteps]
      simp only [List.map_cons,List.sum_cons]
      split <;> simp only <;> omega
  have total : ∀ xs : List String, (xs.map fun y => all.length + 3 * sizeAt all y + 5).sum =
      xs.length * all.length + 3 * (xs.map (sizeAt all)).sum + 5 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul]; omega
  have := each (visible all m)
  have := walkSum (fun y => all.length + 3 * sizeAt all y + 5) (importsOf all) [m.name] (all.map Module.name)
  rw [total (all.map Module.name),sizes all distinct,List.length_map] at this
  unfold visible at *
  omega

/-- The first name that is written again later. -/
def twice : List String → Option String
  | [] => none
  | x::xs => if xs.contains x then some x else twice xs

theorem twice_none (xs : List String) : twice xs = none ↔ xs.Nodup := by
  induction xs with
  | nil => simp [twice]
  | cons x xs ih =>
    rw [twice,List.nodup_cons]
    split <;> rename_i h <;> simp only [List.contains_iff_mem] at h <;> simp [h,ih]

/-- `twice` with its steps counted. -/
def twiceSteps : List String → Option String × Nat
  | [] => (none,1)
  | x::xs => if xs.contains x then (some x,xs.length + 1) else ((twiceSteps xs).1,xs.length + 1 + (twiceSteps xs).2)

theorem twiceSteps_eq (xs : List String) : (twiceSteps xs).1 = twice xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [twiceSteps,twice]; split <;> simp_all

theorem twiceSteps_le (xs : List String) : (twiceSteps xs).2 ≤ xs.length * xs.length + 1 := by
  induction xs with
  | nil => simp [twiceSteps]
  | cons x xs ih =>
    rw [twiceSteps]
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add]
    split <;> simp only <;> omega

/-- What the modules `ms` are checked with. Everything that fills one Spec is one
implementation of it, however many modules it is written in: a hole of the Spec
goes to one declaration, and whatever knows one of them may rely on all. A name
is another matter. What a module may write is `visible`, by its own `use` lines. -/
def beside (all : List Module) (ms : List Module) : List Module :=
  let fellows := fun x => match (all.find? (·.name == x)).bind (·.of) with
    | none => []
    | some s => (all.filter (·.of == some s)).map (·.name)
  let near := Names.walk (fun x => importsOf all x ++ fellows x) (ms.map (·.name)) (all.map Module.name)
  all.filter fun m => near.contains m.name

/-- The modules that fill the hole `x` of the Spec `s`. What kind of module it is
makes no difference: a hole goes to one declaration, wherever that is written. -/
def fillersOf (all : List Module) (s x : String) : List Module :=
  all.filter fun m => m.of == some s && (itemOf m x).isSome

/-- The modules of `ms` that declare a name. A hole and what fills it are one. -/
def declaring (all : List Module) (ms : List String) (x : String) : List String :=
  let found := all.filterMap fun m => do
    guard (ms.contains m.name)
    return (m,← itemOf m x)
  (found.filter fun (m,i) => !found.any fun (n,_) => n.of == some m.name).map (·.1.name)

/-- Local declarations take priority. All imports compete at one level,
regardless of the number or length of paths by which they are reached. -/
def nameScopes (all : List Module) (m : Module) (sight : List String) (x : String) : List (List String) :=
  let own := m.items.any fun i => !(i matches .use ..) && i.name == x
  [if own then [m.name] else [], declaring all sight x]

theorem own_wins (all : List Module) (m : Module) (sight : List String) (x : String)
    (own : (m.items.any fun i => !(i matches .use ..) && i.name == x) = true) :
    Names.resolve (nameScopes all m sight x) = some m.name := by
  simp only [nameScopes, own, ↓reduceIte]
  rfl

/-- The unique declaration meant here, with its module. -/
def declares (all : List Module) (m : Module) (x : String) : Option String :=
  (Names.resolve (nameScopes all m (visible all m) x)).map fun k => k ++ "." ++ bare k x

end Surface
