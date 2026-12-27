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
  (found.filter fun (m,i) => !(isHole i && found.any fun (n,_) => n.of == some m.name)).map (·.1.name)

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
