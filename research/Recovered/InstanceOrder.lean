import Std

/-! Finite trees of parameterized instances, independent of the surface linker.
A reference can change its arguments on every recursive call. Testing for
repeated *instances* would therefore miss a cycle in the names. -/
namespace Research.InstanceOrder

/-- `A`, or `Twice(M = A)`. -/
inductive Ref where
  | param (name : String)
  | inst (unit : String) (args : List (String × Ref))

mutual
/-- The units that are named, with any arguments. -/
def Ref.units : Ref → List String
  | .param _ => []
  | .inst u xs => u::unitsAll xs
def unitsAll : List (String × Ref) → List String
  | [] => []
  | (_,r)::xs => r.units ++ unitsAll xs
end

mutual
def Ref.at_ (env : List (String × Ref)) : Ref → Ref
  | .param a => (env.lookup a).getD (.param a)
  | .inst u xs => .inst u (atAll env xs)
def atAll (env : List (String × Ref)) : List (String × Ref) → List (String × Ref)
  | [] => []
  | (a,r)::xs => (a,r.at_ env)::atAll env xs
end

structure Unit_ where
  name : String
  binds : List (String × Ref) := []

def Unit_.uses (u : Unit_) : List String := (unitsAll u.binds).eraseDups

/-- The units with every unit after those that it names, or a circle.

Whoever makes an instance of `u` needs an instance of everything that `u` names,
whatever the arguments are. So a circle of names has no finite set of instances,
and without one the number of instances is finite. Instances need not be looked at:
`X(N)` that uses `X(N = Twice(M = N))` never comes back to the same one. -/
def order (us : List Unit_) : Nat → List Unit_ → Except String (List Unit_)
  | 0,done => .ok done.reverse
  | n+1,done =>
    let left := us.filter fun u => !done.any (·.name == u.name)
    if left.isEmpty then .ok done.reverse else
    match left.find? fun u => u.uses.all fun x => done.any (·.name == x) with
    | some u => order us n (u::done)
    | none => .error "blocked"

inductive Finite (us : List Unit_) : Ref → Prop where
  | param (a) : Finite us (.param a)
  | inst {u : Unit_} {args} : u ∈ us → (∀ x ∈ args, Finite us x.2) → (∀ x ∈ atAll args u.binds, Finite us x.2) → Finite us (.inst u.name args)

variable {us ds : List Unit_} {xs : List (String × Ref)}
abbrev Seen (ds : List Unit_) (x : String) := ds.any (·.name == x) = true
abbrev All (P : String → Prop) (xs : List String) := ∀ x ∈ xs, P x

-- A name written in a bind cannot disappear by substituting an argument.
theorem written (P : String → Prop) (env : List (String × Ref)) (r : Ref) :
    All P (r.at_ env).units → All P r.units := by
  induction r using Ref.rec
    (motive_2 := fun ys => All P (unitsAll (atAll env ys)) → All P (unitsAll ys))
    (motive_3 := fun x => All P (x.2.at_ env).units → All P x.2.units) with
  | cons x => cases x; simp_all [All,atAll,unitsAll]; grind
  | _ => simp_all [All,Ref.at_,Ref.units,atAll,unitsAll]

theorem collect {P : String → Prop} (h : ∀ x ∈ xs, All P x.2.units) : All P (unitsAll xs) := by
  induction xs with
  | nil => simp [All,unitsAll]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    cases x
    have := ih b
    simp [All,unitsAll] at *; grind

theorem forced {r : Ref} (f : Finite us r)
    (closed : ∀ u ∈ us, All (Seen ds) u.uses → Seen ds u.name) : All (Seen ds) r.units := by
  induction f with
  | param => simp [All,Ref.units]
  | @inst u args mem _ _ a b =>
    have names := collect (xs := u.binds) (P := Seen ds) (by
      intro x hx
      refine written _ args x.2 ?_
      have eq : ∀ ys, atAll args ys = ys.map (fun y => (y.1,y.2.at_ args)) := by
        intro ys; induction ys with
        | nil => rfl
        | cons y ys ih => cases y; simp [atAll,ih]
      refine b (x.1,x.2.at_ args) ?_
      rw [eq]
      exact List.mem_map_of_mem hx)
    have m := closed u mem (by simpa [All,Unit_.uses] using names)
    simpa [All,Ref.units] using And.intro m (collect a)

theorem blocked {e : String} {n : Nat} (bad : order us n ds = .error e) :
    ∃ u ∈ us, ∀ args, ¬ Finite us (.inst u.name args) := by
  induction n generalizing ds with
  | zero => simp [order] at bad
  | succ n ih =>
    rw [order] at bad
    dsimp only at bad
    split at bad
    · contradiction
    next ne =>
      split at bad
      · exact ih bad
      next stuck =>
        simp at ne
        obtain ⟨u,um,no⟩ := ne
        refine ⟨u,um,fun args f => ?_⟩
        have closed : ∀ v ∈ us, All (Seen ds) v.uses → Seen ds v.name := by
          intro v vm h
          apply Classical.byContradiction; intro unseen
          exact List.find?_eq_none.mp stuck v (List.mem_filter.mpr ⟨vm,by simpa [Seen] using unseen⟩)
            (List.all_eq_true.mpr h)
        have yes := forced f closed u.name (by simp [Ref.units])
        simp [Seen] at yes
        grind

abbrev Children (us : List Unit_) (xs : List (String × Ref)) := ∀ x ∈ xs, Finite us x.2
def Ready (us : List Unit_) (x : String) := ∀ args, Children us args → Finite us (.inst x args)

theorem substReady {env : List (String × Ref)} (fin : Children us env) (r : Ref) :
    All (Ready us) r.units → Finite us (r.at_ env) := by
  induction r using Ref.rec
    (motive_2 := fun ys => All (Ready us) (unitsAll ys) → Children us (atAll env ys))
    (motive_3 := fun x => All (Ready us) x.2.units → Finite us (x.2.at_ env)) with
  | param a =>
    intro _
    rw [Ref.at_]
    cases h : env.lookup a with
    | none => exact .param a
    | some v =>
      obtain ⟨l,t,rfl,_⟩ := List.lookup_eq_some_iff.mp h
      exact fin (a,v) (by simp)
  | inst u ys ih =>
    simp only [Ref.units,All,List.forall_mem_cons,Ref.at_]
    exact fun h => h.1 _ (ih h.2)
  | cons x ys a b =>
    cases x
    rename_i _ _ h
    rw [atAll]
    refine List.forall_mem_cons.mpr ?_
    simp [All,unitsAll] at h
    exact ⟨a (fun x hx => h x (.inl hx)),b (fun x hx => h x (.inr hx))⟩
  | nil => simp [Children,atAll]
  | mk _ _ ih => exact ih (by assumption)

theorem stepReady (u : Unit_) (hu : u ∈ us) (deps : All (Ready us) u.uses) : Ready us u.name := by
  intro args f
  refine .inst hu f ?_
  have h : All (Ready us) (unitsAll u.binds) := by simpa [All,Unit_.uses] using deps
  generalize u.binds = ys at h ⊢
  induction ys with
  | nil => simp [atAll]
  | cons x ys ih =>
    cases x
    rw [atAll]
    simp [All,unitsAll] at h
    exact List.forall_mem_cons.mpr ⟨substReady f _ (fun x hx => h x (.inl hx)),ih (fun x hx => h x (.inr hx))⟩

abbrev left (us ds : List Unit_) := us.filter fun u => !ds.any (·.name == u.name)

theorem covers {vs : List Unit_} {n : Nat} (ok : order us n ds = .ok vs)
    (size : (left us ds).length ≤ n) (prev : ∀ x, Seen ds x → Ready us x) :
    ∀ u ∈ us, Ready us u.name := by
  have finish {ds : List Unit_} (prev : ∀ x, Seen ds x → Ready us x) (empty : left us ds = []) : ∀ u ∈ us, Ready us u.name := by
    intro u hu
    exact prev _ (by simpa using List.filter_eq_nil_iff.mp empty u hu)
  induction n generalizing ds with
  | zero => exact finish prev (by simpa using size)
  | succ n ih =>
    rw [order] at ok
    dsimp only at ok
    split at ok
    · exact finish prev (List.isEmpty_iff.mp (by assumption))
    split at ok
    · next u found =>
        have mem := List.mem_of_find?_eq_some found
        have all := List.find?_some found
        have ready := stepReady u (List.mem_filter.mp mem).1
          (fun x hx => prev x (List.all_eq_true.mp all x hx))
        refine ih ok ?_ ?_
        · have lt : ((left us ds).filter fun v => !(u.name == v.name)).length < (left us ds).length :=
            List.length_filter_lt_length_iff_exists.mpr ⟨u,mem,by simp⟩
          have eq : left us (u::ds) = (left us ds).filter (fun v => !(u.name == v.name)) := by
            simp [left,List.filter_filter]
          rw [eq]
          omega
        · intro x hx
          simp only [Seen,List.any_cons,Bool.or_eq_true,beq_iff_eq] at hx
          rcases hx with rfl | h
          · exact ready
          · exact prev _ h
    · contradiction

theorem ends {vs : List Unit_} (ok : order us us.length [] = .ok vs) (r : Ref)
    (named : ∀ x ∈ r.units, x ∈ us.map (·.name)) : Finite us r := by
  have idSub : r.at_ [] = r := by
    clear named
    induction r using Ref.rec
      (motive_2 := fun ys => atAll [] ys = ys)
      (motive_3 := fun x => x.2.at_ [] = x.2) with
    | cons x => cases x; simp_all [atAll]
    | _ => simp_all [Ref.at_,atAll]
  rw [← idSub]
  refine substReady (by simp [Children]) r ?_
  intro x hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (named x hx)
  exact covers ok (List.length_filter_le ..) (by simp [Seen]) u hu

theorem missing :
    order [] 0 [] = .ok [] ∧ ¬ Finite [] (.inst "X" []) := by
  refine ⟨rfl,?_⟩
  intro h
  have bad := forced (ds := []) h (by simp) "X" (by simp [Ref.units])
  simp [Seen] at bad


/-- Even testing one empty argument list per name suffices. No uniqueness
or closure assumption on the input table is needed. -/
theorem success_iff :
    (∃ vs, order us us.length [] = .ok vs) ↔
      ∀ u ∈ us, Finite us (.inst u.name []) := by
  constructor
  · rintro ⟨vs, ok⟩ u hu
    exact ends ok _ (by simpa [Ref.units, unitsAll] using List.mem_map_of_mem (f := Unit_.name) hu)
  · intro h
    cases e : order us us.length [] with
    | ok vs => exact ⟨vs,rfl⟩
    | error msg =>
      obtain ⟨u, hu, impossible⟩ := blocked e
      exact (impossible [] (h u hu)).elim

#print axioms success_iff
#print axioms missing
end Research.InstanceOrder
