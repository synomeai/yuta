import Tests.SourceProof.Meaning

/-! **Structural recursion, read from the source.** `structured` accepts a list
of modules in which every call goes to a function of a lower rank, or to one of
the same rank with a lexicographically smaller pair of arguments. Nothing here looks at a kernel term.

A function that is a parameter cannot be called in such a program: what it
costs is not seen from its call. -/
namespace Surface.Structural
open Meaning (Val evalAt applyAt fits choose)

/-- Compare two consecutive parameters, starting at the one in the plan.
A variable is bounded by one coordinate, strictly so for a proper part. -/
inductive Axis where
  | first | second
  deriving DecidableEq

inductive Mark where
  | any | whole (axis : Axis) | part (axis : Axis)
  deriving DecidableEq

def Mark.inner : Mark → Mark
  | .any => .any
  | .whole i | .part i => .part i

abbrev Sizes := List (String × Mark)

/-- The marks of the variables of a pattern, in the order of `Meaning.fits`. -/
def patMarks (m : Mark) : Pat → Sizes
  | .wild _ => []
  | .var _ x => [(x,m)]
  | .tuple _ a b => patMarks m b ++ patMarks m a
  | .ctor _ _ ps => go ps
where
  go : List Pat → Sizes
    | [] => []
    | p::ps => go ps ++ patMarks m.inner p

/-- What is known of the value of an expression. -/
def markOf (ms : Sizes) : Syn → Mark
  | .name _ x [] => (ms.lookup x).getD .any
  | _ => .any

/-- The marks of a pattern for the value of `e`. A pair that is written down is
taken apart at once. -/
def boundBy (ms : Sizes) (e : Syn) (p : Pat) : Sizes := match e,p with
  | .tuple _ a b,.tuple _ p q => match a.ty with
    | some a => boundBy ms b q ++ boundBy ms a p
    | none => patMarks .any (.tuple {} p q)
  | e,p => patMarks (markOf ms e) p
termination_by sizeOf p

/-- The rank of a function and the first of two consecutive parameters to compare, for
the functions that are to have values. -/
abbrev Plan := String → String → Option (Nat × Nat)

section
variable (all : List Module) (plan : Plan) (home : String) (rank : Nat)

/-- Whether `x`, with these arguments, may be called. -/
def callOK (ms : Sizes) (x : String) (xs : List Syn) : Bool :=
  match Meaning.body all home x with
  | none => false
  | some (m,d) => match plan m d.name with
    | none => false
    | some (r,i) => d.body.isSome && xs.length == d.params.length &&
      (decide (r < rank) || (r == rank &&
        (xs[i]?.map (markOf ms) == some (.part .first) ||
         (xs[i]?.map (markOf ms) == some (.whole .first) && xs[i+1]?.map (markOf ms) == some (.part .second)))))

mutual
def ok (ms : Sizes) : Syn → Bool
  | .name _ x ts =>
    (local_ ms x ts).isSome || (x == "refl" && ts.isEmpty) || isUpper x || (match Meaning.body all home x with
      | none => false
      | some (_,d) => d.body.isSome && (!d.params.isEmpty || callOK all plan home rank ms x []))
  | .call _ (.name _ x ts) xs =>
    (local_ ms x ts).isNone && oks ms xs && (isUpper x || callOK all plan home rank ms x xs)
  | .tuple _ (.mk _ _ _ (some a)) b => ok ms a && ok ms b
  | .cases _ x eq arms => ok ms x && armsOK ms (if eq.isEmpty then ms else (eq,.any)::ms) x arms
  | .bind _ _ p _ x b => ok ms x && ok (boundBy ms x p ++ ms) b
  | .rewrite _ _ _ b => ok ms b
  | .lam _ [] b => ok ms b
  | _ => false
def oks (ms : Sizes) : List Syn → Bool
  | [] => true
  | x::xs => ok ms x && oks ms xs
def armsOK (ms below : Sizes) (x : Syn) : List (Pat × Syn) → Bool
  | [] => true
  | (p,b)::arms => ok (boundBy ms x p ++ below) b && armsOK ms below x arms
end
end

/-- The parameters of a function, the last one first, as `applyAt` binds them. -/
def paramMarks (i : Nat) : List String → Sizes → Sizes
  | [],ms => ms
  | x::xs,ms => match i with
    | 0 => match xs with
      | [] => (x,.whole .first)::ms
      | y::ys => paramMarks ys.length ys ((y,.whole .second)::(x,.whole .first)::ms)
    | i+1 => paramMarks i xs ((x,.any)::ms)

def structuredFn (all : List Module) (plan : Plan) (m : String) (d : FnDecl) : Bool :=
  match plan m d.name,d.body with
  | some (r,i),some b => ok all plan m r (paramMarks i (d.params.map Param.name) []) b
  | _,_ => true
/-- **Every function of the plan is defined by structural recursion**, with
functions of the plan. -/
def structured (all : List Module) (plan : Plan) : Bool := all.all fun m => m.items.all fun
  | .fn d => structuredFn all plan m.name d
  | _ => true

/-! ### Finding a plan. Nothing depends on how it is found. -/

/-- The parameter that the body matches first. -/
partial def firstMatch (ps : List String) : Syn → Nat
  | .cases _ (.name _ x []) _ _ => ps.idxOf x
  | .cases _ e _ arms => match arms with
    | (_,b)::_ => let i := firstMatch ps e; if i < ps.length then i else firstMatch ps b
    | [] => ps.length
  | .bind _ _ p _ (.name _ x []) b => if p matches .var .. | .wild _ then firstMatch ps b else ps.idxOf x
  | .bind _ _ _ _ _ b | .rewrite _ _ _ b => firstMatch ps b
  | _ => ps.length

/-- Rank by the number of functions that can be reached, and leave out what does
not fit until the rest does. -/
def findPlan (all : List Module) : Plan :=
  let fns := all.flatMap fun m => m.items.filterMap fun | .fn d => d.body.map fun b => (m.name,d,b) | _ => none
  let next := fns.map fun (m,d,b) => ((m,d.name),((b.refs (d.params.map Param.name)).filterMap fun x => (Meaning.body all m x).map fun (k,e) => (k,e.name)).eraseDups)
  let step := fun (xs : List (String × String)) => (xs ++ xs.flatMap fun x => (next.lookup x).getD []).eraseDups
  let table := fns.map fun (m,d,b) => ((m,d.name),((List.range fns.length).foldl (fun xs _ => step xs) [(m,d.name)]).length,firstMatch (d.params.map Param.name) b)
  let last := (List.range fns.length).foldl (fun table _ => table.filter fun ((m,x),_) => fns.all fun (k,d,_) =>
    k != m || d.name != x || structuredFn all (fun m x => table.lookup (m,x)) k d) table
  fun m x => last.lookup (m,x)

/-! ### Sizes -/

abbrev Bounds := Nat × Nat

def Axis.bound (B : Bounds) : Axis → Nat
  | .first => B.1
  | .second => B.2

def Mark.holds (B : Bounds) (v : Val) : Mark → Prop
  | .any => True
  | .whole i => sizeOf v ≤ i.bound B
  | .part i => sizeOf v < i.bound B
theorem Mark.inside {B v w} : ∀ {m : Mark}, m.holds B v → sizeOf w < sizeOf v → m.inner.holds B w
  | .any,_,_ => trivial
  | .whole _,h,l => Nat.lt_of_lt_of_le l h
  | .part _,h,l => Nat.lt_trans l h
theorem Mark.weaken {B v} : ∀ {m : Mark}, m.inner.holds B v → m.holds B v
  | .any,_ => trivial
  | .whole _,h => Nat.le_of_lt h
  | .part _,h => h

/-- The marks are true of the values. -/
inductive Sized (B : Bounds) : List (String × Val) → Sizes → Prop
  | nil : Sized B [] []
  | cons : m.holds B v → Sized B ρ ms → Sized B ((x,v)::ρ) ((x,m)::ms)
theorem Sized.append {B ρ ρ' ms ms'} (h : Sized B ρ ms) (k : Sized B ρ' ms') : Sized B (ρ++ρ') (ms++ms') := by
  induction h with | nil => exact k | cons a _ ih => exact .cons a ih
theorem Sized.found {B ρ ms x} (h : Sized B ρ ms) : (ρ.lookup x = none ∧ ms.lookup x = none) ∨ ∃ v m, ρ.lookup x = some v ∧ ms.lookup x = some m ∧ m.holds B v := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons a _ ih =>
    rw [List.lookup_cons,List.lookup_cons]
    split
    · exact .inr ⟨_,_,rfl,rfl,a⟩
    · exact ih
theorem Sized.locals {B ρ ms x ts} (h : Sized B ρ ms) : (local_ ρ x ts).isSome = (local_ ms x ts).isSome := by
  unfold local_
  split
  · rcases h.found (x := x) with ⟨a,b⟩ | ⟨_,_,a,b,_⟩ <;> rw [a,b] <;> rfl
  · rfl

theorem sizeMem {v : Val} : ∀ {vs : List Val}, v ∈ vs → sizeOf v < sizeOf vs := List.sizeOf_lt_of_mem

mutual
theorem patSized {B} : ∀ (p : Pat) {y more} {m : Mark}, fits p y = some more → m.holds B y → Sized B more (patMarks m p)
  | .wild _,y,more,m,h,_ => by simp only [fits] at h; cases h; exact .nil
  | .var _ x,y,more,m,h,k => by simp only [fits] at h; cases h; exact .cons k .nil
  | .tuple _ a b,y,more,m,h,k => by
    cases y with
    | pair u w =>
      simp only [fits] at h
      obtain ⟨r,p,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨l,q,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact (patSized b p (Mark.weaken (Mark.inside k (by simp; omega)))).append (patSized a q (Mark.weaken (Mark.inside k (by simp; omega))))
    | proof =>
      simp only [fits] at h
      obtain ⟨r,p,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨l,q,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact (patSized b p k).append (patSized a q k)
    | _ => simp [fits] at h
  | .ctor _ c ps,y,more,m,h,k => by
    cases y with
    | con d vs =>
      simp only [fits] at h
      split at h
      · exact goSized ps h fun v i => Mark.inside k (by have := sizeMem i; simp; omega)
      · cases h
    | proof =>
      by_cases e : c = "refl"
      · subst c; cases ps <;> simp [fits] at h
        subst more; exact .nil
      · simp [fits,e] at h
    | _ => simp [fits] at h
theorem goSized {B} : ∀ (ps : List Pat) {vs more} {m : Mark}, fits.go ps vs = some more → (∀ v ∈ vs, m.inner.holds B v) → Sized B more (patMarks.go m ps)
  | [],vs,more,m,h,_ => by cases vs <;> simp [fits.go] at h; subst h; exact .nil
  | p::ps,vs,more,m,h,k => by
    cases vs with
    | nil => simp [fits.go] at h
    | cons v vs =>
      simp only [fits.go] at h
      obtain ⟨r,a,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨l,b,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact (goSized ps a fun v i => k v (.tail _ i)).append (patSized p b (k _ (.head _)))
end

theorem markHolds {all N home B ρ ms e y} (h : Sized B ρ ms) (ev : evalAt all N home ρ e = some y) : (markOf ms e).holds B y := by
  unfold markOf
  split
  · rename_i p x
    rcases h.found (x := x) with ⟨_,b⟩ | ⟨v,m,a,b,k⟩
    · rw [b]; trivial
    · rw [b]
      cases N with
      | zero => simp [evalAt] at ev
      | succ N =>
        rw [evalAt.eq_def] at ev
        simp only [local_,List.isEmpty_nil,ite_true,a] at ev
        cases ev; exact k
  · trivial

theorem boundSized {all home B ρ ms} (h : Sized B ρ ms) : ∀ (p : Pat) {e y N more}, evalAt all N home ρ e = some y → fits p y = some more → Sized B more (boundBy ms e p)
  | .tuple q a b,e,y,N,more,ev,f => by
    cases e with
    | tuple r x e =>
      unfold boundBy
      cases N with
      | zero => simp [evalAt] at ev
      | succ N =>
        rw [evalAt.eq_def] at ev
        obtain ⟨t,ax,ev⟩ := Option.bind_eq_some_iff.mp ev
        obtain ⟨u,eu,ev⟩ := Option.bind_eq_some_iff.mp ev
        obtain ⟨w,ew,ev⟩ := Option.bind_eq_some_iff.mp ev
        cases ev
        rw [ax]
        simp only [fits] at f
        obtain ⟨r,p,f⟩ := Option.bind_eq_some_iff.mp f
        obtain ⟨l,q,f⟩ := Option.bind_eq_some_iff.mp f
        cases f
        exact (boundSized h b ew p).append (boundSized h a eu q)
    | _ => rw [boundBy]; exact patSized _ f (markHolds h ev); intros; simp_all
  | .wild q,e,y,N,more,ev,f => by rw [boundBy]; exact patSized _ f (markHolds h ev); intros; simp_all
  | .var q x,e,y,N,more,ev,f => by rw [boundBy]; exact patSized _ f (markHolds h ev); intros; simp_all
  | .ctor q c ps,e,y,N,more,ev,f => by rw [boundBy]; exact patSized _ f (markHolds h ev); intros; simp_all

end Surface.Structural
