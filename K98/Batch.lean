import K98.Capacity
namespace Yuta.K98.Batch
open K7 Mixed K1
variable {n : Nat}

-- Local to a single context and reduction budget. In particular, the right
-- candidate has no cached verdict about a dependent target.
structure Part (n : Nat) where
  term : Term n
  legal : Bool
  type? : Option (Term n)
  uses : Option (Demand n × Plan n)

def prepare (v : View) (Γ : Ctx n) (t : Term n) : Part n :=
  ⟨t,contracts v t,inferWith v Γ t,scan v Γ t⟩

-- Materialize the context once, not once per candidate pair.
theorem table_eq (f : Env n) : (Vector.ofFn f).get = f := by
  funext i
  simp [Vector.get]; rfl

structure Header (n : Nat) where
  legal : Bool
  shape : Term n
  kind : Option (Term n)
  env : Vector Mode n

def header (v : View) (Γ : Ctx n) (g : PairGoal n) : Header n :=
  ⟨contextOK v Γ && contracts v g.ty,v g.ty,v <$> inferWith v Γ g.ty,Vector.ofFn (modes Γ)⟩

def inferPair (v : View) (g : PairGoal n) (h : Header n) (l r : Part n) :=
  match h.shape,h.kind,l.type?,r.type? with
  | .sigma _ _ A B,some (.univ _),some X,some Y =>
    if v X = v A ∧ v Y = v (inst B l.term) then some g.ty else none
  | _,_,_,_ => none

def scanPair (h : Header n) (l r : Part n) : Option (Demand n × Plan n) := do
  let .sigma b c _ _ := h.shape | none
  let (u,p) ← l.uses
  let (w,q) ← r.uses
  return (fun i => hi b * u i + hi c * w i,.pack (live b) (live c) p q)

def combine (v : View) (g : PairGoal n) (h : Header n) (l r : Part n) :
    Option (Term n × Plan n) := do
  guard (h.legal && l.legal && r.legal)
  let A ← inferPair v g h l r
  let (d,p) ← scanPair h l r
  guard (decide (Below (lo ∘ h.env.get) d ∧ Below d (hi ∘ h.env.get)))
  return (A,p)

theorem combine_eq (v : View) (Γ : Ctx n) (g : PairGoal n) (x y : Term n) :
    combine v g (header v Γ g) (prepare v Γ x) (prepare v Γ y) =
      checkWith v Γ (.pack g.ty x y) := by
  unfold checkWith combine
  rw [contracts,inferWith,scan]
  simp only [prepare,header,table_eq,scanPair,inferPair,Bool.and_assoc]
  <;> rfl

def view (fuel : Nat) : View := fun t => reduce fuel t

theorem shape (f : Nat) (g : PairGoal n) :
    view f g.ty = .sigma g.b g.c (reduce (f-1) g.A) (reduce (f-1) g.B) := by
  cases f <;> rfl

def contribution (b : Mode) (s : Part n) : Demand n :=
  match s.uses with
  | none => fun _ => 0
  | some (d,_) => fun i => hi b * d i

def accepts (f : Nat) (Γ : Ctx n) (g : PairGoal n) (h : Header n) (l r : Part n) :=
  ((combine (view f) g h l r).bind fun z => emit (layout Γ) z.2).isSome

theorem necessary {f : Nat} {Γ : Ctx n} {g : PairGoal n} {l r : Part n}
    (ok : accepts f Γ g (header (view f) Γ g) l r = true) :
    OK (modes Γ) (fun i => contribution g.b l i + contribution g.c r i) := by
  unfold accepts combine at ok
  simp only [Option.isSome_bind] at ok
  unfold contribution
  cases a : l.uses <;> cases b : r.uses <;>
    simp [scanPair,header,table_eq,shape,a,b,guard] at ok
  rename_i u w
  by_cases h : OK (modes Γ) (fun i => hi g.b * u.1 i + hi g.c * w.1 i)
  · exact h
  unfold OK at h
  have fail : (failure : Option Unit) = none := rfl
  simp [h,fail] at ok


def possible (Γ : Ctx n) (g : PairGoal n) (need cap : Nat) (l : Part n) :=
  let u := contribution g.b l
  decide (need ≤ mass u + cap) && decide (Below u (hi ∘ modes Γ))

def limit (g : PairGoal n) (rs : List (Part n)) :=
  bound (rs.map fun r => mass (contribution g.c r))

theorem possible_of_accept {f : Nat} {Γ : Ctx n} {g : PairGoal n} {l r : Part n}
    {rs : List (Part n)} (mem : r ∈ rs)
    (ok : accepts f Γ g (header (view f) Γ g) l r = true) :
    possible Γ g (mass (lo ∘ modes Γ)) (limit g rs) l = true := by
  have h := necessary ok
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · apply decide_eq_true
    exact Nat.le_trans (weightBound _ h.1) (Nat.add_le_add_left
      (memberBound (xs := rs.map fun z => mass (contribution g.c z)) (List.mem_map.mpr ⟨r,mem,rfl⟩)) _)
  · exact upperNecessary (Γ := Γ) (l := ⟨contribution g.b l,.missing⟩)
      (r := ⟨contribution g.c r,.missing⟩) (decide_eq_true h)

def select (f : Nat) (Γ : Ctx n) (g : PairGoal n) (xs ys : List (Term n))
    (prune := true) :=
  let v : View := @view f
  let h := header v Γ g
  let rs := ys.map (prepare v Γ)
  let cap := limit g rs
  let need := mass (lo ∘ modes Γ)
  xs.flatMap fun x =>
    let l := prepare v Γ x
    if !prune || possible Γ g need cap l then
      (rs.filter (accepts f Γ g h l)).map fun r => Term.pack g.ty x r.term
    else []

def reference (f : Nat) (Γ : Ctx n) (g : PairGoal n) (xs ys : List (Term n)) :=
  xs.flatMap fun x => (ys.filter fun y =>
    (compile f Γ (.pack g.ty x y)).isSome).map (Term.pack g.ty x)

theorem select_eq (f : Nat) (Γ : Ctx n) (g : PairGoal n) (xs ys : List (Term n)) (prune : Bool) :
    select f Γ g xs ys prune = reference f Γ g xs ys := by
  unfold select reference
  dsimp only
  apply congrArg (fun k => xs.flatMap k)
  funext x
  have each (y : Term n) :
      accepts f Γ g (header (view f) Γ g) (prepare (view f) Γ x) (prepare (view f) Γ y) =
      (compile f Γ (.pack g.ty x y)).isSome := by
    unfold accepts
    rw [combine_eq]
    rfl
  split
  · rw [List.filter_map,List.map_map]
    simp only [Function.comp_def,each]
    <;> rfl
  · rename_i no
    have e : (ys.filter fun y => (compile f Γ (.pack g.ty x y)).isSome) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      rw [← each]
      cases a : accepts f Γ g (header (view f) Γ g) (prepare (view f) Γ x) (prepare (view f) Γ y)
      · simp
      · exact False.elim (no ((Bool.or_eq_true _ _).mpr (.inr (possible_of_accept
          (List.mem_map.mpr ⟨y,hy,rfl⟩) a))))
    rw [e]; rfl

-- A failed bounded comparison is not a refutation. Retry the original
-- lists, never just the survivors of a smaller budget.
inductive Result (n : Nat) where
  | found (terms : List (Term n))
  | pending
  deriving DecidableEq

def attempt (fuel : Nat) (Γ : Ctx n) (g : PairGoal n) (xs ys : List (Term n)) :=
  match select fuel Γ g xs ys with
  | [] => Result.pending
  | z :: zs => Result.found (z :: zs)

theorem pending_iff (fuel : Nat) (Γ : Ctx n) (g : PairGoal n) (xs ys : List (Term n)) :
    attempt fuel Γ g xs ys = .pending ↔ reference fuel Γ g xs ys = [] := by
  unfold attempt
  rw [select_eq]
  cases reference fuel Γ g xs ys <;> simp

end Yuta.K98.Batch
