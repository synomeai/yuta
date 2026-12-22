import research.RecursiveGoal

/-! B3.2d.3–5. Search is bounded. A hit must supply a checked
inductive contract, not merely a successful finite trace. -/
namespace DiscoverGoal
open RecursiveGoal

section Safety
variable {A : Type} [DecidableEq A]

def prune (step : A → A) (s : List A) : List A := s.filter (fun x => step x ∈ s)

def shrink (step : A → A) : Nat → List A → List A
  | 0,s => s
  | n+1,s => shrink step n (prune step s)

theorem subset (step : A → A) (n : Nat) (s : List A) :
    shrink step n s ⊆ s := by
  induction n generalizing s with
  | zero => exact List.Subset.refl _
  | succ n ih => exact (ih _).trans (fun _ h => (List.mem_filter.mp h).1)

theorem keeps (step : A → A) (n : Nat) (s : List A)
    (I : A → Prop) (start : ∀ x, I x → x ∈ s) (closed : ∀ x, I x → I (step x)) :
    ∀ x, I x → x ∈ shrink step n s := by
  induction n generalizing s with
  | zero => exact start
  | succ n ih =>
    apply ih (prune step s)
    exact fun x h => List.mem_filter.mpr ⟨start x h,decide_eq_true (start _ (closed _ h))⟩

theorem stableAt (step : A → A) (n : Nat) (s : List A) (len : s.length ≤ n) :
    ∀ x ∈ shrink step n s, step x ∈ shrink step n s := by
  induction n generalizing s with
  | zero => simp at len; simp [shrink,len]
  | succ n ih =>
    by_cases h : ∀ x ∈ s, step x ∈ s
    · intro x hx
      exact keeps step (n+1) s (· ∈ s) (fun _ a => a) h _ (h x (subset step _ _ hx))
    · have lt : (prune step s).length < s.length := by
        have le : (prune step s).length ≤ s.length := List.length_filter_le _ _
        apply Nat.lt_of_le_of_ne le
        intro eq
        have all := List.length_filter_eq_length_iff.mp eq
        exact h (fun x hx => of_decide_eq_true (all x hx))
      exact ih (prune step s) (by omega)

def walk (step : A → A) : Nat → A → A
  | 0,x => x
  | n+1,x => walk step n (step x)

theorem solve (step : A → A) (s : List A) (x : A) :
    x ∈ shrink step s.length s ↔ ∀ n, walk step n x ∈ s := by
  constructor
  · intro h n
    apply subset step s.length s
    induction n generalizing x with
    | zero => exact h
    | succ n ih => exact ih _ (stableAt step _ s (Nat.le_refl _) _ h)
  · intro h
    apply keeps step _ s (fun y => ∀ n, walk step n y ∈ s) (fun _ g => g 0) _ x h
    exact fun _ g n => g (n+1)
end Safety

-- Search over linear concatenations of the two input words, each possibly
-- reversed. The implementation direction is also unknown.
structure Rule where
  pushFront : Bool
  reverseInput : Bool
  reverseAcc : Bool
  accFirst : Bool
  deriving DecidableEq, Repr

def rules : List Rule :=
  [false,true].flatMap fun p => [false,true].flatMap fun i =>
  [false,true].flatMap fun a => [false,true].map fun f => ⟨p,i,a,f⟩

def orient {A} (b : Bool) (xs : List A) := if b then xs.reverse else xs

def rhs {A} (r : Rule) (xs acc : List A) :=
  let x := orient r.reverseInput xs
  let a := orient r.reverseAcc acc
  if r.accFirst then a ++ x else x ++ a

def worker {A} (front : Bool) : List A → List A → List A
  | [],a => a
  | x::xs,a => worker front xs (if front then x::a else a ++ [x])

-- Distinct symbols for the head, the tail and the accumulator. Two
-- tokens per word distinguish each word from its reversal.
def test (goal : Bool) (r : Rule) : Bool :=
  let t := [1,2]
  let a := [3,4]
  rhs r [] a == a && rhs r t [] == orient goal t &&
    rhs r (0::t) a == rhs r t (if r.pushFront then 0::a else a ++ [0])

def discover (goal : Bool) := rules.filter (test goal)

#guard discover true == [⟨true,true,false,false⟩]
#guard discover false == [⟨false,false,false,true⟩]

theorem generalizes (goal : Bool) (r : Rule) (h : test goal r = true)
    {A : Type} (xs a : List A) :
    worker r.pushFront xs a = rhs r xs a ∧ rhs r xs [] = orient goal xs := by
  obtain ⟨p,i,b,f⟩ := r
  cases goal <;> cases p <;> cases i <;> cases b <;> cases f <;>
    first | contradiction | (
      simp [rhs,orient]
      induction xs generalizing a with
      | nil => simp [worker]
      | cons x xs ih => simp [worker,ih,List.append_assoc])

-- Counterexample to inferring an accumulator law from the public goal
-- and the base case alone.
#guard (rules.filter (fun r => rhs r [1,2] [] == [2,1])).length == 8
#guard (rules.filter (fun r => rhs r [1,2] [] == [2,1] && rhs r [] [3,4] == [3,4])).length == 4

section Binary
variable {A : Type} [DecidableEq A]

inductive Tree (A : Type) where
  | leaf (a : A)
  | join (l r : Tree A)

def compute (op : A → A → A) : Tree A → A
  | .leaf x => x
  | .join l r => op (compute op l) (compute op r)

-- Leaf outputs are a library contract. Quantify over every replacement.
def ValidLeaves (base : List A) : Tree A → Prop
  | .leaf x => x ∈ base
  | .join l r => ValidLeaves base l ∧ ValidLeaves base r

def checkSet (base allowed : List A) (op : A → A → A) (s : List A) :=
  base ⊆ s ∧ s ⊆ allowed ∧ ∀ a ∈ s, ∀ b ∈ s, op a b ∈ s

instance (base allowed : List A) (op : A → A → A) (s : List A) :
    Decidable (checkSet base allowed op s) := by unfold checkSet; infer_instance

def subsets : List A → List (List A)
  | [] => [[]]
  | a::as => let rest := subsets as; rest ++ rest.map (a :: ·)

def search (base allowed : List A) (op : A → A → A) :=
  (subsets allowed).filter (fun s => decide (checkSet base allowed op s))

theorem sound {base allowed s : List A} {op : A → A → A}
    (hit : s ∈ search base allowed op) (t : Tree A) (h : ValidLeaves base t) :
    compute op t ∈ s ∧ compute op t ∈ allowed := by
  obtain ⟨initial,weak,closed⟩ := (of_decide_eq_true (List.mem_filter.mp hit).2 :
    checkSet base allowed op s)
  suffices compute op t ∈ s from ⟨this,weak this⟩
  induction t with
  | leaf a => exact initial h
  | join l r il ir => exact closed _ (il h.1) _ (ir h.2)

-- Completeness even when the implementation's reachable set was not
-- given. Use the set of actual subtree outputs only in this proof.
omit [DecidableEq A] in
theorem covers (p : A → Bool) (as : List A) : as.filter p ∈ subsets as := by
  induction as with
  | nil => simp [subsets]
  | cons a as ih =>
    rw [subsets,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

theorem reachableSet (base allowed : List A) (op : A → A → A)
    (ok : ∀ t, ValidLeaves base t → compute op t ∈ allowed) :
    ∃ s, s ∈ search base allowed op ∧ ∀ x ∈ s, ∃ t, ValidLeaves base t ∧ compute op t = x := by
  classical
  let reach := fun a => ∃ t, ValidLeaves base t ∧ compute op t = a
  let s := allowed.filter (fun a => decide (reach a))
  have keep (t) (v : ValidLeaves base t) : compute op t ∈ s :=
    List.mem_filter.mpr ⟨ok t v,decide_eq_true ⟨t,v,rfl⟩⟩
  refine ⟨s,List.mem_filter.mpr ⟨covers _ _,decide_eq_true ⟨?_,?_,?_⟩⟩,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩
  · exact fun a h => keep (.leaf a) h
  · exact fun _ h => (List.mem_filter.mp h).1
  · intro a ha b hb
    obtain ⟨l,vl,rfl⟩ := (of_decide_eq_true (List.mem_filter.mp ha).2 : reach a)
    obtain ⟨r,vr,rfl⟩ := (of_decide_eq_true (List.mem_filter.mp hb).2 : reach b)
    exact keep (.join l r) ⟨vl,vr⟩

theorem complete (base allowed : List A) (op : A → A → A) :
    (∃ s, s ∈ search base allowed op) ↔
    ∀ t, ValidLeaves base t → compute op t ∈ allowed := by
  constructor
  · rintro ⟨s,h⟩ t v
    exact (sound h t v).2
  · intro ok
    obtain ⟨s,h,_⟩ := reachableSet base allowed op ok
    exact ⟨s,h⟩

-- At least one contract is required (avoid vacuous intersection).
-- Its intersection with every other passing contract is canonical.
theorem minimal {base allowed : List A} {op : A → A → A}
    (hit : ∃ s, s ∈ search base allowed op) (x : A) :
    (∀ s ∈ search base allowed op, x ∈ s) ↔
      ∃ t, ValidLeaves base t ∧ compute op t = x := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := hit
    have ok := fun t ht => (sound hs t ht).2
    obtain ⟨ys,good,reach⟩ := reachableSet base allowed op ok
    exact reach x (h ys good)
  · rintro ⟨t,v,rfl⟩ s hs
    exact (sound hs t v).1

-- Choose a single implementation from a library before quantifying
-- over subtrees. The invariant is not supplied by the caller.
def synth (base allowed : List A) (lib : List (A → A → A)) :=
  lib.flatMap fun op => (search base allowed op).map fun s => (op,s)

theorem synthIff (base allowed : List A) (lib : List (A → A → A)) :
    (∃ pair, pair ∈ synth base allowed lib) ↔
    ∃ op ∈ lib, ∀ t, ValidLeaves base t → compute op t ∈ allowed := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨op,mem,hp⟩ := List.mem_flatMap.mp h
    obtain ⟨s,hs,_⟩ := List.mem_map.mp hp
    exact ⟨op,mem,(complete _ _ _).mp ⟨s,hs⟩⟩
  · rintro ⟨op,mem,ok⟩
    obtain ⟨s,hs⟩ := (complete _ _ _).mpr ok
    exact ⟨(op,s),List.mem_flatMap.mpr ⟨op,mem,List.mem_map.mpr ⟨s,hs,rfl⟩⟩⟩

-- Even a nonempty, fixed leaf contract can leave several incomparable
-- maximal interfaces for later replacement.
def conflict (x y : Nat) := if x+y = 3 then 3 else x
#guard search [0] [0,1,2] conflict == [[0],[0,2],[0,1]]

-- 2 means failure. Either singleton works. Choosing a different one
-- independently on each side loses the guarantee.
def agree (a b : Nat) := if a = b then a else 2
#guard (synth [0] [0,1] [(fun x _ => x+1), agree]).map Prod.snd == [[0]]
#guard search [0] [0,1] agree == [[0]]
#guard search [1] [0,1] agree == [[1]]
#guard search [0,1] [0,1] agree == []
#guard search [] [0,1] agree == [[],[1],[0]]
#guard (search [(0,0),(1,1)] [(0,0),(0,1),(1,0),(1,1)]
    (fun a b => (Nat.xor a.1 b.1,Nat.xor a.2 b.2))).head? == some [(0,0),(1,1)]
-- The two components may vary but must always agree. Projecting this
-- invariant independently loses the proof. Combine by XOR on both sides.
def paired (a b : Nat × Nat) := (Nat.xor a.1 b.1,Nat.xor a.2 b.2)
#guard search [(0,0),(1,1)] [(0,0),(1,1)] paired == [[(0,0),(1,1)]]
#guard search [(0,0),(0,1),(1,0),(1,1)] [(0,0),(1,1)] paired == []
end Binary

-- Erasure: two linear layouts, one per hidden bit, need not admit a
-- single runtime choice. Proof-only information can still be used to
-- establish a uniform action when all observable demands coincide.
def feasible (goals : List Bool) (x y : Nat) (swap : Bool) :=
  goals.all fun b => (if swap then (y,x) else (x,y)) == (if b then (y,x) else (x,y))

#guard [false,true].all (fun b => [false,true].any (feasible [b] 0 1))
#guard ![false,true].any (feasible [false,true] 0 1)
#guard [false,true].any (feasible [false,true] 1 1)

theorem uniformIff (x y : Nat) :
    (∃ b, feasible [false,true] x y b = true) ↔ x = y := by
  constructor
  · rintro ⟨b,h⟩
    cases b <;> simp [feasible] at h <;> grind
  · intro h; subst y; exact ⟨false,by simp [feasible]⟩

def phase : Bool × Bool → Bool × Bool := fun (_,b) => (true,b)
#guard shrink phase 3 [(false,false),(false,true),(true,true)] == [(false,true),(true,true)]
#guard shrink Nat.succ 5 [0,1,2,3,4] == []

end DiscoverGoal
