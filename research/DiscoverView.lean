import Std

/-! B3.2e. Derive the fields of a summary from actual failed substitutions.
A letter can stand for a one-hole operation with fixed sibling values. -/
namespace DiscoverView
variable {A Op O : Type}

def run (step : Op → A → A) : List Op → A → A
  | [],x => x
  | a::w,x => run step w (step a x)

def Same (step : Op → A → A) (goal : A → O) (tests : List (List Op)) (x y : A) :=
  ∀ w ∈ tests, goal (run step w x) = goal (run step w y)

def Exact (step : Op → A → A) (goal : A → O) (tests : List (List Op)) :=
  ∀ x y, Same step goal tests x y ↔ ∀ w, goal (run step w x) = goal (run step w y)

def Closed (step : Op → A → A) (goal : A → O) (tests : List (List Op)) :=
  ∀ x y, Same step goal tests x y → ∀ a, Same step goal tests (step a x) (step a y)

variable (step : Op → A → A) (goal : A → O)

theorem exactOfClosed {ts} (init : [] ∈ ts) (closed : Closed step goal ts) :
    Exact step goal ts := by
  intro x y
  constructor
  · intro h w
    induction w generalizing x y with
    | nil => exact h [] init
    | cons a w ih => exact ih _ _ (closed x y h a)
  · exact fun h w _ => h w

-- Every deterministic compositional encoding must distinguish at least
-- these pairs. This does not mandate a particular concrete encoding.
theorem necessary {V : Type} (enc : A → V) (act : Op → V → V) (out : V → O)
    (comm : ∀ a x, enc (step a x) = act a (enc x))
    (obs : ∀ x, goal x = out (enc x))
    (ts : List (List Op)) (x y : A) (h : enc x = enc y) : Same step goal ts x y := by
  intro w mem; clear mem
  induction w generalizing x y with
  | nil => simp [run,obs,h]
  | cons a w ih => exact ih (step a x) (step a y) (by rw [comm,comm,h])

-- Two independent replacements work by changing one hole at a time.
theorem binary {ts} (closed : Closed step goal ts) (f : A → A → A)
    (left : ∀ b, ∃ a, step a = fun x => f x b)
    (right : ∀ b, ∃ a, step a = fun x => f b x) {x x' y y' : A}
    (hx : Same step goal ts x x') (hy : Same step goal ts y y') :
    Same step goal ts (f x y) (f x' y') := by
  obtain ⟨a,ha⟩ := left y
  obtain ⟨b,hb⟩ := right x'
  intro w hw
  have p := closed _ _ hx a w hw
  have q := closed _ _ hy b w hw
  rw [ha] at p
  rw [hb] at q
  exact p.trans q

variable [DecidableEq O]
instance (ts : List (List Op)) (x y : A) : Decidable (Same step goal ts x y) := by
  unfold Same; infer_instance

abbrev Trial (A Op : Type) := A × A × Op

def fails (ts : List (List Op)) (c : Trial A Op) (w : List Op) : Bool :=
  decide (Same step goal ts c.1 c.2.1) &&
    decide (goal (run step (c.2.2::w) c.1) ≠ goal (run step (c.2.2::w) c.2.1))

def trials (xs : List A) (ops : List Op) (ts : List (List Op)) :=
  xs.flatMap fun x => xs.flatMap fun y => ops.flatMap fun a => ts.map fun w => ((x,y,a),w)

def bad (xs : List A) (ops : List Op) (ts : List (List Op)) :=
  (trials xs ops ts).find? (fun p => fails step goal ts p.1 p.2)

def learn (xs : List A) (ops : List Op) : Nat → List (List Op) → Option (List (List Op))
  | 0,_ => none
  | k+1,ts =>
    match bad step goal xs ops ts with
    | none => some ts
    | some ((_,_,a),w) => learn xs ops k ((a::w)::ts)

variable {xs : List A} {ops : List Op} {ts : List (List Op)}

theorem finished (allX : ∀ x, x ∈ xs) (allA : ∀ a, a ∈ ops)
    (h : bad step goal xs ops ts = none) : Closed step goal ts := by
  intro x y eq a w hw
  have mem : ((x,y,a),w) ∈ trials xs ops ts :=
    List.mem_flatMap.mpr ⟨x,allX x,List.mem_flatMap.mpr ⟨y,allX y,
      List.mem_flatMap.mpr ⟨a,allA a,List.mem_map.mpr ⟨w,hw,rfl⟩⟩⟩⟩
  have no := List.find?_eq_none.mp h _ mem
  apply Classical.byContradiction; intro neq
  simp [fails,eq,run,neq] at no

theorem correct (allX : ∀ x, x ∈ xs) (allA : ∀ a, a ∈ ops)
    (init : [] ∈ ts) {k out} (h : learn step goal xs ops k ts = some out) :
    Exact step goal out := by
  induction k generalizing ts with
  | zero => simp [learn] at h
  | succ k ih =>
    rw [learn] at h
    split at h
    · cases h
      exact exactOfClosed _ _ init (finished _ _ allX allA ‹_›)
    · exact ih (List.mem_cons_of_mem _ init) h

def remaining (xs : List A) (ts : List (List Op)) :=
  (xs.flatMap fun x => xs.map fun y => (x,y)).filter fun p => decide (Same step goal ts p.1 p.2)

theorem progress {x y a w} (h : bad step goal xs ops ts = some ((x,y,a),w)) :
    (remaining step goal xs ((a::w)::ts)).length < (remaining step goal xs ts).length := by
  have hit := List.find?_some h
  have input := List.mem_of_find?_eq_some h
  simp only [trials,List.mem_flatMap,List.mem_map,Prod.mk.injEq] at input
  obtain ⟨p,hp,q,hq,b,_,v,_,⟨rfl,rfl,rfl⟩,rfl⟩ := input
  simp only [fails,Bool.and_eq_true,decide_eq_true_eq] at hit
  let keep := fun z : A × A => decide (goal (run step (b::v) z.1) = goal (run step (b::v) z.2))
  have filter : remaining step goal xs ((b::v)::ts) =
      (remaining step goal xs ts).filter keep := by
    unfold remaining
    rw [List.filter_filter]
    congr 1
    funext z
    simp [Same,keep]
  rw [filter]
  apply Nat.lt_of_le_of_ne (List.length_filter_le ..)
  intro eq
  have pair : (p,q) ∈ remaining step goal xs ts :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,decide_eq_true hit.1⟩
  exact hit.2 (of_decide_eq_true (List.length_filter_eq_length_iff.mp eq _ pair))

theorem terminates (k : Nat) (enough : (remaining step goal xs ts).length < k) :
    ∃ out, learn step goal xs ops k ts = some out := by
  induction k generalizing ts with
  | zero => omega
  | succ k ih =>
    rw [learn]
    split
    · exact ⟨_,rfl⟩
    · rename_i x y a w h
      exact ih (Nat.lt_of_lt_of_le (progress _ _ h) (Nat.le_of_lt_succ enough))

def down (_ : Unit) := Nat.pred
def zero (n : Nat) := decide (n = 0)
theorem observeDown (w : List Unit) (n : Nat) :
    run down w n = n - w.length := by
  induction w generalizing n with
  | nil => simp [run]
  | cons a w ih => rw [run,ih,List.length_cons,down,Nat.pred_eq_sub_one]; omega

-- No finite set of these context tests suffices for an unbounded counter.
theorem infinite (ts : List (List Unit)) : ¬ Exact down zero ts := by
  intro h
  let n := ts.flatten.length+1
  have same : Same down zero ts n (n+1) := by
    intro w hw
    have le : w.length ≤ ts.flatten.length := List.Sublist.length_le (List.sublist_flatten_of_mem hw)
    have a : n - w.length ≠ 0 := by unfold n; omega
    have b : n+1 - w.length ≠ 0 := by unfold n; omega
    simp [zero,observeDown,a,b]
  have bad := (h _ _).mp same (List.replicate n ())
  simp [zero,observeDown] at bad

-- Eight concrete states, including an irrelevant high bit. Shift once
-- exposes a forgotten bit. A second shift exposes no new information.
def shift (_ : Unit) (x : Fin 8) : Fin 8 := ⟨x.val / 2 % 2,by omega⟩
def bit (x : Fin 8) := x.val % 2
#guard learn shift bit (List.finRange 8) [()] 1 [[]] == none
#guard learn shift bit (List.finRange 8) [()] 2 [[]] == some [[()],[]]

theorem lowBits (x y : Fin 8) :
    (∀ w, bit (run shift w x) = bit (run shift w y)) ↔ x.val % 4 = y.val % 4 := by
  have exactView := correct shift bit (xs := List.finRange 8) (ops := [()])
    (fun i => by simp) (fun a => by simp) (ts := [[]]) (by simp)
    (k := 2) (out := [[()],[]]) (by decide)
  rw [← exactView x y]
  simp [Same,bit,run,shift]; omega

-- No future view is sufficient to justify using an erased bit at run time.
-- A bit may enter proof summaries, but the chosen code must factor through
-- the projection to live data.
theorem factors {V B : Type} (live : A → V) (answer : A → B) [Nonempty B] :
    (∃ f : V → B, ∀ x, f (live x) = answer x) ↔
      ∀ x y, live x = live y → answer x = answer y := by
  constructor
  · rintro ⟨f,h⟩ x y e
    rw [← h x,← h y,e]
  · intro h
    classical
    refine ⟨fun v => if p : ∃ x, live x = v then answer p.choose else Classical.choice (inferInstance : Nonempty B),?_⟩
    intro x
    simp only [dite_eq_left (show ∃ y, live y = live x from ⟨x,rfl⟩)]
    exact h _ _ (Exists.choose_spec (show ∃ y, live y = live x from ⟨x,rfl⟩))

end DiscoverView
