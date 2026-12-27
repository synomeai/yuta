/-! UK-H70. Independent of the yuta kernel. A use path survives if every
edge on it survives. Paths terminating at the same variable are collected. -/
namespace Yuta.Origin
abbrev Paths := List Bool

def plug (p q : Paths) : Paths :=
  p.flatMap fun b => q.map fun c => b && c

/-- Two structural permissions are bundled in free: discard and repeat.
A hidden edge may also be taken at a free visible port. -/
inductive Port where
  | absent
  | exact (live : Bool)
  | free (live : Bool)
  deriving DecidableEq, Repr

def allows : Port → Paths → Prop
  | .absent,w => w = []
  | .exact b,w => w = [b]
  | .free b,w => ∀ x ∈ w, x = true → b = true

inductive Shape where
  | empty | hidden | visible | hiddenMany | other
  deriving DecidableEq, Repr

open Shape

def shape : Paths → Shape
  | [] => empty
  | [false] => hidden
  | [true] => visible
  | a::b::xs => if true ∈ a::b::xs then other else hiddenMany

def rep : Shape → Paths
  | empty => []
  | hidden => [false]
  | visible => [true]
  | hiddenMany => [false,false]
  | other => [true,true]

theorem onto (s : Shape) : shape (rep s) = s := by cases s <;> rfl

def permits : Port → Shape → Prop
  | .absent,s => s = empty
  | .exact false,s => s = hidden
  | .exact true,s => s = visible
  | .free false,s => s ≠ visible ∧ s ≠ other
  | .free true,_ => True

theorem reflect (p : Port) (w : Paths) : allows p w ↔ permits p (shape w) := by
  match w with
  | [] => cases p with
    | absent => simp [allows,permits,shape]
    | exact b | free b => cases b <;> simp [allows,permits,shape]
  | [a] =>
    cases p with
    | absent => cases a <;> simp [allows,permits,shape]
    | exact b | free b => cases a <;> cases b <;> simp [allows,permits,shape]
  | a::b::xs =>
    have all (l : Paths) : allows (.free false) l ↔ true ∉ l := by
      simp [allows]
    cases p with
    | absent => simp only [allows,shape,permits]; split <;> simp
    | exact v => cases v <;> simp only [allows,shape,permits] <;> split <;> simp
    | free v =>
      cases v
      · rw [all,shape]; split <;> simp_all [permits]
      · simp [allows,permits]

theorem separates {s t} (h : ∀ p, permits p s ↔ permits p t) : s = t := by
  have a := h .absent
  have b := h (.exact false)
  have c := h (.exact true)
  have d := h (.free false)
  cases s <;> cases t <;> simp_all [permits]

theorem quotient (v w : Paths) :
    (∀ p, allows p v ↔ allows p w) ↔ shape v = shape w := by
  simp only [reflect]
  exact ⟨separates,fun h p => by rw [h]⟩

theorem minimal {C : Type} (encode : Paths → C) (test : Port → C → Prop)
    (law : ∀ p w, test p (encode w) ↔ allows p w) :
    Function.Injective (fun s => encode (rep s)) := by
  intro s t e
  dsimp only at e
  rw [← onto s,← onto t,← quotient]
  exact fun p => by rw [← law,← law,e]

def add (s t : Shape) := shape (rep s ++ rep t)
def mul (s t : Shape) := shape (plug (rep s) (rep t))

private theorem cons (b : Bool) (w : Paths) :
    shape (b::w) = shape (b::rep (shape w)) := by
  match w with
  | [] => rfl
  | [x] => cases x <;> rfl
  | x::y::xs =>
    by_cases h : true ∈ x::y::xs
    · rw [show shape (x::y::xs) = other from by rw [shape,ite_eq_left h]]
      simp [shape,rep,h] <;> grind
    · rw [show shape (x::y::xs) = hiddenMany from by rw [shape,ite_eq_right h]]
      simp [shape,rep] <;> grind

theorem append (p q : Paths) : shape (p ++ q) = add (shape p) (shape q) := by
  induction p with
  | nil => exact (onto (shape q)).symm
  | cons b p ih =>
    rw [List.cons_append,cons b (p ++ q),ih,cons b p]
    generalize shape p = x
    generalize shape q = y
    cases b <;> cases x <;> cases y <;> rfl

private theorem single (b : Bool) (q : Paths) :
    shape (q.map (fun c => b && c)) = mul (shape [b]) (shape q) := by
  cases b
  · match q with
    | [] => rfl
    | [c] => cases c <;> rfl
    | c::d::xs =>
      by_cases h : true ∈ c::d::xs
      · rw [show shape (c::d::xs) = other from by rw [shape,ite_eq_left h]]
        simp [shape,mul,plug,rep]
      · rw [show shape (c::d::xs) = hiddenMany from by rw [shape,ite_eq_right h]]
        simp [shape,mul,plug,rep]
  · simpa [mul,plug,shape,rep] using (onto (shape q)).symm

theorem subst (p q : Paths) : shape (plug p q) = mul (shape p) (shape q) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change shape ((q.map fun c => b && c) ++ plug p q) = _
    rw [append,single,ih,cons b p]
    generalize shape p = x
    generalize shape q = y
    cases b <;> cases x <;> cases y <;> rfl

/-- The same generators and plug operation permit different observations. -/
theorem freedom : allows (.free true) [] ∧ ¬ allows (.exact true) [] ∧
    allows (.free true) [true,true] ∧ ¬ allows (.exact true) [true,true] := by
  simp [allows]

end Yuta.Origin
